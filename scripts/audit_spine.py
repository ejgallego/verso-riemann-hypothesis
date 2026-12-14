#!/usr/bin/env python3
"""Audit the generated GRH Blueprint against scripts/wave1_spine.json.

Run from the repository root after building the site. The checked-in catalog
specifies the expected chapter, declaration, native roles and axioms, prose
realizations, and dependencies of every node. The catalog names the intermediate
Lean declarations on compressed edges. The audit validates graph connectivity,
statement and proof selections, VBP query results, recorded evidence,
preview entries, rendered statements, source links, figures, and the complete page set. It
also checks the narrative order, group views, authored prose links, and the
Reader statements with their selected correspondence reviews and rendered
requirement evidence, attached comparison previews, and view controls.

Use --site to audit another build directory and --catalog to supply an alternate
expectation file. VBP_BIN can name a prebuilt vbp executable for read-only queries.
"""

import argparse
import html
import json
import math
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache as memoize, lru_cache
from graphlib import CycleError, TopologicalSorter
from itertools import zip_longest
from pathlib import Path
from urllib.parse import unquote, urljoin
from xml.etree import ElementTree

from audit_wave3 import (AMBER, BLUE, IDENTITY, OUTLINE, LABELS as WAVE3_LABELS, TEAL, Mark, box as vertex_box, check_math,
                         check_wave3, classes, compose, is_math, math_label, math_leaves, math_reading,
                         outline_box, run_size, svg_matrix, text_width, visible_marks)
from audit_wave4 import PAGES as WAVE4_PAGES, check_lean_sources, check_wave4
from audit_wave5 import PAGES as WAVE5_PAGES, check_wave5

SITE_ROOT = Path("_out/site")
SITE = SITE_ROOT / "html-multi"
GRH = Path("riemann-hypothesis")
GRH_SRC = GRH / "src"
READER_ROOT = Path("GRHBlueprint/Reader")
CATALOG = Path(__file__).with_name("wave1_spine.json")
PROJECT = "GRHBlueprint"
# Published revision of GRH sources linked from the site (lakefile.lean sourceLinkTemplate).
PUBLISHED_REV = "d2b019fd1a88c07003e3c33d0c2e890bf5d7190e"
REPO = "leanprover-community/riemann-hypothesis"
TAUCETI_ROOT = GRH / ".lake/packages/TauCeti"
TAUCETI_REPO = "TauCetiProject/TauCeti"
TAUCETI_REV = "1fb0789b2d6f20cffded6f99a9f4739c45dbb791"
PACKAGES = {
    "GRH": (GRH_SRC, REPO, PUBLISHED_REV, "src/"),
    "TauCeti": (TAUCETI_ROOT, TAUCETI_REPO, TAUCETI_REV, ""),
}
VBP_DEFAULT = Path(".lake/packages/VersoBlueprint/.lake/build/bin/vbp")
VALIDATORS = {
    "statement": "lean.declarationStatement",
    "proof": "lean.declarationCompleteness",
    "implementation": "lean.declarationCompleteness",
}

CHAPTERS = {}
NODES = {}
FIXED_PAGES = {
    "index.html",
    "Dependency-Graph/index.html",
    "Blueprint-Summary/index.html",
    "find/index.html",
    "search/index.html",
}
PUBLIC_CONCLUSIONS = {
    "public_half_plane", "public_dirichlet_zeros", "public_primitive_zeros", "public_rh", "public_zeta_zeros",
}
READER_STATEMENTS = PUBLIC_CONCLUSIONS | {
    "one_sided_bound", "one_sided_criterion", "main_inequality",
    "short_span", "short_index", "enough_forms",
    "upper_chain_datum", "seesaw_identity", "good_poincare_spread",
    "long_forms", "chain_determinant_factorization", "exchange_identity", "one_lift_height",
    "eventually_exists_data", "total_remainder_eq", "covolume_add_index_nonneg",
    "integral_prime_remainder", "polar_prime_remainder", "prime_remainder_window",
    "height_volume_div", "colength_of_det",
}
READER_VIEWS = {"lean": "Lean", "markdown": "Markdown", "reader": "Reader"}
REVIEWED_VIEW = "reviewed against Lean"
CHECKED_THROUGH_NOTE = (
    "Nothing checks this text itself. Its links below tie it to checked content, and they are complete."
)
COMPARISON_LABELS_MODULE = "-verso-data/grh-comparison-preview.mjs"
PAGE_RUNTIME_MODULE = "-verso-data/blueprint-page-runtime.mjs"
LINKED_SEGMENT_STATUS = ".bp_view_segments .bp_view_segment_status.bp_realization_status_linked"
CHAPTER_ORDER = (
    "CriticalLine", "OneSidedBound", "MainInequality", "ShortAndEnough", "UpperBound", "Spanning",
    "LongForms", "LowerBound", "AdmissibleData", "PrimeSums", "PrimeRemainders", "TwistedLattice",
    "LatticeFoundations",
)
CHAPTER_GROUPS = {
    "CriticalLine": "public_conclusions",
    "OneSidedBound": "analytic_reduction",
    "MainInequality": "central_inequality",
    "ShortAndEnough": "upper_bound",
    "UpperBound": "upper_bound",
    "Spanning": "second_moment",
    "LongForms": "determinant_bound",
    "LowerBound": "determinant_bound",
    "AdmissibleData": "data_and_prime_sums",
    "PrimeSums": "data_and_prime_sums",
    "PrimeRemainders": "analytic_reduction",
    "TwistedLattice": "lattices_and_heights",
    "LatticeFoundations": "lattices_and_heights",
}
GROUP_EXCEPTIONS = {
    "half_plane_statement": "public_conclusions",
    "grh_half_plane": "public_conclusions",
    "enough_forms": "second_moment",
}
CATALOG_NODE_KEYS = {
    "chapter", "decl", "source", "statementUses", "proofUses", "nativeRoles", "adopted", "axioms",
}
SOURCE_LINK = re.compile(
    r'class="bp_external_decl_source_path" href="https://github\.com/(?P<repo>[^/"]+/[^/"]+)/blob/'
    r'(?P<rev>[0-9a-f]{40})/(?P<file>[^"#]+)#L(?P<start>\d+)(?:-L(?P<end>\d+))?"')
ANY_SOURCE_LINK = re.compile(r'class="bp_external_decl_source_path"')
LIST_MARKER = re.compile(r"^[ \t]*(?:[*+-]|[0-9]+[.)])[ \t]+", re.M)
DIV_TAG = re.compile(r"<(/?)div\b")
COMPARISON_TRIGGER = re.compile(r'<button\b[^>]*\bdata-bp-popup="compare"[^>]*>')
AUTHORED_REFERENCE = re.compile(r'\{bpref[ \t]+"([^"]+)"\}')
REFERENCE_TRIGGER = re.compile(
    r'<span\b(?=[^>]*\bclass="bp_inline_preview_ref")(?=[^>]*\bdata-bp-preview-eyebrow="Reference")[^>]*>')
REFERENCE_LINK = re.compile(r'\s*<a\b(?P<attrs>[^>]*)>(?P<body>.*?)</a>', re.S)
HIDDEN = re.compile(r'\s(?:hidden(?=\s|=|>|$)|aria-hidden="true")')
DOT_EDGE = re.compile(r'^\s*"([A-Za-z0-9_-]+)" -> "([A-Za-z0-9_-]+)"(?: \[|;)', re.M)

# The expected placement ties source commands to rendered pages. Keep the
# math-bearing labels independent of the scene code so a change in the SVG
# cannot update its own expectation. The source theorems are cited per scene.
FIGURE_PLACEMENTS = {
    "LongForms": ("long-forms",),
    "PrimeRemainders": ("cutoff-kernel", "prime-remainders"),
    "Blueprint": ("cancellation", "spine"),
    "CriticalLine": ("critical-strip",),
    "MainInequality": ("cancellation",),
    "UpperBound": ("seesaw",),
    "LowerBound": ("exchange",),
    "AdmissibleData": ("places",),
    "Spanning": ("spanning", "greedy-translates"),
    "OneSidedBound": ("remainder-exponents",),
    "TwistedLattice": ("twists",),
    "PrimeSums": ("remainder-terms",),
    "LatticeFoundations": ("colength-family",),
}
# Each link surrounds the visible labels and background of one roadmap box.
# The half-plane and the one-sided estimate link to different statements in
# their shared chapter. Audit relative routes against a mounted site root.
SPINE_BOXES = (
    (("5 public results", "Ch. 1"), "CriticalLine", ""),
    (("Zero-free half-plane and criterion", "Ch. 2"), "OneSidedBound",
     "--informal-preview-grh_half_plane--statement"),
    (("One-sided bound", "Ch. 2"), "OneSidedBound",
     "--informal-preview-one_sided_bound--statement"),
    (("Main inequality", "Ch. 3"), "MainInequality", ""),
    (("Theorem A(a)", "Upper size", "Ch. 4–5"), "UpperBound", ""),
    (("Theorems B + A(b)", "Span and index", "Ch. 4–6, 12"), "ShortAndEnough", ""),
    (("Theorem C", "Determinant", "lower bound", "Ch. 7–8"), "LongForms", ""),
    (("Data, prime sums, remainders", "Ch. 9–11"), "AdmissibleData", ""),
    (("Lattices and heights", "Ch. 12–13"), "TwistedLattice", ""),
)
# Multi-chapter links announce both the covered chapters and the chapter that opens.
SPINE_RANGE_LABELS = {
    "Theorem A(a)": "Theorem A(a), upper size, Chapters 4 and 5; opens Chapter 5",
    "Theorems B + A(b)": "Theorems B and A(b), span and index, Chapters 4 through 6 and 12; opens Chapter 4",
    "Theorem C": "Theorem C, determinant lower bound, Chapters 7 and 8; opens Chapter 7",
    "Data, prime sums, remainders": "Data, prime sums, and remainders, Chapters 9 through 11; opens Chapter 9",
    "Lattices and heights": "Lattices and heights, Chapters 12 and 13; opens Chapter 12",
}
# Arrowheads of the roadmap by the box they lead into (its first label). Arrows run from an input
# to the step it supports: up the chain, from the theorems into the main inequality, from the data
# into each theorem, and along the right side into the main inequality and the one-sided bound.
SPINE_ARROWS = Counter({
    "5 public results": 1, "Zero-free half-plane and criterion": 1, "One-sided bound": 2,
    "Main inequality": 2, "Theorem A(a)": 1, "Theorems B + A(b)": 1, "Theorem C": 1,
})
# SVG units between a box outline and an arrow tip or wire end that reaches it.
SPINE_CLEARANCE = (1, 6)
FIGURE_SITE_ROOT = "https://audit.invalid/rh-bp/"
TWIST_DETERMINANT_NORM = "‖ι(det u)‖_ℓ ≥ ℓ^{−e(ℓ)}"
# The main amount M is teal in both bounds, and the term left after canceling it is amber.
CANCELLATION_ACCENTS = {
    "M − E_C": (("rgb(17,107,102)", "M"), ("rgb(24,38,59)", "−EC")),
    "M − (n/d_T)mR + E_AB": (("rgb(17,107,102)", "M"), ("rgb(143,74,22)", "−(ndT)mR"),
                              ("rgb(24,38,59)", "+EAB")),
}
PLACE_WEIGHT_COLORS = {
    "b = a/x": "rgb(143,74,22)",
    "Weight b → cut-off x": "rgb(143,74,22)",
    "Weight a/x_1": "rgb(17,107,102)",
    "Weight a/x_1 → cut-off x_1": "rgb(17,107,102)",
}
# The outlined place boxes, named by their headings: the b-places and the remaining places of
# class −1 nest inside the class −1 box. Each box holds one weight.
PLACE_BOXES = ("a-places", "Class −1", "b-places (sparse)", "Remaining in class −1", "Other residue classes")
PLACE_NESTING = {"b-places (sparse)": "Class −1", "Remaining in class −1": "Class −1"}
PLACE_WEIGHTS = {"a-places": "Weight a/x_1", "b-places (sparse)": "b = a/x",
                 "Remaining in class −1": "Weight a/x_1", "Other residue classes": "Weight a/x_1"}
# The seesaw's chain nodes, each a MathBox with a real subscript, and its arrows as
# (source, target, colour). `X ⋯` and `Y ⋯` are the elided middles of the two chains.
SEESAW_NODES = ("X_0", "X_1", "X_m", "Y_0", "Y_1", "Y_m")
SEESAW_EDGES = Counter([
    ("X_0", "X_1", BLUE), ("X_1", "X ⋯", BLUE), ("X ⋯", "X_m", BLUE),
    ("Y_0", "Y_1", TEAL), ("Y_1", "Y ⋯", TEAL), ("Y ⋯", "Y_m", TEAL),
    ("X_0", "Y_0", TEAL), ("X_m", "Y_m", BLUE)])
# SVG units from an arrow's tip or tail to the outline of its node, or to the advance box of `⋯`.
SEESAW_CLEARANCE = (3, 14)
# Each vertical map's name sits beside its arrow: +1 to the right of the shaft, -1 to the left.
SEESAW_MAP_NAMES = {"Poincaré map": ("X_0", "Y_0", 1), "Restriction": ("X_m", "Y_m", -1)}
SEESAW_NAME_GAP = (8, 30)
MUTED = "rgb(70,88,115)"
# The critical strip's tick labels, the trivial zeros' labels, and the clearance (SVG units) of the
# reflection arrow's ends from the two points.
STRIP_TICKS = ("0", "1/2", "1")
TRIVIAL_ZEROS = ("−6", "−4", "−2", "0")
REFLECTION_CLEARANCE = (1, 4)
FIGURE_LABELS = {
    **WAVE3_LABELS,
    "greedy-translates": (
        "How many translates suffice?", "Illustrative values: b = 8", "stop at 2/b^{2} = 1/32",
        "D_X = d_T: 7 steps", "D_X = d_T/2: 16 steps",
    ),
    "remainder-exponents": (
        "Why −1/2 is the threshold", "x^{−2} + 2x^{−2 + ε}", "64φ(q_0)x^{−1/2 + 6ε}",
        "−1/2 + 6δ ≤ −1/2 + ε", "β − 1 > −1/2 if and only if β > 1/2",
    ),
    # Statements.lean:5–15 and New/Main.lean:29–43.
    "critical-strip": (
        "Open strip 0 < Re s < 1", "Re s > 1/2", "1 − s for χ^{−1}",
        "Pole exception for principal χ at s = 1", "−6", "−4", "−2",
    ),
    # New/Reduction/MainInequality.lean:135–194.
    "cancellation": (
        "M − E_C", "E_C = 3S", "(V + 2δ)/d_T", "M − (n/d_T)mR + E_AB",
        "E_AB = S + 2I", "(n/d_T)mR ≤ E_C + E_AB", "n ≥ 7d_T/8 ⇒",
        "mR ≤ 56S ≤ f a (log b)⁵", "S = f a (log b)⁴",
        "2I = 20 log(1 + 2b²) f a (log b)³", "3S = 3 f a (log b)⁴",
    ),
    # New/UpperBound/Seesaw/SeesawIdentity.lean:675.
    "seesaw": ("Upper chain (composite lift)", *SEESAW_NODES[:2], "⋯", SEESAW_NODES[2],
               *SEESAW_NODES[3:5], "⋯", SEESAW_NODES[5], "Lower chain",
               "Lower result = c · upper result, c ≠ 0", "Poincaré map", "Restriction"),
    # New/Determinant/AuxiliaryForms/DiagonalTurns.lean:660–676.
    "exchange": ("m^{2} turns · one per square",),
    # Main.lean:10–25, and the chapter assignments in the reading roadmap.
    "spine": tuple(label for labels, _, _ in SPINE_BOXES for label in labels),
    # New/Reduction/Data/AdmissibleData.lean:141–149, :237, :260–285.
    # Magnitudes.lean:120 gives the weight in real numbers, and
    # New/Reduction/PrimeSums.lean:134–164 splits the two cut-offs.
    "places": (
        "Infinite places of E as units modulo q₁",
        "a-places", "τ ≡ 1 mod q₀", "Weight a/x_1",
        "Class −1", "τ ≡ −1 mod q₀", "b-places (sparse)", "b = a/x",
        "Remaining in class −1", "Weight a/x_1",
        "Other residue classes", "Weight a/x_1",
        "Prime sums at a-places", "Long order a = xb",
        "Weight b → cut-off x", "Weight a/x_1 → cut-off x_1",
    ),
    # New/Reduction/ShortAndEnough.lean:362 and MainInequality.lean:169–173.
    "spanning": (
        "Selected translates span most of the target", "Poincaré images (schematic)",
        "Target dimension d_T",
        "d_T − n ≤ 4d_T/b^{2}", "In particular, n ≥ d_T/2",
    ),
    # New/Reduction/Lattices/TwistedLattice.lean:100–108, :171–192.
    "twists": (
        "Fix a pair ι ∣ ℓ", "One matrix u over 𝒪_ι", "u may depend on ι",
        "z_i = ∑_k u_ik y_k", TWIST_DETERMINANT_NORM, "Every twist allowed at ℓ",
        "Θ_ξ z_i", "Integral at ι", "Θ_ξ′ z_i", "Integral at ι",
        "For every finite prime set U", "∑_ℓ∈U e(ℓ) log ℓ ≤ δ", "e depends only on ℓ",
    ),
    # New/Reduction/PrimeSums.lean:56, :137, :179 and :191; audit_wave5 rebuilds the table.
    "remainder-terms": (
        "Why three remainder terms survive", "Order-a prime sums over the a-places, divided by a",
        "A = #Φ_a, B = #Φ_b, q = q_0, φ = φ(q)", "Remainder", "Main term",
        "All n, +A at x_1", "+A R_1(x_1)", "+A(log x_1 + c_1)",
        "Class 1, +B at x", "+B R_q(x)", "+B(log x/φ + c_q)",
        "Class 1, −B at x_1", "−B R_q(x_1)", "−B(log x_1/φ + c_q)", "±B c_q cancel",
        "Sum of the main-term column", "A · mainPrimeSum/a", "= A(log x_1 + c_1) + B(log x − log x_1)/φ",
        "Subtract it and restore the factor a", "totalRemainder", "= a[A R_1(x_1) + B(R_q(x) − R_q(x_1))]",
    ),
    # TauCeti/Algebra/Module/Submodule/ColengthDvd.lean:82, :175–185; audit_wave5 multiplies.
    "colength-family": (
        "Same determinant, wrong family", "Rows of one ordered family over the 2-adic integers",
        "M = 𝒪^{2}, N = 2𝒪 × 𝒪, P = 2𝒪 × 4𝒪", "Change the family twice",
        "[[1, 0], [0, 1]]", "rows in M", "[[2, 1], [0, 1]]", "rows in N", "[[2, 0], [0, 4]]", "rows in P",
        "U", "det U = 2", "V", "det V = 4", "VU = diag(2, 4), det(VU) = 8",
        "U = [[2, 1], [0, 1]]", "V = [[1, −1], [0, 4]]", "The other order: same determinant",
        "UV = [[2, 2], [0, 4]], det(UV) = 8", "Row (2, 2) ∉ P, since 4 ∤ 2 in 𝒪",
    ),
}
FIGURE_PREFIX = "grh-figure-"
SVG_NS = "{http://www.w3.org/2000/svg}"
AUTHOR_FIGURE = re.compile(r'^\{grh_figure[ \t]+"([^"]+)"\}[ \t]*$', re.M)
SCENE_DEFINITION = re.compile(r'^def \w+ : (?:Drawing\.)?Scene where\s+id := "([^"]+)"', re.M)
FIGURE_MARKUP = re.compile(r'<figure\b(?P<attrs>[^>]*)>.*?</figure>', re.S)
HTML_ID = re.compile(r'\sid="([^"]+)"')

failures = []
link_revs = set()


def get(value, *keys):
    """Follow `keys` through nested dicts, treating missing keys and JSON null alike."""
    for key in keys:
        value = value.get(key) if isinstance(value, dict) else None
    return value


def fail(message):
    failures.append(message)
    print(f"FAIL {message}")


def lean_object(decl):
    return {"context": {"language": "lean", "project": PROJECT}, "native": decl}


def enc(name):
    """VBP's key encoding of a dotted name: one `s<utf-8 hex>/` per component."""
    return "".join(f"s{part.encode().hex()}/" for part in name.split("."))


def realization_key(label, language, role):
    return {"name": f'«["{enc(language)}","{enc(role)}"]»', "node": label}


def reader_document(label):
    return {"context": {"language": "reader", "project": PROJECT},
            "path": f"GRHBlueprint/Reader/{label}.txt"}


def reader_native_role(label):
    return "implementation" if label == "upper_chain_datum" else "statement"


def reader_claim(label):
    if reader_native_role(label) == "implementation":
        scope = ("The reader text faithfully describes the Lean definition of a chain datum, "
                 "including its fields and their conditions.")
    else:
        scope = "The reader statement faithfully restates the Lean statement (signature, with named propositions unfolded)."
    return scope + " The adopted Markdown docstring is included as context."


def chapter_path(label):
    return "module:" + enc("GRHBlueprint.Chapters." + NODES[label]["chapter"])


def adopted_document(label, decl, source, package):
    file = source.split(":")[0]
    owner_module = file.removesuffix(".lean").replace("/", ".")
    key = [enc("GRHBlueprint.Chapters." + NODES[label]["chapter"]),
           [enc(label), [package, [enc(owner_module), enc(decl)]]]]
    return {"context": {"language": "markdown", "project": PROJECT},
            "path": f"{chapter_path(label)}#adopted-docstring:{json.dumps(key, separators=(',', ':'))}"}


def native_requirement(label, decl, role):
    return {"name": role, "subject": {"declaration": {
        "key": realization_key(label, "lean", role), "object": lean_object(decl)}}}


@memoize
def source_docstring(source, package):
    """The `/-- … -/` comment directly above the declaration at `file:line`, or None."""
    file, line = source.split(":")
    path = PACKAGES[package][0] / file
    if not path.is_file():
        return None
    lines = path.read_text(encoding="utf-8").splitlines()
    i = int(line) - 2
    if i >= len(lines):
        return None
    while i >= 0 and not lines[i].rstrip().endswith("-/"):
        if not lines[i].strip():
            return None
        i -= 1
    j = i
    while j >= 0 and "/-" not in lines[j]:
        j -= 1
    if j < 0 or "/--" not in lines[j]:
        return None
    block = "\n".join(lines[j:i + 1])
    return block[block.index("/--") + 3:block.rindex("-/")].strip()


def markdown_text(text):
    """Plain text of the Markdown forms used in adopted source comments."""
    code = []

    def protect_code(match):
        code.append(match[2])
        return f"\ue000{len(code) - 1}\ue001"

    text = re.sub(r"(`+)([^`]+)\1", protect_code, LIST_MARKER.sub("", text))
    text = re.sub(r"\[([^]\n]+)\]\([^\n)]*\)", r"\1", text)
    text = re.sub(r"(?<!\w)(\*\*|__|\*|_)(?!\s)(.+?(?<!\s))\1(?!\w)", r"\2", text, flags=re.S)
    text = re.sub(r"\ue000([0-9]+)\ue001", lambda m: code[int(m[1])], text)
    return " ".join(text.split())


def markdown_items(text):
    """The source list items in order, preserving each item's text boundary."""
    items, current = [], None
    for line in text.splitlines():
        if LIST_MARKER.match(line):
            current = [line]
            items.append(current)
        elif current is not None and line.startswith(" ") and line.strip():
            current.append(line)
        else:
            current = None
    return [markdown_text("\n".join(item)) for item in items]


def html_items(fragment):
    """The ordered `<li>` items of an HTML fragment, each as plain text."""
    return [html_text(item) for item in re.findall(r"<li\b[^>]*>(.*?)</li>", fragment, re.S)]


def html_text(fragment):
    fragment = re.sub(r"</?(p|li|ul|ol|br)\b[^>]*>", " ", fragment)
    return " ".join(html.unescape(re.sub(r"<[^>]+>", "", fragment)).split())


def element_at(text, start):
    """The balanced <div>…</div> element starting at `start`."""
    depth = 0
    for m in DIV_TAG.finditer(text, start):
        depth += -1 if m.group(1) else 1
        if depth == 0:
            return text[start:text.index(">", m.end()) + 1]
    return text[start:]


def statement_body(text, label):
    anchor = text.find(f'id="--informal-preview-{label}--statement"')
    if anchor < 0:
        return None
    m = re.compile(r'<div class="bp_content\b').search(text, anchor)
    return element_at(text, m.start()) if m else None


def query(*args):
    binary = os.environ.get("VBP_BIN")
    if binary:
        command = [str(Path(binary).expanduser().resolve())]
    elif VBP_DEFAULT.is_file() and os.access(VBP_DEFAULT, os.X_OK):
        command = [str(VBP_DEFAULT)]
    else:
        command = ["scripts/ro.sh", "lake", "exe", "vbp"]
    proc = subprocess.run([*command, "query", "--site", str(SITE_ROOT), *args],
                          capture_output=True, text=True)
    lines = [line for line in proc.stdout.splitlines() if line.startswith("{")]
    if proc.returncode != 0 or not lines:
        sys.exit(f"FAIL vbp query {' '.join(args)}: exit {proc.returncode}\n{proc.stderr[-2000:]}")
    return json.loads(lines[-1])


def selected_role(target, axis):
    """The native role a dependency on `target` selects along `axis`."""
    roles = NODES[target]["nativeRoles"]
    return roles[0] if len(roles) == 1 else axis


def check_uses(label, want_s, want_p, previews, pages, uses):
    if uses.get("label") != label:
        fail(f"{label}: uses answered for {uses.get('label')!r}")
    for key in ("statementUses", "proofUses", "uses"):
        if not isinstance(uses.get(key), list):
            fail(f"{label}: uses response lacks the {key} array")
    got_s = [x.get("label") for x in uses.get("statementUses") or []]
    got_p = [x.get("label") for x in uses.get("proofUses") or []]
    if sorted(got_s) != sorted(want_s):
        fail(f"{label}: statement uses {got_s}, expected {want_s}")
    if sorted(got_p) != sorted(want_p):
        fail(f"{label}: proof uses {got_p}, expected {want_p}")
    expected = {t: set() for t in want_s + want_p}
    for t in want_s:
        expected[t].add("statement")
    for t in want_p:
        expected[t].add("proof")
    combined = uses.get("uses") or []
    if sorted(e.get("label") for e in combined) != sorted(expected):
        fail(f"{label}: combined uses {[e.get('label') for e in combined]}, expected {sorted(expected)}")
    for entry in combined:
        target = entry.get("label")
        facets = {d.get("facet") for d in entry.get("dependencies") or []}
        if target in expected and facets != expected[target]:
            fail(f"{label}: combined use of {target} has facets {sorted(facets)}, "
                 f"expected {sorted(expected[target])}")
        key = f"{target}--statement"
        if entry.get("previewKey") != key:
            fail(f"{label}: use of {target} has preview key {entry.get('previewKey')!r}")
        canonical = get(previews.get(key), "href")
        if canonical is None or entry.get("href") != canonical:
            fail(f"{label}: use of {target} links {entry.get('href')!r}, manifest has {canonical!r}")
        if not resolves_to_page_anchor(entry.get("href") or "", pages):
            fail(f"{label}: use of {target} has no page or anchor for {entry.get('href')!r}")
    return len(got_s), len(got_p)


def check_half_plane_relation(label, decl, axioms, assessment):
    """Check the native proof-to-statement relation and its additional evidence."""
    link = {"project": PROJECT, "name": "halfPlaneProof"}
    support = {"subject": {"translation": {"key": link}}, "name": "nativeSupport"}
    proof = realization_key(label, "lean", "proof")
    statement = realization_key(label, "lean", "statement")
    witness = lean_object(decl)
    expected_link = {"kind": "proves", "source": [{"realization": proof}],
                     "target": [{"realization": statement}], "required": [support]}
    links = [row for row in assessment.get("translations") or []
             if get(row, "value", "key") == link]
    if len(links) != 1 or get(links[0], "result", "status") != "complete" or any(
            get(links[0], "value", key) != value for key, value in expected_link.items()):
        fail(f"{label}: halfPlaneProof must be a complete native proof-to-statement relation")

    expected_requirement = {
        "key": support, "expected": {"proves": {"witness": witness}},
        "coverage": "dependencyClosure", "prerequisites": [native_requirement(label, decl, "proof")],
    }
    requirements = [row for row in assessment.get("requirements") or []
                    if get(row, "value", "key") == support]
    if len(requirements) != 1 or requirements[0].get("value") != expected_requirement or (
            get(requirements[0], "result", "status") != "complete"):
        fail(f"{label}: halfPlaneProof has no complete typed requirement for {decl}")

    observed = [row for row in assessment.get("evidence") or [] if row.get("requirement") == support]
    if len(observed) != 1:
        fail(f"{label}: halfPlaneProof has {len(observed)} support observations, expected 1")
    else:
        ev = observed[0]
        obs = get(ev, "observation", "check", "observation") or {}
        checks = {"declaration": witness, "outcome": "passed", "coverage": "dependencyClosure",
                  "proposition": True, "validator": "lean.ownTypeProof"}
        assumptions = obs.get("assumptions")
        if (any(obs.get(key) != value for key, value in checks.items())
                or not isinstance(assumptions, list) or sorted(assumptions) != sorted(axioms)
                or get(ev, "suitability", "matchesCurrentRequirement") is not True):
            fail(f"{label}: halfPlaneProof lacks current Lean evidence for {decl} with axioms {axioms}")
    return support


def check_reader_review(label, assessment):
    """Require the selected, current Astra judgment on the typed claim."""
    translation = {"project": PROJECT, "name": f"{label}.readerCorrespondence"}
    claim = {"translation": translation, "name": "statement"}
    requirement = {"subject": {"claim": {"key": claim}}, "name": "checkCorrespondence"}
    criterion = {"criterion": "mathematicalCorrespondence", "reviewer": "Astra"}
    judgment = f"{label}.astraReaderReview"
    expected_translation = {
        "kind": "correspondence", "required": [],
        "source": [{"realization": realization_key(label, "reader", "statement")}],
        "target": [{"realization": realization_key(label, "lean", reader_native_role(label))},
                   {"realization": realization_key(label, "markdown", "statement")}],
    }
    expected_requirement = {"key": requirement, "expected": {"review": criterion},
                            "coverage": "subject", "prerequisites": []}
    for entries, key, expected in (
        ("translations", translation, expected_translation),
        ("claims", claim, {"required": [requirement], "assumptions": [], "interpretation": reader_claim(label)}),
        ("requirements", requirement, expected_requirement),
    ):
        rows = [r for r in assessment.get(entries) or [] if get(r, "value", "key") == key]
        if (len(rows) != 1 or any(get(rows[0], "value", k) != v for k, v in expected.items())
                or get(rows[0], "result", "status") != "complete"
                or get(rows[0], "result", "localComplete") is not True
                or get(rows[0], "result", "diagnostics")):
            fail(f"{label}: Reader correspondence has no complete typed {entries} record")
    selections = [r for r in assessment.get("reviewSelections") or []
                  if r.get("requirement") == requirement]
    if selections != [{"requirement": requirement, "judgment": judgment}]:
        fail(f"{label}: Reader correspondence has no selected Astra review {judgment}")
    evidence = [r for r in assessment.get("evidence") or [] if r.get("requirement") == requirement]
    expected_observation = criterion | {"outcome": "passed", "coverage": "subject"}
    observation = {}
    if len(evidence) != 1:
        fail(f"{label}: Reader correspondence has {len(evidence)} review observations, expected 1")
    else:
        ev = evidence[0]
        observation = get(ev, "observation", "review", "observation") or {}
        if (ev.get("id") != judgment or ev.get("selectedCurrentReview") is not True
                or get(ev, "suitability", "matchesCurrentRequirement") is not True
                or get(ev, "suitability", "mismatch") is not None
                or any(observation.get(k) != v for k, v in expected_observation.items())
                or not (observation.get("explanation") or "").strip()):
            fail(f"{label}: Reader correspondence lacks current passing Astra evidence")
    return observation.get("explanation") or ""


def check_status(label, row, previews, status):
    decl, source, roles = row["decl"], row["source"], row["nativeRoles"]
    want_s, want_p, axioms = row["statementUses"], row["proofUses"], row["axioms"]
    if status.get("label") != label:
        fail(f"{label}: status answered for {status.get('label')!r}")
    snaps = status.get("sourceDeclarationSnapshots") or []
    if [s.get("name") for s in snaps] != [decl]:
        fail(f"{label}: source snapshots {[s.get('name') for s in snaps]}, expected exactly [{decl}]")
    for snap in snaps:
        if snap.get("association") != "external" or snap.get("facet") != "statement":
            fail(f"{label}: source declaration snapshot is not attached to the statement")
        if get(snap, "sourceSnapshotStatus", "verdict") not in ("complete", "awaiting-capture"):
            fail(f"{label}: snapshot verdict {snap.get('sourceSnapshotStatus')}")

    validation = status.get("validation") or {}
    for key in ("captured", "requiredComplete"):
        if validation.get(key) is not True:
            fail(f"{label}: validation.{key} = {validation.get(key)}")
    details = validation.get("details") or {}
    if details.get("sourceDiagnostics"):
        fail(f"{label}: source diagnostics {details['sourceDiagnostics']}")
    assessment = details.get("assessment") or {}

    # Realizations: native roles, then the authored or adopted prose.
    want_real = [("lean", r) for r in roles]
    want_real.append(("markdown" if row["adopted"] else "verso", "statement"))
    if "proof" in roles:
        want_real.append(("verso", "proof"))
    reader_note = None
    if label in READER_STATEMENTS:
        want_real.append(("reader", "statement"))
        reader_note = check_reader_review(label, assessment)
    got_real = []
    for r in assessment.get("realizations") or []:
        lang, role = get(r, "value", "context", "language"), get(r, "value", "role")
        got_real.append((lang, role))
        if get(r, "result", "diagnostics"):
            fail(f"{label}: {lang}/{role} realization diagnostics {get(r, 'result', 'diagnostics')}")
        if get(r, "value", "context") != {"language": lang, "project": PROJECT}:
            fail(f"{label}: {lang}/{role} realization context {get(r, 'value', 'context')}")
        if get(r, "value", "key") != realization_key(label, lang, role):
            fail(f"{label}: {lang}/{role} realization key {get(r, 'value', 'key')}, "
                 f"expected {realization_key(label, lang, role)}")
        docs = get(r, "value", "documents") or []
        if lang == "markdown":
            want_doc = adopted_document(label, decl, source, row.get("package", "GRH"))
            if docs != [want_doc]:
                fail(f"{label}: adopted Markdown document key {json.dumps(docs)[:300]}, "
                     f"expected {json.dumps(want_doc)[:300]}")
        elif lang == "reader":
            if (docs != [reader_document(label)] or get(r, "value", "declarations") != []
                    or get(r, "value", "required") != []):
                fail(f"{label}: Reader realization has the wrong document or role metadata")
        elif lang == "lean" and label in READER_STATEMENTS and role == reader_native_role(label):
            expected_declaration = {"object": lean_object(decl), "projection": role, "sourceIssues": [],
                                    "required": [native_requirement(label, decl, role)]}
            if get(r, "value", "declarations") != [expected_declaration]:
                fail(f"{label}: Reader correspondence targets the wrong native declaration or projection")
        elif lang == "verso":
            prefix = f"{chapter_path(label)}#selection:"
            path = docs[0].get("path", "") if len(docs) == 1 else ""
            try:
                key = json.loads(path[len(prefix):]) if path.startswith(prefix) else None
            except ValueError:
                key = None
            selection = key[1] if isinstance(key, list) and len(key) == 2 and key[0] == enc(label) else None
            ok = (len(docs) == 1 and docs[0].get("context") == {"language": "verso", "project": PROJECT}
                  and isinstance(selection, list) and len(selection) == 2 and selection[0] == enc("verso")
                  and isinstance(selection[1], list) and len(selection[1]) == 2
                  and selection[1][0] == enc(role) and isinstance(selection[1][1], str)
                  and re.fullmatch(r"[0-9a-f]{64}", selection[1][1]))
            if not ok:
                fail(f"{label}: Verso {role} document key {json.dumps(docs)[:300]}")
    if sorted(got_real) != sorted(want_real):
        fail(f"{label}: realizations {sorted(got_real)}, expected {sorted(want_real)}")
    adopted = get(previews.get(f"{label}--statement"), "adoptedStatementAvailable")
    if bool(adopted) != row["adopted"]:
        fail(f"{label}: manifest adoptedStatementAvailable = {adopted!r}")

    # The proof relation has its own typed contract, separate from declaration roles.
    relation_support = (check_half_plane_relation(label, decl, axioms, assessment)
                        if label == "public_half_plane" else None)

    # Native declaration evidence, bound to its requirement.
    native = {}
    for ev in assessment.get("evidence") or []:
        if relation_support is not None and ev.get("requirement") == relation_support:
            continue
        obs = get(ev, "observation", "check", "observation")
        if obs is None or get(obs, "declaration", "context", "language") != "lean":
            continue
        role = get(ev, "requirement", "name")
        if role in native:
            fail(f"{label}: duplicate native observation for role {role}")
        native[role] = (ev, obs)
    if sorted(native) != sorted(roles):
        fail(f"{label}: native roles {sorted(native)}, expected {sorted(roles)}")
    captured = [get(q, "value", "key") for q in assessment.get("requirements") or []]
    for role, (ev, obs) in native.items():
        if captured.count(native_requirement(label, decl, role)) != 1:
            fail(f"{label}/{role}: requirement key is not exactly one captured requirement")
        checks = {
            "validator": (obs.get("validator"), VALIDATORS.get(role)),
            "outcome": (obs.get("outcome"), "passed"),
            "coverage": (obs.get("coverage"), "dependencyClosure"),
            "witness": (obs.get("declaration"), lean_object(decl)),
            "requirement": (ev.get("requirement"), native_requirement(label, decl, role)),
            "matchesCurrentRequirement": (get(ev, "suitability", "matchesCurrentRequirement"), True),
        }
        assumptions = obs.get("assumptions")
        if not isinstance(assumptions, list) or sorted(assumptions) != sorted(axioms):
            fail(f"{label}/{role}: assumptions {assumptions}, expected exactly {axioms}")
        for name, (got, want) in checks.items():
            if got != want:
                fail(f"{label}/{role}: {name} = {got!r}, expected {want!r}")

    # Dependency selections: one per edge, selecting the target's native role.
    want_sel = sorted([("statement", t) for t in want_s] + [("proof", t) for t in want_p])
    got_sel = []
    for use in details.get("uses") or []:
        axis, target = use.get("role"), get(use, "reference", "label")
        got_sel.append((axis, target))
        if use.get("source") != label:
            fail(f"{label}: dependency on {target} has source {use.get('source')!r}")
        if use.get("targetContext") != {"language": "lean", "project": PROJECT}:
            fail(f"{label}: dependency on {target} has target context {use.get('targetContext')}")
        selection = use.get("selection") or {}
        chosen = selection.get("ok") or []
        if set(selection) != {"ok"} or len(chosen) != 1 or target not in NODES:
            fail(f"{label}: dependency on {target} selection {json.dumps(selection)[:200]}")
            continue
        pick = chosen[0]
        required_role = selected_role(target, axis)
        want = (required_role, target, lean_object(NODES[target]["decl"]))
        got = (pick.get("name"), get(pick, "subject", "declaration", "key", "node"),
               get(pick, "subject", "declaration", "object"))
        if got != want:
            fail(f"{label}: {axis} dependency on {target} selects {got}, expected {want}")
        elif pick != native_requirement(target, NODES[target]["decl"], required_role):
            fail(f"{label}: {axis} dependency on {target} has the wrong realization key")
    if sorted(got_sel) != want_sel:
        fail(f"{label}: dependency selections {sorted(got_sel)}, expected {want_sel}")
    return len(native), got_real, reader_note


@lru_cache(maxsize=256)
def declaration_panels(text):
    """Index all declaration panel offsets in one pass over this page or preview."""
    offsets = {}
    for match in re.finditer(r'data-decl="([^"]+)"', text):
        offsets.setdefault(match[1], []).append(text.rfind("<div", 0, match.start()))
    return offsets


def panels(text, decl):
    return declaration_panels(text).get(decl, ())


def check_panel(label, decl, source, package, where, text, at, docstring):
    file, line = source.split(":")
    _, repo, revision, path_prefix = PACKAGES[package]
    repo_file = path_prefix + file
    window = element_at(text, at)
    links = list(SOURCE_LINK.finditer(window))
    if len(links) != 1 or len(ANY_SOURCE_LINK.findall(window)) != 1:
        fail(f"{label}: panel for {decl} in {where} has {len(ANY_SOURCE_LINK.findall(window))} source "
             f"links ({len(links)} well-formed), expected exactly 1")
    for m in links:
        link_revs.add(m.group("rev"))
        start = int(m.group("start"))
        end = int(m.group("end")) if m.group("end") else start
        if m.group("repo") != repo or m.group("rev") != revision:
            fail(f"{label}: {where} links {m.group('repo')}@{m.group('rev')}, "
                 f"expected {repo}@{revision}")
        if m.group("file") != repo_file or not start <= int(line) <= end:
            fail(f"{label}: {where} links {m.group('file')}#L{start}-L{end}, expected {repo_file} around {line}")
    doc_m = re.search(r'<div class="docstring">', window)
    if docstring is not None:
        if doc_m is None:
            fail(f"{label}: panel docstring for {decl} in {where} missing from {package}:{file}")
        elif html_text(element_at(window, doc_m.start())) != markdown_text(docstring):
            fail(f"{label}: panel docstring for {decl} in {where} differs from {package}:{file}")
    return len(links)


def check_source_links(label, row, pages, cache):
    decl, source, package = row["decl"], row["source"], row.get("package", "GRH")
    path = PACKAGES[package][0] / source.split(":")[0]
    if not path.is_file():
        fail(f"{label}: expected source file {path} does not exist")
    docstring = source_docstring(source, package)
    page_panels = [(name, text, at) for name, text in pages.items() for at in panels(text, decl)]
    preview = cache.get(f"Informal.LeanCodePreview.{decl}") or ""
    cache_panels = [(f"cache:{decl}", preview, at) for at in panels(preview, decl)]
    links = 0
    for kind, found in (("chapter", page_panels), ("cached", cache_panels)):
        if len(found) != 1:
            fail(f"{label}: {len(found)} {kind} panels for {decl}, expected exactly 1")
        for where, text, at in found:
            links += check_panel(label, decl, source, package, where, text, at, docstring)
    return links


def check_bodies(label, row, pages, cache):
    """Adopted statement bodies, rendered and cached, against the source comment."""
    source, package = row["source"], row.get("package", "GRH")
    docstring = source_docstring(source, package)
    if docstring is None:
        fail(f"{label}: no /-- … -/ comment at {package}:{source}")
        return
    want = markdown_text(docstring)
    chapter = CHAPTERS[NODES[label]["chapter"]] + "/index.html"
    for where, text in ((chapter, pages.get(chapter, "")), ("cache", cache.get(f"{label}--statement", ""))):
        body = statement_body(text, label) if where != "cache" else text
        got = html_text(body) if body else None
        want_items = markdown_items(docstring)
        if body is not None and html_items(body) != want_items:
            got_items = html_items(body)
            fail(f"{label}: {where} statement list items differ from the source bullets "
                 f"({len(got_items)} vs {len(want_items)}): {got_items!r:.200}")
        if got != want:
            fail(f"{label}: {where} statement body differs from the source comment: "
                 f"{(got or '')[:120]!r} vs {want[:120]!r}")


def check_explicit_statement(label, row, pages, cache):
    source, package = row["source"], row.get("package", "GRH")
    if source_docstring(source, package) is not None:
        fail(f"{label}: explicit Verso statement used despite a declaration docstring")
    chapter = CHAPTERS[row["chapter"]] + "/index.html"
    rendered = statement_body(pages.get(chapter, ""), label)
    cached = cache.get(f"{label}--statement")
    for where, body in ((chapter, rendered), ("cache", cached)):
        if not body or not html_text(body):
            fail(f"{label}: {where} explicit statement body is empty")


def load_catalog(path):
    """Validate the independently authored expectation file before reading site output."""
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        sys.exit(f"FAIL catalog {path}: {exc}")
    chapters, nodes = get(data, "chapters"), get(data, "nodes")
    if not isinstance(chapters, dict) or not chapters or not isinstance(nodes, dict) or not nodes:
        sys.exit(f"FAIL catalog {path}: expected nonempty chapters and nodes objects")
    slugs = []
    for module, slug in chapters.items():
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module) or not isinstance(slug, str) or (
            not slug or Path(slug).name != slug or slug in {".", ".."} or f"{slug}/index.html" in FIXED_PAGES
        ):
            fail(f"catalog chapter {module!r}: invalid page slug {slug!r}")
        else:
            slugs.append(slug)
    if len(set(slugs)) != len(slugs):
        fail("catalog: two chapters have the same page slug")

    lists = ("statementUses", "proofUses", "nativeRoles", "axioms")
    graph = {}
    declarations = set()
    for label, row in nodes.items():
        if not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_-]*", label) or not isinstance(row, dict) or (
            set(row) - {"package"} != CATALOG_NODE_KEYS
        ):
            fail(f"catalog {label!r}: invalid label or node fields")
            continue
        if not isinstance(row["chapter"], str) or row["chapter"] not in chapters:
            fail(f"catalog {label}: unknown chapter {row['chapter']!r}")
        package = row.get("package", "GRH")
        if not isinstance(package, str) or package not in PACKAGES:
            fail(f"catalog {label}: unknown source package {package!r}")
        decl = row["decl"]
        if not isinstance(decl, str) or not decl or decl in declarations:
            fail(f"catalog {label}: empty or repeated declaration {decl!r}")
        else:
            declarations.add(decl)
        source = row["source"]
        match = re.fullmatch(r"([^:]+\.lean):([1-9][0-9]*)", source) if isinstance(source, str) else None
        if not match or Path(match[1]).is_absolute() or ".." in Path(match[1]).parts:
            fail(f"catalog {label}: invalid source location {source!r}")
        if type(row["adopted"]) is not bool:
            fail(f"catalog {label}: 'adopted' must be a boolean")
        for field in lists:
            values = row[field]
            if not isinstance(values, list) or not all(isinstance(v, str) and v for v in values):
                fail(f"catalog {label}: {field} must be a list of nonempty strings")
                break
            if len(set(values)) != len(values):
                fail(f"catalog {label}: repeated entry in {field}")
        else:
            if set(row["nativeRoles"]) not in ({"statement"}, {"implementation"}, {"statement", "proof"}):
                fail(f"catalog {label}: invalid native roles {row['nativeRoles']}")
            statement, proof = set(row["statementUses"]), set(row["proofUses"])
            if overlap := statement & proof:
                fail(f"catalog {label}: statement/proof dependency overlap {sorted(overlap)}")
            if dangling := (statement | proof) - nodes.keys():
                fail(f"catalog {label}: dangling dependencies {sorted(dangling)}")
            graph[label] = statement | proof
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as exc:
        fail(f"catalog: dependency cycle {' -> '.join(exc.args[1])}")
    check_reachability(graph)
    if not failures:
        check_paths(data.get("paths", []), nodes)
    if failures:
        sys.exit(1)
    return chapters, nodes


def check_reachability(graph):
    if missing := PUBLIC_CONCLUSIONS - graph.keys():
        fail(f"catalog: missing public conclusions {sorted(missing)}")
    pending = list(PUBLIC_CONCLUSIONS)
    reached = set()
    while pending:
        label = pending.pop()
        if label not in reached:
            reached.add(label)
            pending.extend(graph.get(label, ()))
    if detached := graph.keys() - reached:
        fail(f"catalog: nodes detached from the public conclusions {sorted(detached)}")


def check_paths(paths, nodes):
    """Check catalog structure. check_spine_terms.lean checks each named Lean hop."""
    if not isinstance(paths, list):
        fail("catalog: paths must be an array")
        return
    seen = set()
    for number, row in enumerate(paths, start=1):
        if not isinstance(row, dict) or set(row) != {"from", "axis", "to", "via"} or not all(
            isinstance(row[key], str) for key in ("from", "axis", "to")
        ):
            fail(f"catalog path {number}: expected from, axis, to, and via")
            continue
        start, axis, end, via = row["from"], row["axis"], row["to"], row["via"]
        edge = (start, axis, end)
        context = f"catalog path {start} ({axis}) -> {end}"
        if edge in seen:
            fail(f"{context}: duplicated edge path")
        seen.add(edge)
        if axis not in ("statement", "proof") or start not in nodes or end not in nodes[start][f"{axis}Uses"]:
            fail(f"{context}: does not correspond to a declared dependency")
        if not isinstance(via, list) or not via or not all(isinstance(name, str) and name for name in via):
            fail(f"{context}: 'via' must be a nonempty array of declaration names")
        elif len(set(via)) != len(via):
            fail(f"{context}: repeated intermediate declaration")


def check_revision():
    """Require both the committed gitlink and the checked out sources to match our links."""
    try:
        gitlink = subprocess.check_output(["git", "ls-tree", "HEAD", "--", str(GRH)], text=True).strip()
        checkout = subprocess.check_output(["git", "-C", str(GRH), "rev-parse", "HEAD"], text=True).strip()
    except (OSError, subprocess.CalledProcessError) as exc:
        fail(f"cannot verify the pinned {GRH} revision: {exc}")
        return
    if gitlink != f"160000 commit {PUBLISHED_REV}\t{GRH}":
        fail(f"{GRH} gitlink is {gitlink!r}, expected {PUBLISHED_REV}")
    if checkout != PUBLISHED_REV:
        fail(f"{GRH} checkout is {checkout}, expected {PUBLISHED_REV}")
    if not any(row.get("package") == "TauCeti" for row in NODES.values()):
        return
    try:
        lock = json.loads((GRH / "lake-manifest.json").read_text(encoding="utf-8"))
        tau_entries = [p for p in lock["packages"] if p.get("name") == "TauCeti"]
        checkout = subprocess.check_output(["git", "-C", str(TAUCETI_ROOT), "rev-parse", "HEAD"],
                                           text=True).strip()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        fail(f"cannot verify the pinned TauCeti revision: {exc}")
        return
    if len(tau_entries) != 1 or any(
        p.get("url") != f"https://github.com/{TAUCETI_REPO}" or p.get("rev") != TAUCETI_REV
        for p in tau_entries
    ):
        fail(f"TauCeti lock does not match {TAUCETI_REPO}@{TAUCETI_REV}")
    if checkout != TAUCETI_REV:
        fail(f"TauCeti checkout is {checkout}, expected {TAUCETI_REV}")


def check_pages(expected):
    published = {p.relative_to(SITE).as_posix() for p in SITE.rglob("*.html")}
    for page in sorted(expected - published):
        fail(f"missing page {page}")
    for page in sorted(published - expected):
        fail(f"unexpected (stale?) page {page}")


def check_keys(what, actual, expected):
    if sorted(actual) != sorted(expected):
        fail(f"{what}: extra {sorted(set(actual) - set(expected))}, "
             f"missing {sorted(set(expected) - set(actual))}, count {len(actual)} vs {len(expected)}")


def chapter_page(href):
    return (Path(unquote(href.partition("#")[0])) / "index.html").as_posix()


@lru_cache(maxsize=64)
def page_ids(text):
    return Counter(HTML_ID.findall(text))


def resolves_to_page_anchor(href, pages):
    anchor = unquote(href.partition("#")[2])
    return bool(anchor) and anchor in page_ids(pages.get(chapter_page(href), ""))


def check_chapter_order(pages):
    contents = re.search(r'<ol class="section-toc">(.*?)</ol>', pages.get("index.html", ""), re.S)
    chapter_pages = [f"{CHAPTERS[chapter]}/index.html" for chapter in CHAPTER_ORDER]
    links = re.findall(r'<a href="([^"]+)"', contents[1]) if contents else []
    chapter_links = [html.unescape(href) for href in links if chapter_page(href) in chapter_pages]
    actual = [chapter_page(href) for href in chapter_links]
    if actual != chapter_pages:
        fail(f"landing page chapter order: {actual}, expected {chapter_pages}")
    for href in chapter_links:
        if not resolves_to_page_anchor(href, pages):
            fail(f"landing page chapter link has no destination anchor: {href}")


def html_attribute(tag, name):
    match = re.search(rf'\s{re.escape(name)}="([^"]*)"', tag)
    return html.unescape(match[1]) if match else None


def check_reader_manifest(manifest):
    """Verify the reviewed Reader text, its native target, and the adopted docstring."""
    reader_rows = []
    reader_chapters = set()
    for node in manifest["nodes"]:
        label = node["label"]
        display = node.get("realizations") or {}
        rows = display.get("realizations") or []
        readers = [r for r in rows if r.get("language") == "reader"]
        reader_rows.extend([label] * len(readers))
        links = [r for r in display.get("links") or [] if r.get("kind") == "correspondence"]
        if label not in READER_STATEMENTS:
            if links:
                fail(f"{label}: unexpected Reader correspondence display")
            continue
        if len(readers) != 1 or len(links) != 1:
            fail(f"{label}: display must have one Reader statement and one correspondence")
            continue
        reader_chapters.add(NODES[label]["chapter"])

        filename = f"{label}.txt"
        try:
            text = (READER_ROOT / filename).read_bytes().decode("utf-8")
        except (OSError, UnicodeError) as exc:
            fail(f"{label}: cannot read Reader source {filename}: {exc}")
        else:
            reader = readers[0]
            if not text.strip() or reader.get("documents") != [{"name": filename, "text": text}]:
                fail(f"{label}: captured Reader text differs from {filename}")
            if (reader.get("slug"), reader.get("role"), reader.get("project")) != (
                    "reader.statement", "statement", PROJECT):
                fail(f"{label}: wrong Reader statement display metadata")

        source = NODES[label]
        docstring = source_docstring(source["source"], source.get("package", "GRH"))
        adopted = [d for r in rows if r.get("slug") == "markdown.statement"
                   for d in r.get("documents") or []]
        if len(adopted) != 1 or not docstring or adopted[0].get("text") != docstring:
            fail(f"{label}: captured Markdown text differs from its owning Lean docstring")

        link = links[0]
        expected_link = {"name": f"{label}.readerCorrespondence", "status": "complete",
                         "reviewOutOfDate": False,
                         "source": [{"node": label, "slug": "reader.statement"}],
                         "target": [{"node": label, "slug": f"lean.{reader_native_role(label)}"},
                                    {"node": label, "slug": "markdown.statement"}]}
        if any(link.get(k) != v for k, v in expected_link.items()):
            fail(f"{label}: Reader correspondence display lacks the current Lean and Markdown targets")
        claims = link.get("claims") or []
        expected_claim = {"name": "statement", "status": "complete", "reviewOutOfDate": False,
                          "reviewers": ["Astra"], "assumptions": [], "interpretation": reader_claim(label)}
        if len(claims) != 1 or any(claims[0].get(k) != v for k, v in expected_claim.items()):
            fail(f"{label}: Reader correspondence display has no current reviewed Astra claim")

        through = [expected_link["name"]]
        prose_roles = {"markdown.statement", "reader.statement"}
        for realization in rows:
            slug = realization.get("slug")
            linked = slug in prose_roles
            want = through if linked else []
            if realization.get("checkedThrough") != want:
                fail(f"{label}: {slug} checkedThrough must be {want}")
            if linked and (realization.get("status"), realization.get("localComplete"),
                           realization.get("requirements")) != ("unassessed", False, []):
                fail(f"{label}: {slug} must retain its unassessed realization status and no own requirements")

        views = display.get("views") or []
        expected_views = [
            ("lean", sorted(f"lean.{role}" for role in source["nativeRoles"]), "complete", "", []),
            ("markdown", ["markdown.statement"], "linked", "", through),
            ("reader", ["reader.statement"], "linked", "", through),
        ]
        got_views = [(v.get("language"), sorted(v.get("realizations") or []), v.get("status"), v.get("role"),
                      v.get("through"))
                     for v in views]
        if got_views != expected_views:
            fail(f"{label}: expected complete Lean view and Markdown and Reader views linked "
                 "through the current correspondence")
    check_keys("Reader statement manifest cohort", reader_rows, READER_STATEMENTS)
    check_keys("Reader chapter coverage", reader_chapters, CHAPTER_ORDER)
    return len(reader_rows), len(reader_chapters)


def check_comparison_routes(pages):
    """Comparison pages use hash addresses on their owning chapters."""
    routes = {f"{label}/{label}.readerCorrespondence": label for label in READER_STATEMENTS}
    routes["public_half_plane/halfPlaneProof"] = "public_half_plane"
    comparisons = {}
    for name, text in pages.items():
        wanted = {address for address, owner in routes.items()
                  if name == CHAPTERS[NODES[owner]["chapter"]] + "/index.html"}
        triggers = list(COMPARISON_TRIGGER.finditer(text))
        addresses = [html_attribute(m[0], "data-bp-popup-address") or "" for m in triggers]
        check_keys(f"{name} comparison route addresses", addresses, wanted)
        template = re.compile(r'[^<]*</button><template data-bp-popup-template>(.*?)</template>', re.S)
        for address, trigger in zip(addresses, triggers):
            body = template.match(text, trigger.end())
            if not body or html_attribute(trigger[0], "aria-haspopup") != "dialog":
                fail(f"{name}: comparison route {address!r} has no accessible trigger and adjacent template")
            elif address in wanted:
                comparisons[address] = body[1]
    return comparisons


def check_reader_views(pages):
    """Check the card menus and panels from which the runtime builds the page switcher."""
    for name, text in pages.items():
        switchers = list(re.finditer(r'<span\b[^>]*\bdata-bp-view-switcher="([^"]+)"[^>]*>', text))
        wanted = {label for label in READER_STATEMENTS
                  if name == CHAPTERS[NODES[label]["chapter"]] + "/index.html"}
        check_keys(f"{name} realization switcher cohort", [m[1] for m in switchers], wanted)
        if wanted:
            check_reader_page_modules(name, text)
        for switcher, next_switcher in zip_longest(switchers, switchers[1:]):
            label = switcher[1]
            fragment = text[switcher.end():next_switcher.start() if next_switcher else None]
            wrappers = [m for m in re.finditer(r'<div class="bp_wrapper bp_realizations_wrapper"[^>]*>', fragment)
                        if html_attribute(m[0], "data-bp-owner") == label]
            if len(wrappers) != 1:
                fail(f"{label}: expected one local realizations wrapper, found {len(wrappers)}")
            else:
                wrapper = element_at(fragment, wrappers[0].start())
                addresses = [html_attribute(m[0], "data-bp-popup-address") or ""
                             for m in COMPARISON_TRIGGER.finditer(wrapper)]
                expected_addresses = [f"{label}/{label}.readerCorrespondence"]
                if label == "public_half_plane":
                    expected_addresses.append("public_half_plane/halfPlaneProof")
                check_keys(f"{label} card comparison route addresses", addresses, expected_addresses)
            menu = re.search(r'<template data-bp-view-menu>(.*?)</template>', fragment, re.S)
            choices = re.findall(r'<button\b[^>]*\brole="menuitemradio"[^>]*>', menu[1]) if menu else []
            got_choices = [(html_attribute(tag, "data-bp-view-choice"),
                            html_attribute(tag, "data-bp-view-name")) for tag in choices]
            if (html_attribute(switcher[0], "data-bp-view-default") != "lean"
                    or got_choices != list(READER_VIEWS.items())):
                fail(f"{label}: rendered menu must offer Lean, Markdown, and Reader, with Lean as default")
            got_marks = [(html_attribute(tag, "data-bp-view-status"), html_attribute(tag, "data-bp-view-symbol"),
                          html_attribute(tag, "data-bp-view-status-text")) for tag in choices]
            linked_mark = ("linked", "✓", REVIEWED_VIEW)
            if got_marks != [("complete", "✓", "complete"), linked_mark, linked_mark]:
                fail(f"{label}: rendered menu must mark Markdown and Reader as {REVIEWED_VIEW}")
            heading_marks = re.findall(r'<span\b[^>]*\bdata-bp-view-mark="[^"]+"[^>]*>',
                                       fragment[:menu.start()] if menu else "")
            named_marks = [(html_attribute(tag, "data-bp-view-mark"), html_attribute(tag, "title"))
                           for tag in heading_marks if "bp_realization_status_linked" in tag]
            if named_marks != [(lang, f"Viewing the {READER_VIEWS[lang]} realization: {REVIEWED_VIEW}")
                               for lang in ("markdown", "reader")]:
                fail(f"{label}: heading marks must describe both linked prose views")
            code = re.findall(r'<code>(.*?)</code>', menu[1], re.S) if menu else []
            decl = NODES.get(label, {}).get("decl", "")
            breakable = re.sub(r"([._])", r"\1<wbr>", decl)
            if [re.sub(r"<wbr\s*/?>", "<wbr>", name) for name in code] != [breakable]:
                fail(f"{label}: Lean menu name must allow breaks after its dots and underscores")

            panels = [m for m in re.finditer(r'<div\b[^>]*\bdata-bp-view-panel="[^"]+"[^>]*>', fragment)
                      if html_attribute(m[0], "data-bp-owner") == label]
            if [html_attribute(m[0], "data-bp-view-panel") for m in panels] != ["markdown", "reader"]:
                fail(f"{label}: missing rendered Markdown or Reader panel")
            for panel in panels:
                body = element_at(fragment, panel.start())
                notes = re.findall(r'<p class="bp_comparison_note bp_checked_through">(.*?)</p>', body, re.S)
                address = f"compare {label}/{label}.readerCorrespondence"
                if ([html_text(note) for note in notes] != [CHECKED_THROUGH_NOTE]
                        or f'data-bp-popup-opens="{address}"' not in body
                        or 'class="bp_explain"' in body):
                    fail(f"{label}: rendered {html_attribute(panel[0], 'data-bp-view-panel')} panel "
                         "must identify and open its complete correspondence")
        if wanted:
            check_reader_prose_styles(name, text)
    check_reader_runtime()


def check_reader_page_modules(name, page):
    head = page.partition("</head>")[0]
    script = lambda path: f'<script type="module" src="{path}">'
    labels = script(COMPARISON_LABELS_MODULE)
    runtime = script(PAGE_RUNTIME_MODULE)
    if page.count(runtime) != 1:
        fail(f"{name}: missing or repeated realization switcher runtime")
    if page.count(labels) != 1 or not 0 <= head.find(labels) < head.find(runtime):
        fail(f"{name}: comparison label hydrator must load once in the head before the page runtime")


def check_reader_prose_styles(name, page):
    styles = "\n".join(re.findall(r"<style\b[^>]*>(.*?)</style>", page, re.S))
    rules = re.findall(r"([^{}]+)\{([^{}]*)\}", re.sub(r"/\*.*?\*/", "", styles, flags=re.S))
    expected = {
        ".bp_comparison_document pre": {"white-space": "pre", "overflow-x": "auto"},
        ".bp_comparison_document_prose pre": {
            "white-space": "pre-wrap", "overflow-wrap": "anywhere",
            "font-family": "var(--verso-text-font-family, inherit)",
        },
        ".bp_comparison_document_prose pre code": {"font-family": "var(--verso-text-font-family, inherit)"},
        LINKED_SEGMENT_STATUS: {"white-space": "normal"},
    }
    for selector, want in expected.items():
        declarations = {}
        for selectors, body in rules:
            if selector in [s.strip() for s in selectors.split(",")]:
                declarations.update((k.strip(), v.strip())
                                    for k, v in (p.split(":", 1) for p in body.split(";") if ":" in p))
        if any(declarations.get(k) != v for k, v in want.items()):
            if selector == LINKED_SEGMENT_STATUS:
                fail(f"{name}: narrow radio rows must allow the full linked review badge to wrap")
            else:
                fail(f"{name}: comparison prose must wrap in the proportional text font while code scrolls "
                     f"({selector})")


def check_reader_runtime():
    """Audit the shipped runtime wiring. Chromium exercises its behavior."""
    runtime = SITE / "-verso-data"
    module = SITE / PAGE_RUNTIME_MODULE
    views = runtime / "Informal/Block/realization-views.mjs"
    if not views.is_file() or not module.is_file() or "startRealizationViews(preview)" not in module.read_text():
        fail("missing realization view initialization for page-wide switching")
    if not (runtime / "Informal/Block/realization-popups.mjs").is_file() or (
            module.is_file() and "startRealizationPopups(preview)" not in module.read_text()):
        fail("missing realization popup initialization for comparison routes")
    labels = SITE / COMPARISON_LABELS_MODULE
    hook = labels.read_text(encoding="utf-8") if labels.is_file() else ""
    if (not re.search(r'import\s*\{\s*registerPreviewHydrator\s*\}\s*from\s*[\'"]'
                      r'\./Commands/preview-runtime-hydration\.mjs[\'"]', hook)
            or not re.search(r'registerPreviewHydrator\(\s*[\'"]grhComparisonLabels[\'"]\s*,', hook)):
        fail("comparison label hydrator: generated module must register the shared VBP hydration hook")
    if not views.is_file():
        return
    js = views.read_text(encoding="utf-8")
    actions = {
        "syncRadioTabStops": ('querySelectorAll(\'[role="radio"]\')', 'getAttribute("aria-checked") === "true"',
                              "radio.tabIndex = radio === checked ? 0 : -1"),
        "bindRadioKeys": ('addEventListener("keydown"', "ArrowRight: 1", "ArrowDown: 1", "ArrowLeft: -1",
                          "ArrowUp: -1", '"Home"', '"End"', "document.activeElement", "ev.preventDefault()",
                          "(index + steps[ev.key] + radios.length) % radios.length", "radios[next].click()",
                          'querySelector(\'[role="radio"][aria-checked="true"]\')', "checked.focus()"),
        "applyCard": ('setAttribute("aria-checked"', "syncRadioTabStops(card.segments)"),
        "buildSegments": ('setAttribute("role", "radio")', "bindRadioKeys(row)"),
        "renderBar": ('setAttribute("role", "radio")', "syncRadioTabStops(control)"),
        "buildBar": ("bindRadioKeys(control)",),
    }
    for function, fragments in actions.items():
        body = re.search(rf"^function {function}\([^\n]*\) \{{(.*?)^\}}", js, re.M | re.S)
        if not body or any(fragment not in body[1] for fragment in fragments):
            fail(f"realization view runtime: {function} lacks keyboard selection, focus, or roving tab stops")


def comparison_slots(sides):
    return [[html.unescape(key) for key in re.findall(r'data-bp-preview-slot="([^"]+)"', side)]
            for side in sides]


def check_reader_signature(label, decl, cached, chapter):
    """Require the full declaration signature in both layouts and the owning panel."""
    def signatures(fragment):
        hits = panels(fragment, decl)
        return [html_text(pre) for pre in re.findall(
            r'<pre class="bp_external_decl_signature[^"]*">(.*?)</pre>',
            element_at(fragment, hits[0]), re.S)] if len(hits) == 1 else []

    displayed = signatures(cached)
    prefix = rf"^(?:theorem|structure) {re.escape(decl)}(?:\.\{{[^}}]+\}})? [\[({{:]"
    if (len(displayed) != 2 or displayed[0] != displayed[1]
            or displayed != signatures(chapter)
            or not re.match(prefix, displayed[0]) or " : " not in displayed[0]):
        fail(f"{label}: attached Lean comparison preview must contain the exact owning declaration signature")

    groups = list(re.finditer(r'<div class="bp_external_decl_section"[^>]*\brole="group"[^>]*>', cached))
    group_titles = []
    for group in groups:
        body = element_at(cached, group.start())
        heading = re.search(r'<p class="bp_external_decl_section_label"[^>]*>(.*?)</p>', body, re.S)
        owning_id = html_attribute(group[0], "aria-labelledby")
        heading_id = html_attribute(heading[0], "id") if heading else None
        if not owning_id or owning_id != heading_id or cached.count(f' id="{owning_id}"') != 1:
            fail(f"{label}: cached Lean preview group must reference its own unique heading before hydration")
        if heading:
            group_titles.append(html_text(heading[1]))
    if label == "upper_chain_datum" and group_titles != ["Extends", "Fields"]:
        fail(f"{label}: attached Lean structure preview must preserve Extends and Fields groups")


def check_reader_comparison(label, row, popup, rationale, pages, cache):
    sides = re.findall(r'<section class="bp_comparison_side">(.*?)</section>', popup, re.S)
    side_names = re.findall(r'<span class="bp_comparison_side_name">([^<]+)</span>', popup)
    documents = [(i, html_attribute(tag, "data-bp-document-node"), html_attribute(tag, "data-bp-document-slug"),
                  html_attribute(tag, "data-bp-document-index"))
                 for i, side in enumerate(sides) for tag in re.findall(r'<pre\b[^>]+>', side)]
    claim_text = re.findall(r'<p class="bp_comparison_claim_text">(.*?)</p>', popup, re.S)
    review_text = re.findall(r'<p class="bp_comparison_review">(.*?)</p>', popup, re.S)
    code_key = f"Informal.LeanCodePreview.{row['decl']}"
    statement_key = f"{label}--statement"
    if (side_names != ["Reader statement", f"Lean {reader_native_role(label)}", "Markdown statement"]
            or len(sides) != 3
            or documents != [(0, label, "reader.statement", "0")]
            or [html_text(claim) for claim in claim_text] != [reader_claim(label)]
            or [html_text(review) for review in review_text] != ["✓ reviewed by Astra"]):
        fail(f"{label}: rendered comparison lacks the Reader text, native declaration, adopted docstring, "
             "or Astra review")
    if comparison_slots(sides) != [[], [code_key], [statement_key]]:
        fail(f"{label}: comparison must open its own Lean signature and rendered Markdown previews")
    for i, status in ((0, "linked"), (1, "complete"), (2, "linked")):
        if len(sides) > i and f'class="bp_realization_status bp_realization_status_{status}"' not in sides[i]:
            fail(f"{label}: comparison side {i + 1} must be marked {status}")
    if not sides or not re.search(
            r'<figure class="bp_comparison_document bp_comparison_document_prose"><figcaption>'
            rf'{re.escape(label)}\.txt</figcaption><pre\b', sides[0]):
        fail(f"{label}: comparison Reader text must occupy a wrapped prose document")
    chapter = pages.get(f"{CHAPTERS[row['chapter']]}/index.html", "")
    check_reader_signature(label, row["decl"], cache.get(code_key, ""), chapter)
    # check_bodies verifies this rendered statement cache entry against the pinned docstring.
    approvals = re.findall(r'<li class="bp_evidence bp_evidence_review bp_evidence_selected">(.*?)</li>', popup, re.S)
    if (len(approvals) != 1
            or html_text(approvals[0].partition("<q")[0]) != "Astra approves · selected"
            or [html_text(q) for q in re.findall(r'<q class="bp_evidence_note">(.*?)</q>', approvals[0], re.S)]
            != [" ".join(rationale.split())]
            or '<span class="bp_realization_requirement_text">Mathematical correspondence review by Astra</span>'
            not in popup or '<span class="bp_realization_status bp_realization_status_complete">✓ met</span>' not in popup):
        fail(f"{label}: comparison route lacks the selected Astra review rationale or met requirement")
    if 'class="bp_explain"' in popup:
        fail(f"{label}: complete correspondence comparison has an unfinished-link explanation")


def check_proof_comparison(popup, row):
    decl, axioms = row["decl"], row["axioms"]
    printed = re.findall(r'<li class="bp_evidence bp_evidence_axioms">(.*?)</li>', popup, re.S)
    sides = re.findall(r'<section class="bp_comparison_side">(.*?)</section>', popup, re.S)
    if (comparison_slots(sides) != [[f"Informal.LeanCodePreview.{decl}"]]
            or len(printed) != 1 or sorted(re.findall(r'<code>([^<]+)</code>', printed[0])) != sorted(axioms)
            or f'<span class="bp_realization_requirement_text"><code>{decl}</code> proves it</span>' not in popup
            or '<span class="bp_realization_status bp_realization_status_complete">✓ met</span>' not in popup
            or 'class="bp_explain"' in popup):
        fail("public_half_plane: halfPlaneProof comparison lacks its met Lean requirement and exact axioms")


def check_requirement_projection(label, requirements, ref, contract, evidence):
    """Compare display fields with the selected, complete contract and its evidence."""
    want = {"ref": ref, "name": ref["name"], "status": "complete", "localStatus": "complete",
            "reviewOutOfDate": False, "reasons": [], "waitsOn": [], "inCycle": False} | contract
    row = requirements[0] if len(requirements) == 1 else {}
    observations = row.get("evidence") or []
    observation = observations[0] if len(observations) == 1 else {}
    assumptions = observation.get("assumptions")
    if isinstance(assumptions, list):
        observation = observation | {"assumptions": sorted(assumptions)}
    if any(row.get(k) != v for k, v in want.items()) or observation != evidence:
        fail(f"{label}: displayed {ref['subject']} requirement differs from its current selected evidence")


def check_reader_projection(label, row, display, rationale, realizations, why):
    captured = {"label": label, "asOf": "captured-build"}
    if (any(realizations.get(k) != v for k, v in captured.items())
            or realizations.get("realizations") != display):
        fail(f"{label}: realizations query differs from the captured display")

    links = display.get("links") or []
    correspondence = f"{label}.readerCorrespondence"
    expected_links = [correspondence] + (["halfPlaneProof"] if label == "public_half_plane" else [])
    check_keys(f"{label} displayed realization links", [link["name"] for link in links], expected_links)
    for link in links:
        name = link["name"]
        if name == correspondence:
            claims = link.get("claims") or []
            requirements = (claims[0].get("requirements") or []) if len(claims) == 1 else []
            ref = {"node": label, "kind": "claim", "subject": name, "claim": "statement",
                   "declaration": "", "name": "checkCorrespondence"}
            contract = {"kind": "review", "criterion": "mathematicalCorrespondence", "reviewer": "Astra"}
            evidence = {"kind": "review", "current": True, "mismatch": "", "outcome": "passed",
                        "reviewer": "Astra", "selected": True, "note": rationale, "assumptions": []}
            if link.get("reasons") != [] or link.get("requirements") != []:
                fail(f"{label}: Reader correspondence display has unexpected link-level requirements or reasons")
        elif label == "public_half_plane" and name == "halfPlaneProof":
            requirements = link.get("requirements") or []
            ref = {"node": label, "kind": "link", "subject": name, "claim": "",
                   "declaration": "", "name": "nativeSupport"}
            contract = {"kind": "proves", "witness": row["decl"]}
            evidence = {"kind": "check", "current": True, "mismatch": "", "outcome": "passed",
                        "reviewer": "", "selected": False, "note": "", "assumptions": sorted(row["axioms"])}
            want_link = {"kind": "proves", "status": "complete", "reviewOutOfDate": False,
                         "claims": [], "reviewers": [], "reasons": [],
                         "source": [{"node": label, "slug": "lean.proof"}],
                         "target": [{"node": label, "slug": "lean.statement"}]}
            if any(link.get(k) != v for k, v in want_link.items()):
                fail(f"{label}: halfPlaneProof display has the wrong endpoints or status")
        else:
            continue
        check_requirement_projection(label, requirements, ref, contract, evidence)

    # The linked statements are covered by the complete correspondence.
    # The independent authored Verso proof still has no own requirements.
    expected_names = ["verso.proof"] if "proof" in row["nativeRoles"] else []
    explanations = why.get("explanations")
    expected_explanations = [
        {"kind": "realization", "name": name, "status": "unassessed", "localComplete": False,
         "reasons": [], "blocking": [], "causes": [], "start": None, "note": "no-requirements"}
        for name in expected_names
    ]
    if any(why.get(k) != v for k, v in captured.items()) or explanations != expected_explanations:
        fail(f"{label}: why-not-complete must omit linked statements and retain any unassessed Verso proof")


def check_prose_references(pages, previews, cache):
    src_root = Path("GRHBlueprint")
    sources = {"index.html": src_root / "Blueprint.lean"}
    sources.update({f"{slug}/index.html": src_root / "Chapters" / f"{chapter}.lean"
                    for chapter, slug in CHAPTERS.items()})
    count = 0
    for page, source in sources.items():
        wanted = AUTHORED_REFERENCE.findall(source.read_text(encoding="utf-8"))
        if not wanted:
            fail(f"{page}: chapter or landing prose has no authored Blueprint reference")
        fragment = pages.get(page, "")
        actual = []
        for trigger in REFERENCE_TRIGGER.finditer(fragment):
            tag = trigger[0]
            label = html_attribute(tag, "data-bp-preview-header-label") or ""
            actual.append(label)
            key = f"{label}--statement"
            preview = previews.get(key, {})
            href = preview.get("href") or ""
            if (label not in NODES or html_attribute(tag, "data-bp-preview-key") != key
                    or not cache.get(key) or not resolves_to_page_anchor(href, pages)):
                fail(f"{page}: prose reference {label!r} has no usable statement and preview")
            if html_attribute(tag, "data-bp-preview-header-href") != href:
                fail(f"{page}: prose reference {label!r} has the wrong preview header link")
            link = REFERENCE_LINK.match(fragment, trigger.end())
            if (not link or html_attribute(link["attrs"], "href") != href or not html_text(link["body"])
                    or HIDDEN.search(tag) or HIDDEN.search(link["attrs"])):
                fail(f"{page}: prose reference {label!r} has no visible link to {href!r}")
        for position, (rendered, authored) in enumerate(zip_longest(actual, wanted), start=1):
            if rendered != authored:
                fail(f"{page}: rendered prose reference sequence differs at position {position}: "
                     f"found {rendered!r}, expected {authored!r}")
                break
        count += len(actual)
    return count


def span_shift(span):
    if span.tag != f"{SVG_NS}tspan":
        return ""
    shift = span.get("baseline-shift", "")
    if shift in {"sub", "super"}:
        return shift
    number = re.fullmatch(r"([+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+))(?:em|px|%)?", shift)
    if not number or float(number[1]) == 0:
        return ""
    return "sub" if float(number[1]) < 0 else "super"


def svg_label(element):
    """Read painted text with native SVG subscripts and exponents, or a stacked MathBox label."""
    if is_math(element):
        return math_label(element)
    parts = [element.text or ""]
    for span in element:
        value = "".join(span.itertext())
        shift = span_shift(span)
        if shift == "sub":
            value = "_" + value
        elif shift == "super":
            value = "^{" + value + "}"
        parts.extend((value, span.tail or ""))
    return " ".join("".join(parts).split())


def label_elements(element):
    """Painted labels in document order: SVG texts, with each stacked MathBox label as one."""
    for child in element:
        if child.tag == f"{SVG_NS}text" or is_math(child):
            yield child
        else:
            yield from label_elements(child)


def check_spine_links(svg, pages, document_base, context):
    links = svg.findall(f".//{SVG_NS}a")
    if len(links) != len(SPINE_BOXES):
        fail(f"{context}: found {len(links)} SVG links, expected {len(SPINE_BOXES)}")
        return
    for anchor, (expected_labels, chapter, fragment) in zip(links, SPINE_BOXES):
        heading = f"{context}: box {expected_labels[0]!r}"
        labels = tuple(svg_label(text) for text in anchor.iter(f"{SVG_NS}text"))
        if labels != expected_labels:
            fail(f"{heading}: link encloses labels {labels}, expected {expected_labels}")
        expected_name = SPINE_RANGE_LABELS.get(expected_labels[0])
        if expected_name and anchor.get("aria-label") != expected_name:
            fail(f"{heading}: expected accessible name {expected_name!r}")
        classes = (anchor.get("class") or "").split()
        if ("grh-spine-link" not in classes or not (anchor.get("aria-label") or "").strip()
                or "hidden" in anchor.attrib or anchor.get("aria-hidden") == "true"):
            fail(f"{heading}: expected a named, exposed SVG chapter link")
        if not any(shape.tag in {f"{SVG_NS}path", f"{SVG_NS}rect"}
                   and shape.get("fill") not in {None, "none", "transparent"} for shape in anchor.iter()):
            fail(f"{heading}: chapter link has no filled box")
        # The focus style thickens `a:focus-visible > g:first-child > path[stroke]`: the outline.
        first = next(iter(anchor), None)
        if first is None or first.tag != f"{SVG_NS}g" or not any(
                shape.tag == f"{SVG_NS}path" and shape.get("stroke") for shape in first):
            fail(f"{heading}: the box outline must be the link's first child, for the focus style")

        href = anchor.get("href") or ""
        expected_href = f"{CHAPTERS[chapter]}/" + (f"#{fragment}" if fragment else "")
        if href != expected_href:
            fail(f"{heading}: chapter href {href!r}, expected {expected_href!r}")
            continue
        if urljoin(document_base, href) != urljoin(FIGURE_SITE_ROOT, expected_href):
            fail(f"{heading}: chapter href {href!r} does not resolve under /rh-bp/")
        if chapter_page(href) not in pages or (fragment and not resolves_to_page_anchor(href, pages)):
            fail(f"{heading}: chapter href {href!r} has no built destination")


def spine_marks(element, matrix=IDENTITY, link=None):
    """Painted paths with their transforms, and the SVG link (if any) that encloses each."""
    matrix = compose(matrix, svg_matrix(element.get("transform", "")))
    if element.tag == f"{SVG_NS}a":
        link = element
    if element.tag == f"{SVG_NS}path":
        yield Mark(element, matrix, ""), link
    for child in element:
        yield from spine_marks(child, matrix, link)


def box_gap(point, box):
    """Distance from a point to a box (left, top, right, bottom); 0 inside it."""
    left, top, right, bottom = box
    return math.hypot(max(left - point[0], 0, point[0] - right), max(top - point[1], 0, point[1] - bottom))


def segment_gap(point, a, b):
    (px, py), (ax, ay), (bx, by) = point, a, b
    length = (bx - ax) ** 2 + (by - ay) ** 2
    t = 0 if length == 0 else max(0, min(1, ((px - ax) * (bx - ax) + (py - ay) * (by - ay)) / length))
    return math.hypot(px - ax - t * (bx - ax), py - ay - t * (by - ay))


def check_spine_connectors(svg, context):
    """Every arrow stops just short of the box it supports, and no wire ends loose."""
    boxes, wires, heads = {}, [], []
    for mark, link in spine_marks(svg):
        stroked = mark.element.get("stroke") not in (None, "none", "transparent")
        filled = mark.element.get("fill") not in (None, "none", "transparent")
        if link is not None:
            if stroked and " A" in mark.element.get("d", ""):
                first = next(link.iter(f"{SVG_NS}text"), None)
                boxes[svg_label(first) if first is not None else ""] = outline_box(mark)
            continue
        vertices = mark.vertices()
        if stroked and len(vertices) == 2:
            wires.append(vertices)
        elif filled and len(vertices) == 3:
            heads.append(vertices)
    if len(boxes) != len(SPINE_BOXES):
        fail(f"{context}: found {len(boxes)} outlined chapter boxes, expected {len(SPINE_BOXES)}")
        return
    low, high = SPINE_CLEARANCE
    targets = Counter()
    bases = []
    for tip, left, right in heads:
        base = ((left[0] + right[0]) / 2, (left[1] + right[1]) / 2)
        bases.append(base)
        label, box = min(boxes.items(), key=lambda item: box_gap(tip, item[1]))
        targets[label] += 1
        if not (low <= box_gap(tip, box) <= high and box_gap(base, box) > box_gap(tip, box)):
            fail(f"{context}: arrow into {label!r} must point at it and stop {low}–{high} units short")
    if targets != SPINE_ARROWS:
        fail(f"{context}: arrows lead into {dict(sorted(targets.items()))}, "
             f"expected {dict(sorted(SPINE_ARROWS.items()))}")
    # Checking only the surviving wire ends would miss a deleted shaft or a whole side route.
    for base in bases:
        if not any(math.dist(base, end) <= 0.5 for wire in wires for end in wire):
            fail(f"{context}: arrowhead at ({base[0]:.1f}, {base[1]:.1f}) has no shaft")
    sources = Counter()
    for i, wire in enumerate(wires):
        for end in wire:
            label, box = min(boxes.items(), key=lambda item: box_gap(end, item[1]))
            near_box = box_gap(end, box)
            if low <= near_box <= high:
                sources[label] += 1
            joined = (any(segment_gap(end, *other) <= 0.5 for j, other in enumerate(wires) if j != i)
                      or any(math.dist(end, b) <= 0.5 for b in bases))
            if near_box < low or not (joined or near_box <= high):
                fail(f"{context}: connector end at ({end[0]:.1f}, {end[1]:.1f}) is loose or inside a box")
    # Each input has one outgoing wire except the data, which also feed the right-hand route.
    expected = Counter(labels[0] for labels, _, _ in SPINE_BOXES if labels[0] != "5 public results")
    expected["Data, prime sums, remainders"] += 1
    if sources != expected:
        fail(f"{context}: outgoing wires missing {dict(expected - sources)}, extra {dict(sources - expected)}")


def run_box(mark):
    """Advance box (left, top, right, bottom) of a painted run, y down: its advance width, and half
    its rendered size above and below the central baseline it is set on."""
    label = "".join(mark.element.itertext())
    size, _ = run_size(mark)
    width = text_width(mark.element, label) * size / max(float(mark.element.get("font-size", "0")), 1e-9)
    x, y = mark.xy()
    left = {"middle": x - width / 2, "end": x - width}.get(mark.element.get("text-anchor"), x)
    return left, y - size / 2, left + width, y + size / 2


def label_box(mark):
    """Box of a text run, or the union of a MathBox label's runs and rules."""
    if not is_math(mark.element):
        return run_box(mark)
    boxes = [run_box(leaf) if leaf.element.tag == f"{SVG_NS}text" else vertex_box([leaf])
             for leaf, _ in math_leaves(mark)]
    boxes = [b for b in boxes if b]
    return (min(b[0] for b in boxes), min(b[1] for b in boxes),
            max(b[2] for b in boxes), max(b[3] for b in boxes))


def centre(box):
    return (box[0] + box[2]) / 2, (box[1] + box[3]) / 2


def inside(point, box, margin=0):
    return box[0] - margin <= point[0] <= box[2] + margin and box[1] - margin <= point[1] <= box[3] + margin


def painted(element):
    return element.get("fill") not in (None, "none", "transparent")


def stroked(element):
    return element.get("stroke") not in (None, "none", "transparent")


def arrows(paths, context):
    """(tip, base, tail, colour, shaft) for each filled arrowhead and the shaft that ends at its base."""
    shafts = [m for m in paths if stroked(m.element) and len(m.vertices()) == 2]
    found, used = [], set()
    for head in paths:
        vertices = head.vertices()
        if not painted(head.element) or stroked(head.element) or len(vertices) != 3:
            continue
        tip, left, right = vertices
        base = ((left[0] + right[0]) / 2, (left[1] + right[1]) / 2)
        ends = [(i, m) for i, m in enumerate(shafts) for end in m.vertices() if math.dist(end, base) <= 0.5]
        if len(ends) != 1:
            fail(f"{context}: arrowhead at ({tip[0]:.1f}, {tip[1]:.1f}) has no shaft")
            continue
        i, shaft = ends[0]
        used.add(i)
        a, b = shaft.vertices()
        tail = b if math.dist(a, base) <= 0.5 else a
        if shaft.element.get("stroke") != head.element.get("fill"):
            fail(f"{context}: arrow at ({tip[0]:.1f}, {tip[1]:.1f}) has a shaft of another colour")
        found.append((tip, base, tail, head.element.get("fill"), shaft))
    return found, [m for i, m in enumerate(shafts) if i not in used]


def check_seesaw(svg, context):
    """Every arrow joins the right pair of stops in its chain's colour, and each vertical map's name
    sits beside its own arrow."""
    marks = list(visible_marks(svg))
    paths = [m for m in marks if m.element.tag == f"{SVG_NS}path"]
    labels = [(m, svg_label(m.element)) for m in marks if m.element.tag == f"{SVG_NS}text" or is_math(m.element)]
    for mark, label in labels:
        if label in SEESAW_NODES and not (is_math(mark.element) and any(
                "grh-sub" in classes(group) for group in mark.element.iter(f"{SVG_NS}g"))):
            fail(f"{context}: node {label!r} needs a real SVG subscript")
    stops = {}
    outlines = [outline_box(m) for m in paths if stroked(m.element) and not painted(m.element)
                and " A" in m.element.get("d", "")]
    for outline in outlines:
        names = [label for mark, label in labels if label in SEESAW_NODES and inside(centre(label_box(mark)), outline)]
        if len(names) != 1:
            fail(f"{context}: node outline at ({outline[0]:.1f}, {outline[1]:.1f}) holds {names}, expected one node")
            return
        stops[names[0]] = outline
    if sorted(stops) != sorted(SEESAW_NODES):
        fail(f"{context}: outlined nodes {sorted(stops)}, expected {sorted(SEESAW_NODES)}")
        return
    for mark, label in labels:
        if label == "⋯":
            dots = label_box(mark)
            row = min(("X", "Y"), key=lambda r: abs(centre(stops[r + "_0"])[1] - centre(dots)[1]))
            stops[f"{row} ⋯"] = dots
    low, high = SEESAW_CLEARANCE
    edges, shafts = Counter(), {}
    found, loose = arrows(paths, context)
    for shaft in loose:
        a, b = shaft.vertices()
        fail(f"{context}: connector from ({a[0]:.1f}, {a[1]:.1f}) to ({b[0]:.1f}, {b[1]:.1f}) has no arrowhead")
    for tip, base, tail, color, shaft in found:
        target = min(stops, key=lambda name: box_gap(tip, stops[name]))
        source = min(stops, key=lambda name: box_gap(tail, stops[name]))
        if not (low <= box_gap(tip, stops[target]) <= high and box_gap(base, stops[target]) > box_gap(tip, stops[target])):
            fail(f"{context}: arrow into {target!r} must point at it and stop {low}–{high} units short")
        if not low <= box_gap(tail, stops[source]) <= high:
            fail(f"{context}: arrow from {source!r} must start {low}–{high} units clear of it")
        edges[(source, target, color)] += 1
        shafts[(source, target)] = shaft.vertices()
    if edges != SEESAW_EDGES:
        fail(f"{context}: arrows missing {sorted(SEESAW_EDGES - edges)}, extra {sorted(edges - SEESAW_EDGES)}")
    low, high = SEESAW_NAME_GAP
    for name, (source, target, side) in SEESAW_MAP_NAMES.items():
        marks_named = [label_box(mark) for mark, label in labels if label == name]
        shaft = shafts.get((source, target))
        if len(marks_named) != 1 or shaft is None:
            continue
        left, top, right, bottom = marks_named[0]
        x = (shaft[0][0] + shaft[1][0]) / 2
        gap = left - x if side > 0 else x - right
        ys = sorted(y for _, y in shaft)
        if not (low <= gap <= high and ys[0] <= (top + bottom) / 2 <= ys[1]):
            fail(f"{context}: {name!r} must sit {'right' if side > 0 else 'left'} of the arrow from "
                 f"{source} to {target}, {low}–{high} units from it")


def segments(paths, color, dashed=None):
    """Stroked two-point paths of a colour, optionally only dashed or only solid ones."""
    found = []
    for m in paths:
        dash = m.element.get("stroke-dasharray") not in (None, "none")
        if m.element.get("stroke") == color and len(m.vertices()) == 2 and dashed in (None, dash):
            found.append(m.vertices())
    return found


def check_critical_strip(svg, context):
    """The pair is a half-turn about 1/2 on the real axis, the pole sits at 1, the ticks label
    their lines, and the trivial zeros are evenly spaced up to the tick at 0."""
    marks = list(visible_marks(svg))
    paths = [m for m in marks if m.element.tag == f"{SVG_NS}path"]
    labels = [(m, svg_label(m.element)) for m in marks if m.element.tag == f"{SVG_NS}text" or is_math(m.element)]
    vertical = lambda v: abs(v[0][0] - v[1][0]) <= 0.01
    critical = [v for v in segments(paths, TEAL, dashed=True) if vertical(v)]
    bounds = [v for v in segments(paths, OUTLINE, dashed=True) if vertical(v)]
    axes = [v for v in segments(paths, MUTED, dashed=False) if abs(v[0][1] - v[1][1]) <= 0.01]
    if len(critical) != 1 or len(bounds) != 2 or len(axes) != 1:
        fail(f"{context}: expected a dashed critical line, two dashed strip boundaries and one real axis")
        return
    half = critical[0][0][0]
    zero, one = sorted(v[0][0] for v in bounds)
    axis = axes[0][0][1]
    if abs(half - (zero + one) / 2) > 0.5:
        fail(f"{context}: the critical line must lie halfway between the strip boundaries")
    points = {color: [m.point(0, 0) for m in paths if m.radius() == 8 and m.element.get("stroke") == color]
              for color in (TEAL, BLUE)}
    if len(points[TEAL]) != 1 or len(points[BLUE]) != 1:
        fail(f"{context}: expected one point s (teal) and one partner 1 − s (blue)")
        return
    (sx, sy), (px, py) = points[TEAL][0], points[BLUE][0]
    if not (zero < sx < half and sy < axis - 1 and half < px < one and py > axis + 1):
        fail(f"{context}: s must lie in the left half of the strip above the axis, and 1 − s in the right half below it")
    if abs(sx + px - 2 * half) > 0.5 or abs(sy + py - 2 * axis) > 0.5:
        fail(f"{context}: 1 − s at ({px:.1f}, {py:.1f}) is not the half-turn of s at ({sx:.1f}, {sy:.1f}) "
             f"about 1/2 at ({half:.1f}, {axis:.1f})")
    found, _ = arrows(paths, context)
    low, high = REFLECTION_CLEARANCE
    reflections = [(tail, tip) for tip, _, tail, color, _ in found if color == TEAL]
    if len(reflections) != 1 or not all(
            8 + low <= math.dist(end, point) <= 8 + high
            for end, point in zip(reflections[0], ((sx, sy), (px, py)))):
        fail(f"{context}: the reflection arrow must lead from s to 1 − s and clear both points")
    crossing = [v for v in segments(paths, AMBER)
                if math.dist(((v[0][0] + v[1][0]) / 2, (v[0][1] + v[1][1]) / 2), (one, axis)) <= 0.5]
    if len(crossing) != 2:
        fail(f"{context}: the pole must be a cross at 1 on the real axis")
    for label, x in zip(STRIP_TICKS, (zero, half, one)):
        ticks = [label_box(m) for m, l in labels if l == label and axis < label_box(m)[1] < axis + 40]
        if len(ticks) != 1 or abs(centre(ticks[0])[0] - x) > 1:
            fail(f"{context}: tick label {label!r} must sit just below the axis, centred on its line")
    for label, (x, y), below in (("s for χ", (sx, sy), False), ("1 − s for χ^{−1}", (px, py), True)):
        named = [label_box(m) for m, l in labels if l == label]
        if len(named) != 1 or abs(centre(named[0])[0] - x) > 1 or not (
                named[0][1] > y if below else named[0][3] < y):
            fail(f"{context}: {label!r} must be centred {'below' if below else 'above'} its point")
    zeros = sorted(m.point(0, 0) for m in paths
                   if m.radius() == 7 and m.element.get("fill") == BLUE and not stroked(m.element))
    ticks = [v for v in segments(paths, OUTLINE, dashed=False) if vertical(v) and abs(v[0][1] - v[1][1]) <= 30]
    if len(zeros) != 3 or len(ticks) != 1:
        fail(f"{context}: expected three trivial zeros and a tick at 0")
        return
    level = zeros[0][1]
    xs = [x for x, _ in zeros] + [ticks[0][0][0]]
    steps = [b - a for a, b in zip(xs, xs[1:])]
    if any(abs(y - level) > 0.5 for _, y in zeros) or abs((ticks[0][0][1] + ticks[0][1][1]) / 2 - level) > 0.5 \
            or max(steps) - min(steps) > 0.5 or min(steps) <= 0:
        fail(f"{context}: trivial zeros and the tick at 0 must be evenly spaced on one line")
    for label, x in zip(TRIVIAL_ZEROS, xs):
        named = [label_box(m) for m, l in labels if l == label and label_box(m)[1] > level]
        if len(named) != 1 or abs(centre(named[0])[0] - x) > 1:
            fail(f"{context}: trivial-zero label {label!r} must be centred below its mark")


def check_places(svg, context):
    """The place boxes nest as the classes do, without overlapping, and each holds its weight."""
    marks = list(visible_marks(svg))
    labels = [(m, svg_label(m.element)) for m in marks if m.element.tag == f"{SVG_NS}text" or is_math(m.element)]
    outlines = [outline_box(m) for m in marks if m.element.tag == f"{SVG_NS}path" and stroked(m.element)
                and not painted(m.element) and " A" in m.element.get("d", "")]
    area = lambda b: (b[2] - b[0]) * (b[3] - b[1])

    def innermost(mark):
        point = centre(label_box(mark))
        holding = [b for b in outlines if inside(point, b)]
        return min(holding, key=area) if holding else None

    boxes = {}
    for mark, label in labels:
        if label in PLACE_BOXES:
            boxes[label] = innermost(mark)
    if any(boxes.get(name) is None for name in PLACE_BOXES) or len(set(boxes.values())) != len(PLACE_BOXES):
        fail(f"{context}: each of {', '.join(PLACE_BOXES)} needs its own outlined box")
        return
    contains = lambda outer, inner: (outer[0] <= inner[0] and outer[1] <= inner[1]
                                     and inner[2] <= outer[2] and inner[3] <= outer[3])
    apart = lambda a, b: a[2] <= b[0] or b[2] <= a[0] or a[3] <= b[1] or b[3] <= a[1]
    for inner, outer in PLACE_NESTING.items():
        if not contains(boxes[outer], boxes[inner]):
            fail(f"{context}: {inner!r} box must lie inside {outer!r}")
    siblings = [("a-places", "Class −1"), ("Class −1", "Other residue classes"),
                ("a-places", "Other residue classes"), ("b-places (sparse)", "Remaining in class −1")]
    for a, b in siblings:
        if not apart(boxes[a], boxes[b]):
            fail(f"{context}: {a!r} and {b!r} boxes must not overlap")
    held = {name: [] for name in PLACE_BOXES}
    for mark, label in labels:
        if label in PLACE_WEIGHT_COLORS:
            box = innermost(mark)
            for name, outline in boxes.items():
                if box == outline:
                    held[name].append(label)
                    if not contains(outline, label_box(mark)):
                        fail(f"{context}: weight {label!r} extends outside the {name!r} box")
    for name in PLACE_BOXES:
        expected = [PLACE_WEIGHTS[name]] if name in PLACE_WEIGHTS else []
        if held[name] != expected:
            fail(f"{context}: {name!r} box holds weights {held[name]}, expected {expected}")


def painted_runs(element):
    """Consecutive runs of a MathBox label grouped by fill: ((fill, text without spaces), …)."""
    runs = []
    for text in element.iter(f"{SVG_NS}text"):
        fill, value = text.get("fill"), "".join("".join(text.itertext()).split())
        if runs and runs[-1][0] == fill:
            runs[-1] = (fill, runs[-1][1] + value)
        else:
            runs.append((fill, value))
    return tuple(runs)


def check_figure_label_style(key, texts, context):
    if key == "cancellation":
        for element, label in texts:
            wanted = CANCELLATION_ACCENTS.get(label)
            if wanted and (not is_math(element) or painted_runs(element) != wanted):
                fail(f"{context}: SVG label {label!r} must paint M teal and the surviving term amber")
    elif key == "places":
        for element, label in texts:
            wanted = PLACE_WEIGHT_COLORS.get(label)
            # A MathBox weight paints every run and rule; a plain one is a single run.
            fills = ({e.get("fill") for e in element.iter() if e.tag in (f"{SVG_NS}text", f"{SVG_NS}path")}
                     if is_math(element) else {element.get("fill")})
            if wanted and fills != {wanted}:
                fail(f"{context}: SVG weight label {label!r} has fill {', '.join(sorted(map(str, fills)))}, "
                     f"expected {wanted}")
    elif key == "twists":
        for element, label in texts:
            if label == TWIST_DETERMINANT_NORM:
                # A MathBox: check_math has verified that its scripts are smaller and lowered or raised.
                scripts = {"grh-sub": "sub", "grh-sup": "super"}
                spans = [(scripts[kind], math_reading(group)) for group in element.iter(f"{SVG_NS}g")
                         for kind in classes(group) if kind in scripts] if is_math(element) else []
                if spans != [("sub", "ℓ"), ("super", "−e(ℓ)")]:
                    fail(f"{context}: determinant norm needs a real SVG subscript and exponent")

def figure_component(parent, tag, display, context):
    elements = parent.findall(tag)
    if len(elements) != 1 or not "".join(elements[0].itertext()).strip():
        fail(f"{context}: expected one nonempty {display}")
        return None
    element = elements[0]
    if "hidden" in element.attrib or element.get("aria-hidden") == "true":
        fail(f"{context}: hidden {display}")
    return element


def check_figure(fragment, page_ids, figure_id, key, context, pages, document_base):
    try:
        figure = ElementTree.fromstring(fragment)
    except ElementTree.ParseError as exc:
        fail(f"{context}: malformed figure markup: {exc}")
        return
    if "hidden" in figure.attrib or figure.get("aria-hidden") == "true":
        fail(f"{context}: hidden figure")
    caption = figure_component(figure, "figcaption", "<figcaption>", context)
    svgs = figure.findall(f"{SVG_NS}svg")
    if len(svgs) != 1:
        fail(f"{context}: expected one inline <svg>")
        return
    svg = svgs[0]
    role = "group" if key == "spine" else "img"
    if (svg.get("role") != role or "hidden" in svg.attrib
            or svg.get("aria-hidden") == "true"):
        fail(f"{context}: expected exposed SVG role {role!r}")
    for tag, aria in (("title", "aria-labelledby"), ("desc", "aria-describedby")):
        element = figure_component(svg, f"{SVG_NS}{tag}", f"SVG <{tag}>", context)
        if element is not None:
            name_id = f"{figure_id}-{tag}"
            if element.get("id") != name_id or svg.get(aria) != name_id:
                fail(f"{context}: {aria} does not name its own <{tag}>")
            if page_ids[name_id] != 1:
                fail(f"{context}: expected unique ID {name_id!r}")
    if key in WAVE3_LABELS:
        check_wave3(key, svg, caption, svg.find(f"{SVG_NS}desc"), svg_label, span_shift,
                    lambda message: fail(f"{context}: {message}"))
        return
    if key in WAVE4_PAGES:
        try:
            check_wave4(key, svg, caption, svg_label)
        except ValueError as exc:
            fail(f"{context}: {exc}")
    if key in WAVE5_PAGES:
        try:
            check_wave5(key, svg, caption, svg_label)
        except (OSError, ValueError) as exc:
            fail(f"{context}: {exc}")
    expected = FIGURE_LABELS[key]
    expected_counts = Counter(expected)
    for mark in visible_marks(svg):
        if is_math(mark.element) and key not in WAVE4_PAGES and key not in WAVE5_PAGES:
            for problem in check_math(mark):
                fail(f"{context}: {problem}")
    texts = [(text, svg_label(text)) for text in label_elements(svg)
             if "hidden" not in text.attrib and text.get("aria-hidden") != "true"]
    tracked = tuple(label for _, label in texts if label in expected_counts)
    counts = Counter(tracked)
    for label, count in expected_counts.items():
        if counts[label] != count:
            fail(f"{context}: SVG label {label!r} occurs {counts[label]} times, expected {count}")
    if counts == expected_counts and tracked != expected:
        first = next(i for i, (actual, wanted) in enumerate(zip(tracked, expected), start=1)
                     if actual != wanted)
        fail(f"{context}: SVG label order differs at position {first}: "
             f"found {tracked[first - 1]!r}, expected {expected[first - 1]!r}")
    check_figure_label_style(key, texts, context)
    if key == "spine":
        if caption is not None and not "".join(caption.itertext()).strip().endswith(
                "In the web edition, select a box to open its chapter."):
            fail(f"{context}: qualify chapter selection as a web-edition instruction")
        check_spine_links(svg, pages, document_base, context)
        check_spine_connectors(svg, context)
    elif key == "seesaw":
        check_seesaw(svg, context)
    elif key == "critical-strip":
        check_critical_strip(svg, context)
    elif key == "places":
        check_places(svg, context)


def check_figures(pages):
    """Compare authored figure placements, SVG accessibility, and math-bearing labels."""
    try:
        check_lean_sources()
    except (OSError, ValueError) as exc:
        fail(f"Wave 4 Lean sources: {exc}")
    src_root = Path(PROJECT)
    sources = {"Blueprint": ("index.html", src_root / "Blueprint.lean")}
    sources.update({chapter: (f"{slug}/index.html", src_root / "Chapters" / f"{chapter}.lean")
                    for chapter, slug in CHAPTERS.items()})
    definitions = Counter(
        key for path in (src_root / "Diagrams").glob("*.lean")
        for key in SCENE_DEFINITION.findall(path.read_text(encoding="utf-8")))
    authored = {}
    for module, (page, source) in sources.items():
        keys = AUTHOR_FIGURE.findall(source.read_text(encoding="utf-8"))
        expected = list(FIGURE_PLACEMENTS.get(module, ()))
        if keys != expected:
            fail(f"{source}: figure placement {keys}, expected {expected}")
        authored[page] = keys
        for key in keys:
            if definitions[key] != 1:
                fail(f"{source}: figure {key!r} has {definitions[key]} scene definitions")

    figure_count = 0
    for page, fragment in pages.items():
        rendered = []
        ids = page_ids(fragment)
        base_element = re.search(r"<base\b[^>]*>", fragment)
        base_href = html_attribute(base_element[0], "href") if base_element else None
        document_base = urljoin(FIGURE_SITE_ROOT + page, base_href or "")
        for match in FIGURE_MARKUP.finditer(fragment):
            attrs = match["attrs"]
            figure_id = html_attribute(attrs, "id") or ""
            classes = (html_attribute(attrs, "class") or "").split()
            if "grh-figure" not in classes and not figure_id.startswith(FIGURE_PREFIX):
                continue
            key = figure_id.removeprefix(FIGURE_PREFIX)
            rendered.append(key)
            context = f"{page}: figure {key or '(no ID)'}"
            if (not figure_id.startswith(FIGURE_PREFIX) or "grh-figure" not in classes
                    or key not in FIGURE_LABELS):
                fail(f"{context}: unrecognized rendered figure")
                continue
            if ids[figure_id] != 1:
                fail(f"{context}: expected unique ID {figure_id!r}")
            check_figure(match[0], ids, figure_id, key, context, pages, document_base)
        expected = authored.get(page, [])
        if rendered != expected:
            fail(f"{page}: rendered figures {rendered}, expected authored figures {expected}")
        figure_count += len(rendered)
    return figure_count


def check_groups(manifest, previews):
    expected = {group: set() for group in CHAPTER_GROUPS.values()}
    for label, row in NODES.items():
        parent = GROUP_EXCEPTIONS.get(label, CHAPTER_GROUPS[row["chapter"]])
        expected[parent].add(label)
        preview = previews.get(f"{label}--statement", {})
        if preview.get("parent") != parent:
            fail(f"{label}: statement group {preview.get('parent')!r}, expected {parent}")
    groups = manifest.get("groups") or []
    check_keys("manifest group labels", [group["label"] for group in groups], expected)
    for group in groups:
        label = group["label"]
        if group.get("declared") is not True or not group.get("title", "").strip():
            fail(f"manifest group {label}: no declared title")
        entries = group["entries"]
        check_keys(f"manifest group {label} members", [entry["label"] for entry in entries], expected.get(label, ()))
        for entry in entries:
            key = f"{entry['label']}--statement"
            if entry.get("previewKey") != key or entry.get("href") != previews.get(key, {}).get("href"):
                fail(f"manifest group {label}: bad statement link for {entry['label']}")
    return expected


def check_graph(manifest, groups, pages):
    """The graph record is the full DAG. Its variants are derived render views."""
    graphs = manifest.get("graphs") or []
    if len(graphs) != 1:
        fail(f"manifest: expected one dependency graph record, found {len(graphs)}")
        return
    graph = graphs[0]
    check_keys("dependency graph labels", [n["label"] for n in graph["nodes"]], NODES)
    actual = [(edge["source"], edge["target"], axis) for edge in graph["edges"] for axis in edge["axes"]]
    expected = [(dependency, consumer, axis)
                for consumer, row in NODES.items()
                for axis in ("statement", "proof") for dependency in row[f"{axis}Uses"]]
    check_keys("dependency graph edges", actual, expected)
    parents = {label: group for group, members in groups.items() for label in members}
    for node in graph["nodes"]:
        if node.get("parent") != parents.get(node["label"]):
            fail(f"dependency graph node {node['label']}: wrong group")
    graph_groups = graph.get("groups") or []
    check_keys("dependency graph group labels", [g["label"] for g in graph_groups], groups)
    titles = {group["label"]: group.get("title") for group in manifest["groups"]}
    for group in graph_groups:
        label = group["label"]
        check_keys(f"dependency graph group {label} members", group["children"], groups.get(label, ()))
        if group.get("declared") is not True or group.get("title") != titles.get(label):
            fail(f"dependency graph group {label}: declaration or title mismatch")

    # The pinned renderer offers focused views only for parents with multiple children.
    focus_groups = {group for group, members in groups.items() if len(members) > 1}
    focused = {f"parent:{group}": groups[group] for group in focus_groups}
    variants = {"full": set(NODES), "group": set(), **focused}
    check_keys("dependency graph view keys", [v["key"] for v in graph["variants"]], variants)
    pairs = {(source, target) for source, target, _ in expected}
    overview_pairs = {(parents[a], parents[b]) for a, b in pairs
                      if parents[a] != parents[b] and parents[a] in focus_groups and parents[b] in focus_groups}
    for view in graph["variants"]:
        key = view["key"]
        labels = variants.get(key, set())
        check_keys(f"dependency graph view {key} previews", [p[1] for p in view["previewKeyByNodeId"]],
                   [f"{label}--statement" for label in labels])
        if key != "group":
            check_keys(f"dependency graph view {key} edges", DOT_EDGE.findall(view["dot"]),
                       {(a, b) for a, b in pairs if a in labels and b in labels})
        else:
            check_keys("dependency graph group overview edges", DOT_EDGE.findall(view["dot"]), overview_pairs)
            check_keys("dependency graph group view targets", [p[1] for p in view["selectOnNodeId"]], focused)
            if view["hoverOnNodeId"] != view["selectOnNodeId"]:
                fail("dependency graph group view: hover and selection targets differ")

    fragment = pages.get("Dependency-Graph/index.html", "")
    payload = re.search(r'<script type="application/json" class="bp-graph-data">(.*?)</script>', fragment, re.S)
    try:
        embedded = json.loads(payload[1]) if payload else None
    except json.JSONDecodeError:
        embedded = None
    if embedded != graph:
        fail("dependency graph page data does not match the manifest graph")
    selector = re.search(r'<select[^>]*\bbp_graph_view_select\b[^>]*>(.*?)</select>', fragment, re.S)
    options = re.findall(r'<option value="([^"]+)"', selector[1]) if selector else []
    check_keys("dependency graph page view options", options, variants)
    if options and options[0] != "full":
        fail("dependency graph page does not lead with the full graph")


def check_previews(label, row, previews, pages):
    chapter = CHAPTERS[row["chapter"]]
    page = pages.get(f"{chapter}/index.html", "")
    code_key = f"Informal.LeanCodePreview.{row['decl']}"
    for facet in ("statement", "proof"):
        if facet == "proof" and "proof" not in row["nativeRoles"]:
            continue
        key = f"{label}--{facet}"
        anchor = f"--informal-preview-{key}"
        preview = previews.get(key, {})
        href = preview.get("href") or ""
        href_path, _, href_anchor = href.partition("#")
        if unquote(href_path) != f"{chapter}/" or href_anchor != anchor or anchor not in page_ids(page):
            fail(f"{label}: {facet} preview is missing the expected anchor in {chapter}")
        if preview.get("facet") != facet or preview.get("label") != label:
            fail(f"{label}: {facet} preview has the wrong label or facet")
        want_keys = [code_key] if facet == "statement" else []
        if preview.get("leanCodePreviewKeys") != want_keys:
            fail(f"{label}: {facet} preview references {preview.get('leanCodePreviewKeys')}, expected {want_keys}")
        if facet == "statement" and previews.get(code_key, {}).get("href") != href:
            fail(f"{label}: native code preview does not link to the chapter statement")


def fetch_node(label):
    uses, status = query("uses", label), query("status", label)
    display_queries = (query("realizations", label), query("why-not-complete", label)) if label in READER_STATEMENTS else ()
    return uses, status, display_queries


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def main(argv=None, *, read_text=Path.read_text, read_json=load_json, skip_figures=False):
    global SITE_ROOT, SITE, CHAPTERS, NODES
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, default=Path("_out/site"))
    parser.add_argument("--catalog", type=Path, default=CATALOG)
    args = parser.parse_args(argv)
    SITE_ROOT, SITE = args.site, args.site / "html-multi"
    failures.clear()
    link_revs.clear()
    source_docstring.cache_clear()
    CHAPTERS, NODES = load_catalog(args.catalog)
    check_revision()

    try:
        data_dir = SITE / "-verso-data"
        manifest = read_json(data_dir / "blueprint-manifest.json")
        cached = read_json(data_dir / "blueprint-html-cache.json")
    except (OSError, ValueError) as exc:
        sys.exit(f"FAIL cannot read site {SITE}: {exc}")
    expected_previews = {key for label, row in NODES.items()
                         for key in (f"{label}--statement", f"Informal.LeanCodePreview.{row['decl']}")}
    expected_previews.update(f"{label}--proof" for label, row in NODES.items() if "proof" in row["nativeRoles"])
    check_keys("manifest preview keys", [p["key"] for p in manifest["previews"]], expected_previews)
    check_keys("cache entry keys", [e["key"] for e in cached["entries"]], expected_previews)
    previews = {p["key"]: p for p in manifest["previews"]}
    cache = {e["key"]: e["html"] for e in cached["entries"]}
    expected_pages = FIXED_PAGES | {f"{slug}/index.html" for slug in CHAPTERS.values()}
    pages = {p: read_text(SITE / p, encoding="utf-8") for p in expected_pages if (SITE / p).is_file()}
    check_pages(expected_pages)
    check_chapter_order(pages)
    prose_refs = check_prose_references(pages, previews, cache)
    figures = "skipped" if skip_figures else check_figures(pages)
    reader_statements, reader_chapters = check_reader_manifest(manifest)
    check_reader_views(pages)
    comparisons = check_comparison_routes(pages)
    check_proof_comparison(comparisons.get("public_half_plane/halfPlaneProof", ""), NODES["public_half_plane"])
    displays = {node["label"]: node.get("realizations") or {} for node in manifest["nodes"]}
    groups = check_groups(manifest, previews)
    check_graph(manifest, groups, pages)
    print(f"groups={len(manifest['groups'])} prose references={prose_refs} figure instances={figures} "
          f"Reader statements={reader_statements} across {reader_chapters} chapters "
          f"comparison routes={len(comparisons)}")

    labels = [entry.get("label") for entry in query("labels").get("labels") or []]
    check_keys("label set mismatch", labels, NODES)
    totals = {"S": 0, "P": 0, "native": 0, "links": 0}
    realizations = []
    # Limit simultaneous queries to reduce elapsed time without unbounded
    # subprocesses or manifest copies.
    with ThreadPoolExecutor(max_workers=4) as executor:
        for (label, row), (uses, status, display_queries) in zip(NODES.items(), executor.map(fetch_node, NODES)):
            check_previews(label, row, previews, pages)
            s, p = check_uses(label, row["statementUses"], row["proofUses"], previews, pages, uses)
            n, real, rationale = check_status(label, row, previews, status)
            if rationale is not None:
                check_reader_projection(label, row, displays.get(label, {}), rationale, *display_queries)
                address = f"{label}/{label}.readerCorrespondence"
                check_reader_comparison(label, row, comparisons.get(address, ""), rationale, pages, cache)
            links = check_source_links(label, row, pages, cache)
            if row["adopted"]:
                check_bodies(label, row, pages, cache)
            else:
                check_explicit_statement(label, row, pages, cache)
            totals["S"] += s
            totals["P"] += p
            totals["native"] += n
            totals["links"] += links
            realizations += real
            print(f"{label:24} {row['decl']:44} native={sorted(row['nativeRoles'])} S={s} P={p} links={links}")

    keys = [("markdown", "statement"), ("verso", "statement"), ("verso", "proof"), ("reader", "statement")]
    prose = {key: realizations.count(key) for key in keys}
    print(f"labels={len(labels)} S={totals['S']} P={totals['P']} native={totals['native']} "
          f"markdown statements={prose[('markdown', 'statement')]} "
          f"verso statements={prose[('verso', 'statement')]} verso proofs={prose[('verso', 'proof')]} "
          f"reader statements={prose[('reader', 'statement')]} "
          f"source links={totals['links']} link revisions={sorted(link_revs)}")
    expected_totals = {
        "S": sum(len(r["statementUses"]) for r in NODES.values()),
        "P": sum(len(r["proofUses"]) for r in NODES.values()),
        "native": sum(len(r["nativeRoles"]) for r in NODES.values()),
        "links": 2 * len(NODES),
    }
    for key, value in expected_totals.items():
        if totals[key] != value:
            fail(f"total {key} = {totals[key]}, expected {value}")
    wanted_prose = dict(zip(keys, [sum(r["adopted"] for r in NODES.values()),
                                  sum(not r["adopted"] for r in NODES.values()),
                                  sum("proof" in r["nativeRoles"] for r in NODES.values()),
                                  len(READER_STATEMENTS)]))
    if prose != wanted_prose:
        fail(f"prose realizations {prose}, expected {wanted_prose}")
    if failures:
        print(f"{len(failures)} failure(s)")
        sys.exit(1)
    print("all checks passed")


if __name__ == "__main__":
    main()
