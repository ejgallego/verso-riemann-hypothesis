#!/usr/bin/env python3
"""Audit the generated site against the 29-node GRH spine.

The spine is specified in `.coord/inbox/coordinator/astra-001-plan-and-spine.md` (20 nodes)
and `astra-006-twisted-lattice-dag.md` (9 twisted-lattice nodes and their edges).
Run from `grh-blueprint/` after a clean `scripts/ro.sh lake exe vbp build`.
Exits nonzero on any failure. Checks, per node:

- query identity: every `vbp query` succeeds and answers for the label asked;
  `uses` returns all three arrays; S and P edges match the spine exactly; the
  combined `uses` list is the union of both axes with the right facets, and
  each target's preview key and href equal the manifest's;
- source snapshot: exactly one, of the expected declaration (its verdict may be
  "awaiting-capture": completion is read from capture);
- capture: `captured` and `requiredComplete`, no source diagnostics, and
  exactly the expected realizations (native Lean roles, one adopted Markdown
  statement for documented nodes or a Verso statement for `half_plane_statement`,
  a Verso proof for every theorem), each without diagnostics; the adopted
  Markdown document is the expected `grh/src` file;
- native evidence: one observation per native role, bound to its requirement
  (role, node, declaration object `(lean, GRHBlueprint, decl)`), with the role's
  validator, outcome `passed`, coverage `dependencyClosure`, and assumptions
  exactly `[propext, Classical.choice, Quot.sound]`;
- dependency selections: one per edge, from this node, selecting the target's
  expected native role and declaration;
- keys: every realization key, the adopted Markdown document key (consumer
  module, label, package, owner module, canonical declaration, owner path) and
  every native requirement key equal the values reconstructed from the spine;
- bodies: for adopted statements, the rendered chapter body and the cached
  statement body equal the declaration's `/-- … -/` comment in `grh/src`, and
  the raw docstring in each declaration panel equals it byte for byte;
- source links: exactly one link in the chapter panel and one in the cached
  panel, to `lsernau/grh-lean` at the published GRH revision, the expected
  `grh/src` file, and a line range containing the declaration.

Site-wide: the recursive set of published HTML pages equals the expected set.

Usage: audit_spine.py [--site DIR]   (default _out/site; queries use the same site)
"""

import html
import json
import re
import subprocess
import sys
from pathlib import Path

SITE_ROOT = Path("_out/site")
SITE = SITE_ROOT / "html-multi"
GRH_SRC = Path("../riemann-hypothesis/src")
PROJECT = "GRHBlueprint"
PACKAGE = "GRH"
CONSUMER = Path("GRHBlueprint/Chapters")
# Published revision of GRH sources linked from the site (lakefile.lean sourceLinkTemplate).
PUBLISHED_REV = "cebbd89278ddbc159aa0b878fbd4061705b62c22"
REPO = "leanprover-community/riemann-hypothesis"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
THEOREM = ("statement", "proof")
VALIDATORS = {
    "statement": "lean.declarationStatement",
    "proof": "lean.declarationCompleteness",
    "implementation": "lean.declarationCompleteness",
}

# label: (declaration, statement uses, proof uses, native roles, source file:line)
SPINE = {
    # Twisted lattices (astra-006); the five definitions are implementation-only natively.
    "twisted_lattice": ("New.TwistedLattice", [], [], ("implementation",), "New/Reduction/Lattices/TwistedLattice.lean:123"),
    "integral_vectors": ("New.TwistedLattice.integralVectors", ["twisted_lattice"], [], ("implementation",),
                         "New/Reduction/Lattices/TwistedLattice.lean:163"),
    "index_le": ("New.TwistedLattice.IndexLe", ["twisted_lattice", "integral_vectors"], [], ("implementation",),
                 "New/Reduction/Lattices/TwistedLattice.lean:176"),
    "norm_sq_at": ("New.TwistedLattice.normSqAt", ["twisted_lattice"], [], ("implementation",), "New/Reduction/Lattices/TwistedLattice.lean:272"),
    "covolume_le": ("New.TwistedLattice.CovolumeLe", ["twisted_lattice"], [], ("implementation",), "New/Reduction/Lattices/TwistedLattice.lean:278"),
    "index_le_sum_elim": ("New.TwistedLattice.IndexLe.sumElim", ["twisted_lattice", "index_le"],
                          ["integral_vectors"], THEOREM, "New/Reduction/Lattices/TwistedLattice.lean:224"),
    "index_le_card_mul": ("New.TwistedLattice.indexLe_card_mul", ["twisted_lattice", "index_le"],
                          ["integral_vectors", "index_le_sum_elim"], THEOREM, "New/Reduction/Lattices/TwistedLattice.lean:237"),
    "covolume_le_of_norm_sq_at_le": ("New.TwistedLattice.covolumeLe_of_normSqAt_le",
                                     ["twisted_lattice", "norm_sq_at", "covolume_le"], [], THEOREM,
                                     "New/Reduction/Lattices/TwistedLattice.lean:320"),
    "covolume_add_index_nonneg": ("New.TwistedLattice.covolume_add_index_nonneg",
                                  ["twisted_lattice", "index_le", "norm_sq_at", "covolume_le"], [],
                                  THEOREM, "New/Reduction/Lattices/TwistedLattice.lean:500"),
    # The original 20-node spine (astra-001), with the twisted-lattice edges of astra-006.
    "admissible_data": ("New.Data", [], [], ("implementation",),
                        "New/Reduction/Data/AdmissibleData.lean:88"),
    "target_lattice": ("New.Data.targetLattice", ["admissible_data", "twisted_lattice"], [],
                       ("implementation",),
                       "New/Reduction/IntegralTargetForms.lean:70"),
    "short_span": ("New.Data.span_short_integralRamified_eq_top", ["admissible_data"], [], THEOREM,
                   "New/Reduction/ShortAndEnough.lean:209"),
    "short_index": ("New.Data.indexLe_normalizedPoincare", ["admissible_data", "target_lattice", "index_le"],
                    ["index_le_card_mul"], THEOREM, "New/Reduction/ShortAndEnough.lean:331"),
    "enough_forms": ("New.Data.enough_forms", ["admissible_data"], [], THEOREM,
                     "New/Reduction/ShortAndEnough.lean:405"),
    "long_forms": ("New.Data.integral_forms_long", ["admissible_data", "target_lattice", "index_le", "covolume_le"],
                   ["norm_sq_at", "covolume_add_index_nonneg"], THEOREM,
                   "New/Determinant/Twist/LongForms.lean:277"),
    "main_inequality": ("New.star_inequality", ["admissible_data"],
                        ["target_lattice", "short_span", "short_index", "enough_forms", "long_forms",
                         "index_le", "norm_sq_at", "covolume_le", "covolume_le_of_norm_sq_at_le"],
                        THEOREM, "New/Reduction/MainInequality.lean:93"),
    "remainder_at_data": ("New.Data.primeRemainder_le", ["admissible_data"], ["main_inequality"],
                          THEOREM, "New/Reduction/OneSidedBound.lean:50"),
    "integer_bound": ("New.eventually_primeRemainder_natCast_le", [],
                      ["admissible_data", "remainder_at_data"], THEOREM,
                      "New/Reduction/OneSidedBound.lean:141"),
    "one_sided_bound": ("New.eventually_primeRemainder_le_mul_rpow", [], ["integer_bound"], THEOREM,
                        "New/Reduction/OneSidedBound.lean:209"),
    "one_sided_criterion": ("New.LFunction_ne_zero_of_primeRemainder_le", [], [], THEOREM,
                            "New/Reduction/Zeros/Criterion.lean:88"),
    "half_plane_statement": ("DirichletLNonvanishingRightOfHalf", [], [], ("statement",),
                             "Statements.lean:10"),
    "grh_half_plane": ("New.grh", ["half_plane_statement"], ["one_sided_bound", "one_sided_criterion"],
                       THEOREM, "New/Reduction/OneSidedBound.lean:245"),
    "dirichlet_reflection": ("New.zeros_on_line", ["half_plane_statement"], [], THEOREM,
                             "New/Main.lean:35"),
    "zeta_reflection": ("New.zeta_zeros_on_line", ["half_plane_statement"], [], THEOREM,
                        "New/Main.lean:44"),
    "public_half_plane": ("LFunction_ne_zero_of_half_lt_re", ["half_plane_statement"],
                          ["grh_half_plane"], THEOREM, "Main.lean:17"),
    "public_dirichlet_zeros": ("LFunction_eq_zero_re", [], ["grh_half_plane", "dirichlet_reflection"],
                               THEOREM, "Main.lean:21"),
    "public_primitive_zeros": ("LFunction_eq_zero_re_of_isPrimitive", [], ["public_dirichlet_zeros"],
                               THEOREM, "Main.lean:25"),
    "public_rh": ("riemannHypothesis", [], ["grh_half_plane", "zeta_reflection"], THEOREM,
                  "Main.lean:9"),
    "public_zeta_zeros": ("riemannZeta_eq_zero_re", [], ["public_rh"], THEOREM, "Main.lean:12"),
}
SPINE_PAGE = {
    "TwistedLattice": "Twisted-lattices",
    "AdmissibleData": "Admissible-data-and-the-target-lattice",
    "ShortAndEnough": "Short-forms-and-enough-forms",
    "LongForms": "Integral-forms-are-long",
    "MainInequality": "The-main-inequality",
    "OneSidedBound": "The-one-sided-bound-and-nonvanishing",
    "CriticalLine": "Zeros-on-the-critical-line",
}
CHAPTER = {label: chapter for chapter, labels in {
    "TwistedLattice": ["twisted_lattice", "integral_vectors", "index_le", "norm_sq_at", "covolume_le",
                       "index_le_sum_elim", "index_le_card_mul", "covolume_le_of_norm_sq_at_le",
                       "covolume_add_index_nonneg"],
    "AdmissibleData": ["admissible_data", "target_lattice"],
    "ShortAndEnough": ["short_span", "short_index", "enough_forms"],
    "LongForms": ["long_forms"],
    "MainInequality": ["main_inequality"],
    "OneSidedBound": ["remainder_at_data", "integer_bound", "one_sided_bound", "one_sided_criterion",
                      "half_plane_statement", "grh_half_plane"],
    "CriticalLine": ["dirichlet_reflection", "zeta_reflection", "public_half_plane",
                     "public_dirichlet_zeros", "public_primitive_zeros", "public_rh",
                     "public_zeta_zeros"],
}.items() for label in labels}
# Nodes whose statement is consumer Verso prose rather than an adopted docstring.
VERSO_STATEMENT = {"half_plane_statement"}
PAGES = {
    "index.html",
    "Twisted-lattices/index.html",
    "Admissible-data-and-the-target-lattice/index.html",
    "Short-forms-and-enough-forms/index.html",
    "Integral-forms-are-long/index.html",
    "The-main-inequality/index.html",
    "The-one-sided-bound-and-nonvanishing/index.html",
    "Zeros-on-the-critical-line/index.html",
    "Dependency-Graph/index.html",
    "Blueprint-Summary/index.html",
    "find/index.html",
    "search/index.html",
}
SOURCE_LINK = re.compile(
    r'class="bp_external_decl_source_path" href="https://github\.com/(?P<repo>[^/"]+/[^/"]+)/blob/'
    r'(?P<rev>[0-9a-f]{40})/src/(?P<file>[^"#]+)#L(?P<start>\d+)-L(?P<end>\d+)"')
ANY_SOURCE_LINK = re.compile(r'class="bp_external_decl_source_path"')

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


def chapter_path(label):
    return f"module:{enc(f'GRHBlueprint.Chapters.{CHAPTER[label]}')}"


def adopted_document(label, decl, source):
    file = source.split(":")[0]
    owner_module = file.removesuffix(".lean").replace("/", ".")
    key = [enc(f"GRHBlueprint.Chapters.{CHAPTER[label]}"),
           [enc(label), [PACKAGE, [enc(owner_module), enc(decl)]]]]
    return {"context": {"language": "markdown", "project": PROJECT},
            "path": f"{chapter_path(label)}#adopted-docstring:{json.dumps(key, separators=(',', ':'))}"}


def native_requirement(label, decl, role):
    return {"name": role, "subject": {"declaration": {
        "key": realization_key(label, "lean", role), "object": lean_object(decl)}}}


def source_docstring(source):
    """The `/-- … -/` comment directly above the declaration at `file:line`, or None."""
    file, line = source.split(":")
    lines = (GRH_SRC / file).read_text(encoding="utf-8").splitlines()
    i = int(line) - 2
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
    """Plain text of the Markdown in a GRH docstring (code spans, bold, list items)."""
    text = re.sub(r"^\s*\* ", "", text, flags=re.M)
    return " ".join(text.replace("**", "").replace("`", "").split())


def markdown_items(text):
    """The ordered top-level `* ` bullet items of a docstring, each as plain text."""
    items, current = [], None
    for line in text.splitlines():
        if re.match(r"\s*\* ", line):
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
    depth, i = 0, start
    for m in re.finditer(r"<(/?)div\b", text[start:]):
        depth += -1 if m.group(1) else 1
        if depth == 0:
            return text[start:start + m.end() + text[start + m.end():].index(">") + 1]
    return text[start:]


def statement_body(text, label):
    anchor = text.find(f'id="--informal-preview-{label}--statement"')
    if anchor < 0:
        return None
    m = re.compile(r'<div class="bp_content\b').search(text, anchor)
    return element_at(text, m.start()) if m else None


def query(*args):
    proc = subprocess.run(["scripts/ro.sh", "lake", "exe", "vbp", "query", "--site", str(SITE_ROOT), *args],
                          capture_output=True, text=True)
    lines = [line for line in proc.stdout.splitlines() if line.startswith("{")]
    if proc.returncode != 0 or not lines:
        sys.exit(f"FAIL vbp query {' '.join(args)}: exit {proc.returncode}\n{proc.stderr[-2000:]}")
    return json.loads(lines[-1])


def selected_role(target, axis):
    """The native role a dependency on `target` selects along `axis`."""
    roles = SPINE[target][3]
    return roles[0] if len(roles) == 1 else axis


def check_uses(label, want_s, want_p, previews):
    uses = query("uses", label)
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
        page, _, anchor = (entry.get("href") or "").partition("#")
        path = SITE / page / "index.html"
        if not path.is_file() or f'id="{anchor}"' not in path.read_text(encoding="utf-8"):
            fail(f"{label}: use of {target} has no page or anchor for {entry.get('href')!r}")
    return len(got_s), len(got_p)


def check_status(label, decl, want_s, want_p, roles, source, previews):
    status = query("status", label)
    if status.get("label") != label:
        fail(f"{label}: status answered for {status.get('label')!r}")
    snaps = status.get("sourceDeclarationSnapshots") or []
    if [s.get("name") for s in snaps] != [decl]:
        fail(f"{label}: source snapshots {[s.get('name') for s in snaps]}, expected exactly [{decl}]")
    for snap in snaps:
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
    want_real.append(("verso" if label in VERSO_STATEMENT else "markdown", "statement"))
    if roles == THEOREM:
        want_real.append(("verso", "proof"))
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
            want_doc = adopted_document(label, decl, source)
            if docs != [want_doc]:
                fail(f"{label}: adopted Markdown document key {json.dumps(docs)[:300]}, "
                     f"expected {json.dumps(want_doc)[:300]}")
        elif lang == "verso":
            prefix = f"{chapter_path(label)}#selection:"
            path = docs[0].get("path", "") if len(docs) == 1 else ""
            try:
                key = json.loads(path[len(prefix):]) if path.startswith(prefix) else None
            except ValueError:
                key = None
            ok = (len(docs) == 1 and docs[0].get("context") == {"language": "verso", "project": PROJECT}
                  and isinstance(key, list) and len(key) == 2 and key[0] == enc(label)
                  and key[1][:1] == [enc("verso")] and key[1][1][0] == enc(role)
                  and re.fullmatch(r"[0-9a-f]{64}", key[1][1][1] or ""))
            if not ok:
                fail(f"{label}: Verso {role} document key {json.dumps(docs)[:300]}")
    if sorted(got_real) != sorted(want_real):
        fail(f"{label}: realizations {sorted(got_real)}, expected {sorted(want_real)}")
    adopted = get(previews.get(f"{label}--statement"), "adoptedStatementAvailable")
    if bool(adopted) != (label not in VERSO_STATEMENT):
        fail(f"{label}: manifest adoptedStatementAvailable = {adopted!r}")

    # Native evidence, bound to its requirement.
    native = {}
    for ev in assessment.get("evidence") or []:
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
            "assumptions": (obs.get("assumptions"), None),
        }
        assumptions = obs.get("assumptions") or []
        if len(assumptions) != len(AXIOMS) or sorted(assumptions) != AXIOMS:
            fail(f"{label}/{role}: assumptions {assumptions}, expected exactly {AXIOMS}")
        for name, (got, want) in checks.items():
            if name != "assumptions" and got != want:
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
        if set(selection) != {"ok"} or len(chosen) != 1 or target not in SPINE:
            fail(f"{label}: dependency on {target} selection {json.dumps(selection)[:200]}")
            continue
        pick = chosen[0]
        want = (selected_role(target, axis), target, lean_object(SPINE[target][0]))
        got = (pick.get("name"), get(pick, "subject", "declaration", "key", "node"),
               get(pick, "subject", "declaration", "object"))
        if got != want:
            fail(f"{label}: {axis} dependency on {target} selects {got}, expected {want}")
    if sorted(got_sel) != want_sel:
        fail(f"{label}: dependency selections {sorted(got_sel)}, expected {want_sel}")
    return len(native), got_real


def panels(text, decl):
    """Start offsets of the declaration panel elements for `decl` in `text`."""
    return [text.rfind("<div", 0, m.start()) for m in re.finditer(f'data-decl="{re.escape(decl)}"', text)]


def check_panel(label, decl, source, where, text, at, docstring):
    file, line = source.split(":")
    window = element_at(text, at)
    links = list(SOURCE_LINK.finditer(window))
    if len(links) != 1 or len(ANY_SOURCE_LINK.findall(window)) != 1:
        fail(f"{label}: panel for {decl} in {where} has {len(ANY_SOURCE_LINK.findall(window))} source "
             f"links ({len(links)} well-formed), expected exactly 1")
    for m in links:
        link_revs.add(m.group("rev"))
        start, end = int(m.group("start")), int(m.group("end"))
        if m.group("repo") != REPO or m.group("rev") != PUBLISHED_REV:
            fail(f"{label}: {where} links {m.group('repo')}@{m.group('rev')}, "
                 f"expected {REPO}@{PUBLISHED_REV}")
        if m.group("file") != file or not start <= int(line) <= end:
            fail(f"{label}: {where} links {m.group('file')}#L{start}-L{end}, expected {file} around {line}")
    doc_m = re.search(r'<div class="docstring">', window)
    if docstring is not None:
        if doc_m is None:
            fail(f"{label}: panel docstring for {decl} in {where} missing from src/{file}")
        elif html_text(element_at(window, doc_m.start())) != markdown_text(docstring):
            fail(f"{label}: panel docstring for {decl} in {where} differs from src/{file}")


def check_source_links(label, decl, source, pages, cache):
    if not (GRH_SRC / source.split(":")[0]).is_file():
        fail(f"{label}: expected source file grh/src/{source.split(':')[0]} does not exist")
    docstring = source_docstring(source)
    page_panels = [(name, text, at) for name, text in pages.items() for at in panels(text, decl)]
    preview = cache.get(f"Informal.LeanCodePreview.{decl}") or ""
    cache_panels = [(f"cache:{decl}", preview, at) for at in panels(preview, decl)]
    for kind, found in (("chapter", page_panels), ("cached", cache_panels)):
        if len(found) != 1:
            fail(f"{label}: {len(found)} {kind} panels for {decl}, expected exactly 1")
        for where, text, at in found:
            check_panel(label, decl, source, where, text, at, docstring)
    return len(page_panels) + len(cache_panels)


def check_bodies(label, source, pages, cache):
    """Adopted statement bodies, rendered and cached, against the source comment."""
    docstring = source_docstring(source)
    if docstring is None:
        fail(f"{label}: no /-- … -/ comment above grh/src/{source}")
        return
    want = markdown_text(docstring)
    chapter = f"{SPINE_PAGE[CHAPTER[label]]}/index.html"
    for where, text in ((chapter, pages.get(chapter, "")), ("cache", cache.get(f"{label}--statement", ""))):
        body = statement_body(text, label) if where != "cache" else text
        got = html_text(body) if body else None
        want_items = markdown_items(docstring)
        if body is not None and html_items(body) != want_items:
            got_items = html_items(body)
            fail(f"{label}: {where} statement list items differ from the source bullets "
                 f"({len(got_items)} vs {len(want_items)}): {got_items!r:.200}")
        if got != want:
            fail(f"{label}: {where} statement body differs from the grh/src comment: "
                 f"{(got or '')[:120]!r} vs {want[:120]!r}")


def check_pages():
    if not SITE.is_dir():
        fail(f"missing site {SITE}")
        return
    published = {str(p.relative_to(SITE)) for p in SITE.rglob("*.html")}
    for page in sorted(PAGES - published):
        fail(f"missing page {page}")
    for page in sorted(published - PAGES):
        fail(f"unexpected (stale?) page {page}")


def main(argv=None):
    global SITE_ROOT, SITE
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ["--site"] and len(argv) == 2:
        SITE_ROOT = Path(argv[1])
        SITE = SITE_ROOT / "html-multi"
    elif argv:
        sys.exit(f"usage: {sys.argv[0]} [--site DIR]")
    manifest = json.loads((SITE / "-verso-data/blueprint-manifest.json").read_text(encoding="utf-8"))
    previews = {p["key"]: p for p in manifest["previews"]}
    cache = {e["key"]: e["html"] for e in json.loads(
        (SITE / "-verso-data/blueprint-html-cache.json").read_text(encoding="utf-8"))["entries"]}
    pages = {p: (SITE / p).read_text(encoding="utf-8") for p in PAGES if (SITE / p).is_file()}

    labels = [e.get("label") for e in query("labels").get("labels") or []]
    if sorted(labels) != sorted(SPINE):
        fail(f"label set mismatch: extra {sorted(set(labels) - set(SPINE))}, "
             f"missing {sorted(set(SPINE) - set(labels))}, count {len(labels)}")
    totals = {"S": 0, "P": 0, "native": 0, "links": 0}
    realizations = []
    for label, (decl, want_s, want_p, roles, source) in SPINE.items():
        s, p = check_uses(label, want_s, want_p, previews)
        n, real = check_status(label, decl, want_s, want_p, roles, source, previews)
        links = check_source_links(label, decl, source, pages, cache)
        if label not in VERSO_STATEMENT:
            check_bodies(label, source, pages, cache)
        totals["S"] += s
        totals["P"] += p
        totals["native"] += n
        totals["links"] += links
        realizations += real
        print(f"{label:24} {decl:44} native={sorted(roles)} S={s} P={p} links={links}")
    check_pages()

    prose = {k: realizations.count(k) for k in
             [("markdown", "statement"), ("verso", "statement"), ("verso", "proof")]}
    print(f"labels={len(labels)} S={totals['S']} P={totals['P']} native={totals['native']} "
          f"markdown statements={prose[('markdown', 'statement')]} "
          f"verso statements={prose[('verso', 'statement')]} verso proofs={prose[('verso', 'proof')]} "
          f"source links={totals['links']} link revisions={sorted(link_revs)}")
    want = {"S": 33, "P": 28, "native": 50, "links": 58}
    for key, value in want.items():
        if totals[key] != value:
            fail(f"total {key} = {totals[key]}, expected {value}")
    if prose != {("markdown", "statement"): 28, ("verso", "statement"): 1, ("verso", "proof"): 21}:
        fail(f"prose realizations {prose}, expected 28 Markdown statements, 1 Verso statement, "
             "21 Verso proofs")
    native_roles = {r: sum(r in spec[3] for spec in SPINE.values())
                    for r in ("statement", "proof", "implementation")}
    if native_roles != {"statement": 22, "proof": 21, "implementation": 7}:
        fail(f"native roles {native_roles}, expected 22 statements, 21 proofs, 7 implementations")
    if len(previews) != 79 or len(cache) != 79:
        fail(f"{len(previews)} manifest previews and {len(cache)} cache entries, expected 79 each")
    if failures:
        print(f"{len(failures)} failure(s)")
        sys.exit(1)
    print("all checks passed")


if __name__ == "__main__":
    main()
