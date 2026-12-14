#!/usr/bin/env python3
"""Check the Wave 5 figure in rendered HTML. Pass --tex FILE to check the emitted book too.

`remainder-terms` (Chapter 10) rebuilds the coefficient table of `totalRemainder_eq` by formal
addition. The three signed windows (modulus, cut-off, multiplicity) are read from the Lean statement
of the per-integer expansion. The audit compares them with the painted rows, the single
cancellation and the two summary identities."""

import argparse
import re
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree

from audit_wave3 import (AMBER, SVG, alphabetic, check_math, is_math, math_leaves, math_reading, outline_box,
                         run_size, text_width, visible_marks)

PAGES = {
    "remainder-terms": "Prime-sums-and-the-main-amount",
}
TITLES = {
    "remainder-terms": "Why three remainder terms survive",
}
RH = Path(__file__).resolve().parents[1] / "riemann-hypothesis"
PRIME_SUMS = RH / "src/New/Reduction/PrimeSums.lean"

# The figure's names for the Lean terms: A = #Φ_a, B = #Φ_b and q = q₀.
COUNTS = {"aPlaces": "A", "bPlaces": "B"}
MODULI = {"1": "1", "P.q₀": "q"}
CUTOFFS = {"D.x₁": "x_1", "D.x": "x"}
# New/Reduction/PrimeSums.lean:137, after dividing by a: one window per summand.
WINDOW = re.compile(r"(?P<sign>[+-]?)\s*(?:#D\.(?P<count>aPlaces|bPlaces) \* \(\s*)?"
                    r"lambdaKResidueClass P\.d (?P<modulus>1|P\.q₀) n \* \(D\.a / n - D\.a / (?P<cut>D\.x₁|D\.x) : ℝ\)⁺")
# :151 and :179, divided by a; :191 keeps the factor a.
LEAN_MAIN = {"logx_1": {("A",): 1}, "c_1": {("A",): 1}, "logx/φ": {("B",): 1}, "logx_1/φ": {("B",): -1}}
LEAN_TOTAL = {"R_1(x_1)": {("A", "a"): 1}, "R_q(x)": {("B", "a"): 1}, "R_q(x_1)": {("B", "a"): -1}}
CANCEL_GAP = (1, 10)  # SVG units between the cancellation connector and each c_q.
X_HEIGHT, DESCENDER = 0.519, 0.21  # Liberation Sans Bold, in em: the ink of c and of q.

CAPTIONS = {
    "remainder-terms": (
        "The order-a prime sums over the a-places, divided by a.",
        "Every a-place contributes the unrestricted window at x₁.",
        "For n ≡ 1 mod q₀, the place count gives B changes of weight from a/x₁ to a/x, one for each b-place.",
        "These add B times the class-1 window at x and subtract B times the class-1 window at x₁.",
        "A and B are the numbers of a-places and b-places, q = q₀ and φ = φ(q).",
        "The two class-1 constants cancel and A c₁ remains.",
        "Subtracting A times the expected value, divided by a, removes the main-term column",
        "a times the remaining column is the total remainder.",
        "nothing is claimed about the sign of R.",
    ),
}
DESCRIPTIONS = {
    "remainder-terms": (
        "A is the number of a-places, B the number of b-places, q = q₀ and φ = φ(q).",
        "all n with coefficient plus A at cut-off x₁, gives the remainder plus A times R sub 1 of x₁",
        "class 1 modulo q with coefficient plus B at cut-off x, gives plus B times R sub q of x",
        "class 1 with coefficient minus B at cut-off x₁, gives minus B times R sub q of x₁",
        "The terms plus B c sub q and minus B c sub q cancel, while A c sub 1 remains.",
        "totalRemainder equal to a times the quantity A R sub 1 of x₁ plus B times the difference "
        "R sub q of x minus R sub q of x₁", "The signs are those of the coefficients, not of the remainders.",
    ),
}
# The TeX book prints title, description and caption as text, escaping these characters.
TEX_SPECIAL = set("_^#$%&{}\\~")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def one(items, description):
    matches = list(items)
    require(len(matches) == 1, f"expected one {description}, found {len(matches)}")
    return matches[0]


def declaration(source, name):
    """The comment-free, whitespace-normalized text of one Lean declaration."""
    code = re.sub(r"/-.*?-/|--[^\n]*", "", source.read_text(encoding="utf-8"), flags=re.S)
    parts = re.split(r"^(?:private |@\[[^\]]*\]\s*)*(?:theorem|lemma|def) (\S+)", code, flags=re.M)
    body = one((body for decl, body in zip(parts[1::2], parts[2::2]) if decl == name), name)
    return " ".join(body.split())


def check_lean_sources():
    """Read the windows from Lean, and flag changes to the identities."""
    expansion = declaration(PRIME_SUMS, "sum_aPlaces_lambdaKResidueClass_mul_posPart")
    statement = expansion.split(":= by")[0].split("=", 1)[1]
    windows = []
    for m in WINDOW.finditer(statement):
        # A bare summand inherits the count of the product it follows.
        count = COUNTS[m["count"]] if m["count"] else windows[-1][2]
        windows.append((MODULI[m["modulus"]], CUTOFFS[m["cut"]], count, -1 if m["sign"] == "-" else 1))
    require(windows == [("1", "x_1", "A", 1), ("q", "x", "B", 1), ("q", "x_1", "B", -1)],
            f"PrimeSums.lean: recheck the three windows of the per-integer expansion, found {windows}")
    witnesses = (
        ("sum_lambdaKResidueClass_mul_posPart",
         ("A * (primeRemainder d q z + log z / q.totient + (logDerivMean d q 1).re)",)),
        ("f_eq_card_aPlaces_mul", ("D.f = #D.aPlaces * P.q₀.totient",)),
        ("card_aPlaces_mul_mainPrimeSum",
         ("#D.aPlaces * D.mainPrimeSum = D.a * (#D.aPlaces * (D.logX₁ + (logDerivMean P.d 1 1).re) + "
          "#D.bPlaces * ((D.logX - D.logX₁) / P.q₀.totient))",)),
        ("totalRemainder_eq",
         ("D.totalRemainder = D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) + "
          "#D.aPlaces * primeRemainder P.d 1 D.x₁)",)),
    )
    for name, expressions in witnesses:
        body = declaration(PRIME_SUMS, name)
        for expression in expressions:
            require(expression in body, f"PrimeSums.lean, {name}: recheck the figure against {expression!r}")
    return windows


# Formal sums: {atom: {monomial: coefficient}}, a monomial being a sorted tuple of the letters
# A, B and a. A quotient by φ or a is part of its atom, as in `logx/φ`.
ATOM = re.compile(r"R_[1q]\((?:x_1|x)\)|log(?:x_1|x)|c_[1q]|mainPrimeSum|totalRemainder")
LETTERS = "ABa"


def add(total, terms, sign=1):
    for atom, coefficients in terms.items():
        entry = total.setdefault(atom, Counter())
        for monomial, c in coefficients.items():
            entry[monomial] += sign * c
    return total


def normal(terms):
    """Drop zero coefficients, so formal sums compare as plain dictionaries."""
    out = {atom: {m: c for m, c in cs.items() if c} for atom, cs in terms.items()}
    return {atom: cs for atom, cs in out.items() if cs}


def parse_sum(text):
    """A painted reading, spaces removed, as a formal sum. Coefficients are the letters before a
    term; every term needs an atom or a bracketed sum."""
    pos = 0

    def peek():
        return text[pos] if pos < len(text) else ""

    def term():
        nonlocal pos
        letters = []
        while peek() and peek() in LETTERS:
            letters.append(peek())
            pos += 1
            if peek() == "·":
                pos += 1
        if peek() in ("(", "["):
            close = ")" if peek() == "(" else "]"
            pos += 1
            inner = expression()
            require(peek() == close, f"unbalanced {text!r}")
            pos += 1
        else:
            match = ATOM.match(text, pos)
            require(match, f"unreadable term at {text[pos:]!r} in {text!r}")
            pos = match.end()
            inner = {match[0]: Counter({(): 1})}
        if peek() == "/":
            pos += 1
            require(peek() in ("φ", "a"), f"unexpected quotient in {text!r}")
            inner = {f"{atom}/{peek()}": cs for atom, cs in inner.items()}
            pos += 1
        return {atom: Counter({tuple(sorted(m + tuple(letters))): c for m, c in cs.items()})
                for atom, cs in inner.items()}

    def expression():
        nonlocal pos
        total = {}
        sign = 1
        if peek() in ("+", "−"):
            sign = 1 if peek() == "+" else -1
            pos += 1
        add(total, term(), sign)
        while peek() in ("+", "−") and peek():
            sign = 1 if peek() == "+" else -1
            pos += 1
            add(total, term(), sign)
        return total

    result = expression()
    require(pos == len(text), f"unreadable tail {text[pos:]!r} in {text!r}")
    return normal(result)


def window_terms(modulus, cut, count, sign):
    """The remainder and main term of one window, from `sum_lambdaKResidueClass_mul_posPart`."""
    k = Counter({(count,): sign})
    main = {f"log{cut}" + ("" if modulus == "1" else "/φ"): k, f"c_{modulus}": k}
    return {f"R_{modulus}({cut})": k}, main


def window_title(modulus, cut, count, sign):
    return f"{'Alln' if modulus == '1' else 'Class1'},{'+' if sign > 0 else '−'}{count}at{cut}"


def run_box(mark):
    """Advance box (left, top, right, bottom) of a painted run, y down, half its size about its
    central baseline."""
    size, _ = run_size(mark)
    width = text_width(mark.element, "".join(mark.element.itertext())) * abs(mark.transform[0])
    x, y = mark.xy()
    return x, y - size / 2, x + width, y + size / 2


def union(boxes):
    boxes = [b for b in boxes if b]
    return (min(b[0] for b in boxes), min(b[1] for b in boxes),
            max(b[2] for b in boxes), max(b[3] for b in boxes))


def math_box(mark):
    return union(run_box(m) for m, _ in math_leaves(mark) if m.element.tag == SVG + "text")


def label_box(mark):
    return math_box(mark) if is_math(mark.element) else run_box_text(mark)


def run_box_text(mark):
    """Box of a plain label, honouring its anchor."""
    left, top, right, bottom = run_box(mark)
    shift = {"middle": (right - left) / 2, "end": right - left}.get(mark.element.get("text-anchor"), 0)
    return left - shift, top, right - shift, bottom


def inside(box, outer, margin=0):
    return (outer[0] - margin <= box[0] and box[2] <= outer[2] + margin
            and outer[1] - margin <= box[1] and box[3] <= outer[3] + margin)


def baseline(mark):
    """The y (down) of a MathBox label's alphabetic baseline: its box origin."""
    return mark.point(0, 0)[1]


def reading(mark):
    return math_reading(mark.element) if is_math(mark.element) else "".join("".join(mark.element.itertext()).split())


def fills(mark):
    return {e.get("fill") for e in mark.element.iter() if e.tag in (SVG + "text", SVG + "path")}


def arrows(paths):
    """(tip, tail, colour) for each filled arrowhead and the stroked shaft that ends at its base."""
    shafts = [m for m in paths if m.element.get("stroke") not in (None, "none") and len(m.vertices()) == 2]
    found, used = [], set()
    for head in paths:
        v = head.vertices()
        if head.element.get("fill") in (None, "none") or len(v) != 3 or head.element.get("stroke") not in (None, "none"):
            continue
        tip, left, right = v
        base = ((left[0] + right[0]) / 2, (left[1] + right[1]) / 2)
        ends = [(i, m) for i, m in enumerate(shafts) for end in m.vertices()
                if abs(end[0] - base[0]) <= 0.5 and abs(end[1] - base[1]) <= 0.5]
        require(len(ends) == 1, f"arrowhead at ({tip[0]:.1f}, {tip[1]:.1f}) needs one shaft")
        i, shaft = ends[0]
        used.add(i)
        a, b = shaft.vertices()
        tail = b if abs(a[0] - base[0]) <= 0.5 and abs(a[1] - base[1]) <= 0.5 else a
        require(shaft.element.get("stroke") == head.element.get("fill"),
                f"arrow at ({tip[0]:.1f}, {tip[1]:.1f}) has a shaft of another colour")
        found.append((tip, tail, head.element.get("fill")))
    return found, [m for i, m in enumerate(shafts) if i not in used]


def scripted(mark, base, script, color):
    """(box, base run, script run) for each `base` followed by a subscript `script` painted `color`."""
    texts = [m for m, _ in math_leaves(mark) if m.element.tag == SVG + "text"]
    found = []
    for i, m in enumerate(texts[:-1]):
        nxt = texts[i + 1]
        if ("".join(m.element.itertext()) == base and "".join(nxt.element.itertext()) == script
                and m.element.get("fill") == color and nxt.element.get("fill") == color):
            found.append((union([run_box(m), run_box(nxt)]), m, nxt))
    return found


def check_remainder_terms(marks, texts, paths, windows):
    by_reading = {}
    for mark, label in texts:
        by_reading.setdefault(reading(mark), []).append(mark)
    outlines = [(outline_box(m), m.element.get("stroke")) for m in paths
                if " A" in m.element.get("d", "") and m.element.get("stroke") not in (None, "none")]

    # The three window panels, top to bottom, each holding its title and two entries.
    rows = []
    for modulus, cut, count, sign in windows:
        title = one(by_reading.get(window_title(modulus, cut, count, sign), ()), f"window title for {(modulus, cut, count, sign)}")
        panel = one((box for box, stroke in outlines if inside(label_box(title), box)), "window panel")
        entries = sorted((m for m, _ in texts if is_math(m.element) and m is not title and inside(math_box(m), panel)),
                         key=lambda m: math_box(m)[0])
        require(len(entries) == 2, f"window {window_title(modulus, cut, count, sign)} must hold a remainder and a main term")
        rem, main = entries
        require(abs(baseline(rem) - baseline(main)) <= 0.01, "a window's two entries must share one baseline")
        require(math_box(title)[3] < min(math_box(rem)[1], math_box(main)[1]), "a window's title must sit above its entries")
        for entry in entries:
            require(reading(entry)[:1] in ("+", "−"), f"entry {reading(entry)!r} must show its sign")
        want_rem, want_main = window_terms(modulus, cut, count, sign)
        require(parse_sum(reading(rem)) == normal(want_rem),
                f"remainder of {window_title(modulus, cut, count, sign)}: painted {reading(rem)!r}")
        require(parse_sum(reading(main)) == normal(want_main),
                f"main term of {window_title(modulus, cut, count, sign)}: painted {reading(main)!r}")
        rows.append((title, panel, rem, main))
    require([r[1][1] for r in rows] == sorted(r[1][1] for r in rows) and
            all(a[1][3] < b[1][1] for a, b in zip(rows, rows[1:])), "the windows must be stacked in order")
    require(len({round(math_box(r[2])[0], 2) for r in rows}) == 1, "the remainders must share a left edge")
    require(len({round(math_box(r[3])[2], 2) for r in rows}) == 1, "the main terms must share a right edge")
    for header, edge, side in (("Remainder", math_box(rows[0][2])[0], 0), ("Main term", math_box(rows[0][3])[2], 2)):
        mark = one(by_reading.get(header.replace(" ", ""), ()), f"column header {header!r}")
        require(abs(label_box(mark)[side] - edge) <= 1 and label_box(mark)[3] < rows[0][1][1],
                f"column header {header!r} must head its column")

    # Column sums by formal addition: one cancellation in the main terms, none in the remainders.
    remainders, mains = {}, {}
    for _, _, rem, main in rows:
        add(remainders, parse_sum(reading(rem)))
        add(mains, parse_sum(reading(main)))
    mains = normal(mains)
    require("c_q" not in mains and mains.get("c_1") == {("A",): 1}, "only the two c_q terms may cancel")
    require(mains == normal(LEAN_MAIN), f"main-term column sums to {mains}")
    lhs = one(by_reading.get("A·mainPrimeSum/a", ()), "expected-value label A · mainPrimeSum/a")
    total = one(by_reading.get("totalRemainder", ()), "totalRemainder label")
    # The two continued lines, by position: the column sum, then the total remainder.
    equations = sorted((m for m, _ in texts if is_math(m.element) and reading(m).startswith("=")),
                       key=lambda m: math_box(m)[1])
    require(len(equations) == 2, f"expected two continued equations, found {len(equations)}")
    rhs, result = equations
    require(parse_sum(reading(rhs)[1:]) == normal(LEAN_MAIN), f"main-term column sum painted {reading(rhs)!r}")
    require(math_box(lhs)[3] < math_box(rhs)[1], "the main-term column sum must follow A · mainPrimeSum/a")
    scaled = {atom: {tuple(sorted(m + ("a",))): c for m, c in cs.items()} for atom, cs in normal(remainders).items()}
    require(parse_sum(reading(result)[1:]) == normal(LEAN_TOTAL) == scaled,
            f"total remainder painted {reading(result)!r}, expected a times the remainder column")
    require(math_box(total)[3] < math_box(result)[1] and math_box(rhs)[3] < math_box(total)[1],
            "the total remainder must follow the main-term column")

    # The cancellation: the two c_q painted amber, joined by one amber connector, and nothing else amber.
    amber_runs = [m for _, _, rem, main in rows for entry in (rem, main) for m, _ in math_leaves(entry)
                  if m.element.tag == SVG + "text" and m.element.get("fill") == AMBER]
    require(["".join(m.element.itertext()) for m in amber_runs] == ["c", "q", "c", "q"]
            and [r for r in rows if scripted(r[3], "c", "q", AMBER)] == rows[1:],
            "exactly the c_q of the two class-1 windows must be painted amber")
    upper, _, upper_q = scripted(rows[1][3], "c", "q", AMBER)[0]
    lower, lower_c, _ = scripted(rows[2][3], "c", "q", AMBER)[0]
    connectors = [m.vertices() for m in paths if m.element.get("stroke") == AMBER and len(m.vertices()) == 2]
    top, bottom = sorted(one(connectors, "amber cancellation connector"), key=lambda p: p[1])
    low, high = CANCEL_GAP
    require(abs(top[0] - bottom[0]) <= 0.01 and upper[0] <= top[0] <= upper[2] and lower[0] <= bottom[0] <= lower[2],
            "the cancellation connector must run straight down through both c_q")
    # Ink edges from the alphabetic baselines: the descender of q above, the x-height of c below.
    below_upper = top[1] - (alphabetic(upper_q) + DESCENDER * run_size(upper_q)[0])
    above_lower = alphabetic(lower_c) - X_HEIGHT * run_size(lower_c)[0] - bottom[1]
    require(low <= below_upper <= high and low <= above_lower <= high,
            "the cancellation connector must end just clear of each c_q")
    for _, _, _, main in rows[:1]:
        require(all(m.element.get("fill") != AMBER for m, _ in math_leaves(main)), "A c₁ must not be marked as cancelled")
    note = one(by_reading.get("±Bc_qcancel", ()), "cancellation note ±B c_q cancel")
    box = math_box(note)
    require(fills(note) == {AMBER} and box[2] < top[0] and rows[1][1][3] < box[1] and box[3] < rows[2][1][1],
            "the cancellation note must sit in amber left of its connector, between the class-1 windows")


def check_wave5(key, svg, caption, svg_label, windows=None):
    if windows is None:
        windows = check_lean_sources()
    marks = list(visible_marks(svg))
    texts = [(m, svg_label(m.element)) for m in marks if m.element.tag == SVG + "text" or is_math(m.element)]
    paths = [m for m in marks if m.element.tag == SVG + "path"]
    for m in marks:
        if is_math(m.element):
            problems = check_math(m)
            require(not problems, "; ".join(problems))
    title = one(svg.findall(SVG + "title"), "SVG title")
    require(title.text == TITLES[key], f"title {title.text!r}")
    check_remainder_terms(marks, texts, paths, windows)
    desc = one(svg.findall(SVG + "desc"), "SVG description")
    description = " ".join("".join(desc.itertext()).split())
    prose = " ".join("".join(caption.itertext()).split()) if caption is not None else ""
    for text, role in ((title.text, "title"), (prose, "caption"), (description, "description")):
        require(not TEX_SPECIAL & set(text), f"{role} must read as plain text in the TeX summary")
    for phrase in DESCRIPTIONS[key]:
        require(phrase in description, f"description missing {phrase!r}")
    for phrase in CAPTIONS[key]:
        require(phrase in prose, f"caption missing {phrase!r}")


def main():
    from audit_spine import FIGURE_MARKUP, svg_label

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, default=Path("_out/site"), help="VBP site output directory")
    parser.add_argument("--tex", type=Path, help="also check the figure summaries in Verso's emitted TeX")
    args = parser.parse_args()
    windows = check_lean_sources()
    tex = args.tex.read_text(encoding="utf-8") if args.tex else None
    for key, route in PAGES.items():
        page = (args.site / "html-multi" / route / "index.html").read_text(encoding="utf-8")
        figures = (ElementTree.fromstring(m[0]) for m in FIGURE_MARKUP.finditer(page))
        figure = one((f for f in figures if f.get("id") == "grh-figure-" + key), key)
        svg = one(figure.findall(SVG + "svg"), "inline SVG")
        caption = one(figure.findall("figcaption"), "figure caption")
        check_wave5(key, svg, caption, svg_label, windows)
        if tex is not None:
            title = one(svg.findall(SVG + "title"), "figure title")
            desc = one(svg.findall(SVG + "desc"), "figure description")
            summary = f"{title.text}. {desc.text} {''.join(caption.itertext())}"
            escaped = summary.translate(str.maketrans({"_": r"\_", "^": r"\textasciicircum{}"}))
            require(tex.count(escaped) == 1, f"{key}: incomplete TeX summary")
        print(f"{key}: verified")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, ElementTree.ParseError) as error:
        raise SystemExit(f"Wave 5 audit failed: {error}") from error
