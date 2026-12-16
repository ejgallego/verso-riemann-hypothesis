#!/usr/bin/env python3
"""Check the two Wave 4 figures in rendered HTML. Pass --tex FILE to check the emitted book too."""

import argparse
import re
from fractions import Fraction
from math import ceil, log, log2
from pathlib import Path
from xml.etree import ElementTree

from audit_wave3 import (AMBER, BLUE, SVG, TEAL, WHITE, check_marker, check_math, classes, is_math,
                         marker_pairs, math_leaves, math_part, math_reading, same, visible_marks)

PAGES = {
    "greedy-translates": "Spanning-and-the-second-moment",
    "remainder-exponents": "The-one-sided-bound-and-nonvanishing",
}
MUTED = "rgb(70,88,115)"
CAPTIONS = {
    "greedy-translates": (
        "For b = 8 the full-source stopping allowance is 1/32.",
        "Restricting to the ramified source loses at most another 1/32",
        "the total missing fraction is at most 1/16.",
        "The actual span can reach the stopping threshold sooner.",
        "⌈log 32 / γ⌉ with γ = 2D_X/(5d_T).",
    ),
    "remainder-exponents": (
        "For fixed 0 < ε < 1/100 and all sufficiently large integers x",
        "the algebraic term and the two cut-off corrections give the one-sided upper bound (64φ(q₀) + 3)x^(−1/2 + 6ε)",
        "For each requested ε > 0 the exponent −1/2 + ε holds for all sufficiently large real x.",
        "δ = min(1/200, ε/6), so 6δ ≤ ε.", "For ρ ≠ 1 and 1/2 < β < Re ρ",
        "the choice ε = β − 1/2 supplies the exponent β − 1",
    ),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def one(items, description):
    matches = list(items)
    require(len(matches) == 1, f"expected one {description}, found {len(matches)}")
    return matches[0]


def check_points(actual, expected, description):
    require(len(actual) == len(expected), f"{description}: expected {len(expected)} points, got {len(actual)}")
    for i, ((x, y), (a, b)) in enumerate(zip(actual, expected)):
        require(same(x, a) and same(y, b), f"{description}[{i}]: expected ({a:g}, {b:g}), got ({x:g}, {y:g})")


def segment(paths, color, start, end, description):
    for path in paths:
        vertices = path.vertices()
        if path.element.get("stroke") == color and len(vertices) == 2:
            if all(same(v, want) for xy, ab in zip(vertices, (start, end)) for v, want in zip(xy, ab)):
                return path
    raise ValueError(f"{description}: missing segment from {start} to {end}")


def label(texts, name):
    return one((m for m, text in texts if text == name), f"painted label {name!r}")


def check_stop_label(mark, rule_y, stop):
    """The stopping allowance 2/b² = 1/32 is painted as two stacked fractions above its rule."""
    require(is_math(mark.element), "stopping label must be a stacked MathBox label")
    fractions = [g for g in mark.element.iter(SVG + "g") if "grh-frac" in classes(g)]
    parts = [tuple(math_part(c) for c in g if c.tag == SVG + "g") for g in fractions]
    b = 8
    require(parts == [("2", "/", "b^{2}"), (str(stop.numerator), "/", str(stop.denominator))]
            and Fraction(2, b**2) == stop,
            f"stopping label must paint 2 over b^2 and 1 over 32 with their rules, found {parts}")
    require(math_reading(mark.element).startswith("stopat"), "stopping label must read 'stop at'")
    problems = check_math(mark)
    require(not problems, "; ".join(problems))
    lowest = max(m.xy()[1] for m, _ in math_leaves(mark) if m.element.tag == SVG + "text")
    require(lowest < rule_y, "stopping label must sit above its dashed rule")


def check_greedy(paths, texts):
    # The five step ticks calibrate a linear axis; each halving on the y-axis has equal height.
    def x(k):
        return 70 + (k + 0.5) * 550 / 19

    def y(fraction):
        return 154 + (0.25 - log2(fraction)) * 346 / 6.75

    for k in range(0, 17, 4):
        check_points([label(texts, str(k)).xy()], [(x(k), 523)], f"step tick {k}")
        segment(paths, MUTED, (x(k), 500), (x(k), 506), f"step tick {k}")
    for power in range(6):
        fraction = Fraction(1, 2**power)
        check_points([label(texts, str(fraction)).xy()], [(56, y(fraction))], f"fraction tick {fraction}")
        segment(paths, MUTED, (64, y(fraction)), (70, y(fraction)), f"fraction tick {fraction}")

    # Spreading.lean: rate = 2 dim V / (5 dim W). For ε = 1/(8b²), stop at 16ε.
    b = 8
    stop = Fraction(16, 8 * b**2)
    rule = segment(paths, AMBER, (x(0), y(stop)), (x(18), y(stop)), "full-source stopping rule")
    require(rule.element.get("stroke-dasharray") not in (None, "none"), "expected dashed stopping rule")
    check_stop_label(label(texts, "stop at 2/b^{2} = 1/32"), y(stop), stop)
    label(texts, "Proof budget")
    for ratio, color, fill, radius, dash in (
        (Fraction(1), BLUE, WHITE, 7, "none"), (Fraction(1, 2), TEAL, TEAL, 4, "16 8"),
    ):
        rate = Fraction(2, 5) * ratio
        q = 1 - rate
        budget = ceil(log(1 / stop) / rate)
        crossing = next(k for k in range(budget + 1) if q**k <= stop)
        expected = [(x(k), y(q**k)) for k in range(crossing + 1)]
        curve = one((p for p in paths if p.clip and p.vertices() and p.element.get("stroke") == color),
                    f"clipped trace for q={q}")
        require(curve.element.get("stroke-dasharray") == dash, f"incorrect trace style for q={q}")
        check_points(curve.vertices(), expected, f"q={q} trace")
        # Each marker has a filled disk and a stroked outline. A missing half is a failed marker.
        circles = [p for p in paths if p.clip == curve.clip and p.radius() is not None]
        pairs = marker_pairs(circles)
        require(len(circles) == 2 * len(expected) and all(check_marker(pair, color, fill, radius) for pair in pairs),
                f"incorrect marker layers or style for q={q}")
        check_points([paint.xy() for paint, _ in pairs], expected, f"q={q} markers")
        suffix = "" if ratio == 1 else "/2"
        terminal = label(texts, f"D_X = d_T{suffix}: {crossing} steps")
        require("".join(terminal.element.itertext()) == f"DX = dT{suffix}: {crossing} steps",
                "X and T must be painted as subscripts")
        require(terminal.element.get("fill") == color, "terminal label has wrong series color")
        segment(paths, color, (x(budget), 500), (x(budget), 544), f"proof budget {budget}")
        check_points([label(texts, str(budget)).xy()], [(x(budget), 568)], f"proof budget {budget}")


def check_exponents(paths, texts):
    # OneSidedBound.lean: the integer lemma bounds logB by 2x^ε and m below by √x.
    # The sixth power gives 2^6 and 6ε. Its two remaining terms have exponents −2 and −2+ε.
    def x(t):
        return 53 + (float(t) + 2) * 265

    for name in ("Why −1/2 is the threshold", "Exponents of the remainder bounds", "x^{−2} + 2x^{−2 + ε}",
                 "64φ(q_0)x^{−1/2 + 6ε}", "Real exponents −1/2 + ε",
                 "−1/2 + 6δ ≤ −1/2 + ε", "Choose δ = min(1/200, ε/6) for the integer bound.",
                 "−1/2 + ε = β − 1 (ε = β − 1/2)", "β − 1 > −1/2 if and only if β > 1/2"):
        label(texts, name)
    ray_label = label(texts, "Real exponents −1/2 + ε")
    check_points([ray_label.xy()], [(x(-0.5) - 18, 316)], "real exponent label")
    require(ray_label.element.get("text-anchor") == "end", "real exponent label must end before the open circle")
    segment(paths, MUTED, (x(-2), 258), (x(0), 258), "exponent axis")
    for i in range(-4, 1):
        exponent = Fraction(i, 2)
        tick = label(texts, str(exponent).replace("-", "−"))
        check_points([tick.xy()], [(x(exponent), 281)], f"exponent label {exponent}")
        segment(paths, MUTED, (x(exponent), 253), (x(exponent), 264), f"exponent tick {exponent}")

    eps_limit = Fraction(1, 100)
    for start, slope, color in ((-2, 1, TEAL), (Fraction(-1, 2), 6, BLUE)):
        segment(paths, color, (x(start), 251), (x(start + slope * eps_limit), 251), "integer exponent range")
    dot = one((p for p in paths if p.radius() and p.element.get("fill") == TEAL), "fixed −2 exponent dot")
    check_points([dot.xy()], [(x(-2), 251)], "fixed −2 exponent")

    # The real estimate permits every ε > 0. The displayed ray ends at the zero tick.
    head = one((p for p in paths if p.element.get("fill") == AMBER and len(p.vertices()) == 3), "amber arrowhead")
    tip, lower, upper = head.vertices()
    require(same(tip[0], x(0)) and same(tip[1], 316) and same(lower[0], upper[0]) and
            lower[0] < tip[0] and upper[1] < tip[1] < lower[1], "the open ray must point right and end at zero")
    segment(paths, AMBER, (x(-0.5), 316), (lower[0], 316), "real exponent ray")
    ray_layers = [p for p in paths if p.element.get("fill") == WHITE or p.element.get("stroke") == AMBER]
    pair = one(marker_pairs(ray_layers), "open endpoint of the real exponent ray")
    require(check_marker(pair, AMBER, WHITE, 6), "real exponent ray must exclude −1/2")
    check_points([pair[0].xy()], [(x(-0.5), 316)], "open endpoint")


def check_wave4(key, svg, caption, svg_label):
    marks = list(visible_marks(svg))
    texts = [(m, svg_label(m.element)) for m in marks if m.element.tag == SVG + "text" or is_math(m.element)]
    paths = [m for m in marks if m.element.tag == SVG + "path"]
    for m in marks:
        if is_math(m.element):
            problems = check_math(m)
            require(not problems, "; ".join(problems))
    if key == "greedy-translates":
        check_greedy(paths, texts)
    else:
        title = one(svg.findall(SVG + "title"), "SVG title")
        require(title.text == "Why −1/2 is the threshold", "incorrect exponent threshold title")
        check_exponents(paths, texts)
    desc = one(svg.findall(SVG + "desc"), "SVG description")
    expected = ("Until the stopping threshold is met, one can choose translates",
                "γ = 2D_X/(5d_T)", "⌈log 32 / γ⌉", "3/5 when the source and target dimensions agree", "4/5 when the source dimension is half",
                "stopping threshold 2/b², which is 1/32 for b = 8", "7 and 16 steps", "9 and 18 steps") if key == "greedy-translates" else (
                    "For fixed 0 < ε < 1/100 and all sufficiently large integers x",
                    "adding both corrections to the algebraic term gives the upper bound (64φ(q₀) + 3)x^(−1/2 + 6ε)",
                    "For each ε > 0 the real bound holds for all sufficiently large real x",
                    "strictly greater than −1/2", "ε = β − 1/2 gives exactly β − 1",
                    "For every character the criterion applies at ρ ≠ 1 with 1/2 < β < Re ρ.",
                    "for every prime in the specified class", "The threshold may depend on the prime.")
    description = " ".join("".join(desc.itertext()).split())
    for phrase in expected:
        require(phrase in description, f"description missing {phrase!r}")
    prose = " ".join("".join(caption.itertext()).split()) if caption is not None else ""
    for phrase in CAPTIONS[key]:
        require(phrase in prose, f"caption missing {phrase!r}")


def check_lean_sources():
    """Flag changes to the proof expressions from which the two plots are calculated."""
    rh = Path(__file__).resolve().parents[1] / "riemann-hypothesis"
    tc = rh / ".lake/packages/TauCeti/TauCeti"
    analytic = rh / "src/New/Reduction/OneSidedBound.lean"
    spreading = tc / "LinearAlgebra/Spreading.lean"
    witnesses = (
        (spreading, "IsSpread.exists_codim_sup_range_le",
         ("16 * ε * finrank K W <", "(1 - 2 * finrank K V / (5 * finrank K W)) *")),
        (spreading, "IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_range_of_pos",
         ("set rate : ℝ := 2 * finrank K V / (5 * finrank K W)", "⌈Real.log (16 * ε)⁻¹ / rate⌉₊")),
        (tc / "NumberTheory/LFunctions/Zeros/OneSidedBound/Spanning/Basic.lean",
         "IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_map",
         ("16 * ε = 2 / b ^ 2", "(#t : ℝ) * ((finrank K V : ℝ) - finrank K U) ≤ 2 / b ^ 2 * finrank K W")),
        (rh / "src/New/Reduction/ShortAndEnough.lean", "enough_forms",
         ("(1 - 4 / D.b ^ 2) * D.targetDim ≤", "D.exists_le_finrank_iSup_range_normalizedPoincare")),
        (analytic, "eventually_primeRemainder_natCast_le",
         ("(hε : 0 < ε) (hε_lt : ε < 1 / 100)",
          "(64 * P.q₀.totient + 3) * (x : ℝ) ^ (-1 / 2 + 6 * ε)",
          "TauCeti.eventually_le_rpow_natCast_of_two_cutoffs", "D.primeRemainder_le")),
        (tc / "NumberTheory/LFunctions/Zeros/OneSidedBound/IntegerEstimate.lean",
         "eventually_le_rpow_natCast_of_two_cutoffs",
         ("24 ≤ ε * (B : ℝ)", "L ≤ (n : ℝ) ^ ε + 1", "L ≤ 2 * x ^ ε",
          "C * (2 * x ^ ε) ^ 6 / x ^ (1 / 2 : ℝ)", "R n ≤ C * L ^ 6 / m + |R y| + L * |S y|",
          "-(ε / 6 / 2) * (B : ℝ) + max ε 0 < -(1 / 2) + 6 * ε",
          "eventually_abs_add_mul_abs_le_rpow_of_log_rpow_decay hδ hpowerr hR hS",
          "herr y hy hylog L hLmax")),
        # With δ = ε/6 and εB ≥ 24, s ≤ −2. The figure expands the two
        # terms before the helper absorbs their sum into a single power.
        (tc / "Analysis/SpecialFunctions/Log/PowerDecay.lean",
         "eventually_abs_add_mul_abs_le_rpow_of_log_rpow_decay",
         ("let s := -(δ / 2) * (B : ℝ)", "let a := max α 0",
          "eventually_abs_le_rpow_of_log_rpow_decay hδ (le_refl s) hf",
          "eventually_abs_le_rpow_of_log_rpow_decay hδ (le_refl s) hg",
          "_ ≤ x ^ s + (x ^ a + 1) * x ^ s", "|f y| + L * |g y| ≤ x ^ r")),
        (analytic, "eventually_primeRemainder_le_mul_rpow",
         ("δ < 1 / 100 ∧ 6 * δ ≤ ε", "min (1 / 200) (ε / 6)")),
        (analytic, "grh", ("β - 1 = -1 / 2 + (β - 1 / 2)", "sub_pos.2 hβ", "hρ_ne hβρ", "LFunction_changeLevel _ χ h_pole")),
    )
    for source, name, expressions in witnesses:
        code = re.sub(r"/\-.*?\-/|--[^\n]*", "", source.read_text(encoding="utf-8"), flags=re.S)
        declarations = re.split(r"^(?:private )?(?:theorem|lemma) (\S+)", code, flags=re.M)
        body = one((body for decl, body in zip(declarations[1::2], declarations[2::2]) if decl == name), name)
        body = " ".join(body.split())
        for expression in expressions:
            require(expression in body, f"{source.name}, {name}: recheck the figure against {expression!r}")


def main():
    from audit_spine import FIGURE_MARKUP, svg_label

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, default=Path("_out/site"), help="VBP site output directory")
    parser.add_argument("--tex", type=Path, help="also check the figure summaries in Verso's emitted TeX")
    args = parser.parse_args()
    check_lean_sources()
    tex = args.tex.read_text(encoding="utf-8") if args.tex else None
    for key, route in PAGES.items():
        page = (args.site / "html-multi" / route / "index.html").read_text(encoding="utf-8")
        figures = (ElementTree.fromstring(m[0]) for m in FIGURE_MARKUP.finditer(page))
        figure = one((f for f in figures if f.get("id") == "grh-figure-" + key), key)
        svg = one(figure.findall(SVG + "svg"), "inline SVG")
        caption = one(figure.findall("figcaption"), "figure caption")
        check_wave4(key, svg, caption, svg_label)
        if tex is not None:
            title = one(svg.findall(SVG + "title"), "figure title")
            desc = one(svg.findall(SVG + "desc"), "figure description")
            summary = f"{title.text}. {desc.text} {''.join(caption.itertext())}"
            # Verso.Output.TeX escapes these two literal characters in the new formulas.
            escaped = summary.translate(str.maketrans({"_": r"\_", "^": r"\textasciicircum{}"}))
            require(tex.count(escaped) == 1, f"{key}: incomplete TeX summary")
        print(f"{key}: verified")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, ElementTree.ParseError) as error:
        raise SystemExit(f"Wave 4 audit failed: {error}") from error
