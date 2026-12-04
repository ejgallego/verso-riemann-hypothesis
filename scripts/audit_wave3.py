"""Independent math checks for three rendered Wave 3 figures."""

from dataclasses import dataclass
import re

SVG = "{http://www.w3.org/2000/svg}"
TOLERANCE = 0.001  # SVG viewBox units, above Illuminate's four-place rounding.
INK, TEAL, BLUE, AMBER, WHITE = (
    "rgb(24,38,59)", "rgb(17,107,102)", "rgb(23,72,139)", "rgb(143,74,22)", "rgb(255,255,255)",
)

# Expected readings from the RH theorems, in painted reading order.
# New/Determinant/Twist/LongForms.lean:200,271 and
# New/Reduction/Lattices/TwistedLattice.lean:503.
PANELS = {
    "long-forms": (
        ("basis completion", (
            "Why a nearly full family is long", "Complete the basis",
            "n forms + n′ auxiliary forms", "n′ = d_T − n",
            "The basis factor cancels between twists.", "Z(ξ) = det(Θ_ξ^{∗}Θ_ξ)",
        )),
        ("reciprocal height rows", (
            "Use the same local twist in both ratios",
            "Z(ξ_ι) / Z(1)", "Height ≤ c + 2δ + n′(2x₁²b² + b)",
            "Z(1) / Z(ξ_ι)", "Height ≤ d_T(b + S − M)",
        )),
        ("product formula", (
            "Pointwise product = 1", "The two signed height bounds sum to at least zero.",
            "d_T(M − S − b) ≤ c + 2δ + n′(2x₁²b² + b)",
        )),
        ("completion costs", (
            "Absorb the two error terms", "n′ ≤ 4d_T/b² 4(2x₁² + 1/b) ≤ b ≤ S",
            "n′(2x₁²b² + b) ≤ 4d_T(2x₁² + 1/b) ≤ d_T b",
        )),
        ("Theorem C conclusion", ("d_T(M − 3S) ≤ c + 2δ", "Theorem C · joint bound for the family")),
    ),
    # New/Reduction/Zeros/PrimeError.lean:236,286,292,349,368.
    "prime-remainders": (
        ("domains", ("Which poles survive smoothing?", "Integral converges", "Continuation", "0", "½", "1",
                     "Real part")),
        ("absolute convergence", (
            "Absolute convergence", "Re s > 1", "Dirichlet series", "∑_n≥1 λ(n)n^{−s} = s/[φ(q)(s − 1)] + G_q(s)",
            "Laplace integral", "Φ_q(s) = ∫₀^{∞} R_q(eᵛ)e^{(1−s)v} dv", "= [G_q(s)/s − c_q]/(s − 1)",
        )),
        ("removable singularity", (
            "Removable singularity at one", "G_q(1) = c_q", "Φ_q(1) = (G_q(s)/s)′|_s=1",
        )),
        ("continuation and residues", (
            "Meromorphic continuation", "Residues for Re ρ > 0, ρ ≠ 1",
            "Res_ρ G_q = (W_ρ − U_ρ)/φ(q)", "Res_ρ Φ_q = (U_ρ − W_ρ)/[φ(q)ρ(1 − ρ)]",
            "Hypothetical point with ½ < Re ρ < 1", "Possible simple pole only if U_ρ ≠ W_ρ",
        )),
    ),
    # New/Reduction/Zeros/PrimeError.lean:204. The scales 2, 4 are illustrative.
    "cutoff-kernel": (
        ("kernel and legend", ("How the cut-off changes the kernel", "K_z(t) = max(1/t − 1/z, 0)",
                               "Illustrative cut-offs", "K_2 (z = x = 2)", "K_4 (z = x₁ = 4)")),
        ("upper panel ticks", ("Kernel weight", "¾", "½", "¼", "0", "1", "2", "3", "4", "5", "6", "Input t")),
        ("lower panel ticks", ("Difference K_2(t) − K_4(t)", "0", "−⅛", "−¼", "1", "2", "3", "4", "5", "6", "Input t")),
        ("difference branches", ("Constant to 2, then rising to zero",
                                 "Between the cut-offs, the difference is ¼ − 1/t.")),
    ),
}

LABELS = {key: tuple(label for _, labels in panels for label in labels) for key, panels in PANELS.items()}

# The accessible reading must carry the mathematical qualifications on its own.
CAPTION = {
    "long-forms": (
        "Fix admissible data.", "independent forms span at least a fraction 1 − 4/b² of the target dimension",
        "M is the main amount and S = f a (log b)⁴",
        "c (V in the overview) and δ bound the logarithm of the squared covolume and the logarithmic index of this same family",
        "uses ι and its conjugate, hence two index costs", "one nonzero multiplier controls the finite-place denominators across all ι",
        "multiplier’s archimedean conjugates to the denominator losses over any finite set of primes",
    ),
    "prime-remainders": (
        "q ≥ 1 and an odd prime d coprime to q", "continuation theorem, also assume d ≡ 7 mod 8",
        "open endpoints mark the domains of the two displayed results", "real part of a hypothetical pole",
        "cancels the double-pole term against the logarithmic main term",
        "U and W count zero orders across the untwisted and quadratically twisted entire Dirichlet factors, respectively",
        "Equal totals cancel the residue even when both are positive",
    ),
    "cutoff-kernel": (
        "kernel weight at a real input t", "Multiply the integer samples by λ(n) and sum to obtain the smoothed sum",
        "weight of the error between the two cut-offs; it vanishes for t ≥ x₁",
        "signed remainder also subtracts the logarithmic main term and the centering constant",
    ),
}
DESCRIPTION = {
    "long-forms": (
        "n independent forms to a basis with n′ auxiliary forms", "squared volume Z of the whole lift times a basis determinant that cancels between twists",
        "Choose the local twists supplied by the inverse-height estimate",
        "At each pair ι, use the same twist for both ratios", "height at most c + 2δ + n′(2x₁²b² + b)",
        "reciprocal family has height at most the target dimension times (b + S − M)",
        "M is the main amount and S = f a (log b)⁴",
        "pointwise product is one, so the two signed upper bounds sum to at least zero",
        "at most 4/b² times the target dimension in missing directions",
        "4(2x₁² + 1/b) ≤ b, completion costs at most b times the target dimension",
        "b ≤ S for both error terms gives c + 2δ at least the target dimension times (M − 3S)",
    ),
    "prime-remainders": (
        "real part greater than one, the Dirichlet series and Laplace integral converge absolutely",
        "s divided by the product of φ of q and the quantity s minus one, plus G sub q of s",
        "integral is called Φ sub q of s", "R sub q of e to the v times exp((1−s)v) over nonnegative v",
        "divide G sub q of s by s, subtract c sub q, and divide the result by s minus one",
        "logarithmic main term cancels the double-pole term from smoothing",
        "amber dot at one marks a removable singularity", "G sub q equals c sub q",
        "derivative at one of the function s mapped to G sub q of s divided by s",
        "point ρ with real part greater than zero, other than 1",
        "residue of G sub q is W sub ρ minus U sub ρ, divided by φ of q",
        "residue of Φ sub q is U sub ρ minus W sub ρ, divided by φ of q times ρ times the quantity one minus ρ",
        "dark diamond between one half and one is hypothetical",
        "requires unequal total orders U and W for the untwisted and twisted factors, respectively",
    ),
    "cutoff-kernel": (
        "t at least one, the kernel with cut-off z is the positive part of 1/t minus 1/z",
        "illustrative cut-offs x = 2 and x₁ = 4", "Integer inputs are marked",
        "dashed curve with filled dots vanishes at two", "solid curve with open circles remains positive until four",
        "respective weights are one half and three quarters", "At two they are zero and one quarter",
        "at three they are zero and one twelfth", "Both are zero from four onward",
        "weight at the smaller cut-off minus the weight at the larger one",
        "stays at minus one quarter up to two, rises as one quarter minus 1/t up to four, and stays at zero thereafter",
    ),
}

NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?"
POINT = rf"({NUMBER})\s+({NUMBER})"
LINE = re.compile(rf"M{POINT}(?:\s+L{POINT})+(?:\s+Z)?")
CIRCLE = re.compile(rf"M({NUMBER}) 0 A({NUMBER}) ({NUMBER}) 0 0 1 ({NUMBER}) 0 "
                    rf"A({NUMBER}) ({NUMBER}) 0 0 1 ({NUMBER}) 0 Z")
TRANSFORM = re.compile(r"((?:matrix|scale|translate))\(([^()]*)\)")
RUN = re.compile(r"_(n≥1|s=1|[A-Za-z0-9ιξρ])|\^\{([^}]+)\}")
IDENTITY = (1, 0, 0, 1, 0, 0)


def compose(a, b):
    """Apply the local transform b followed by its inherited transform a."""
    p, q, r, s, x, y = a
    u, v, w, z, tx, ty = b
    return (p*u + r*v, q*u + s*v, p*w + r*z, q*w + s*z, p*tx + r*ty + x, q*tx + s*ty + y)


def svg_matrix(value):
    matrix = IDENTITY
    pos = 0
    for match in TRANSFORM.finditer(value):
        if value[pos:match.start()].strip(" ,"):
            raise ValueError(f"unsupported transform {value!r}")
        op = match[1]
        args = tuple(map(float, re.split(r"[\s,]+", match[2].strip())))
        if op == "matrix" and len(args) == 6:
            local = args
        elif op == "scale" and len(args) in (1, 2):
            local = (args[0], 0, 0, args[-1], 0, 0)
        elif op == "translate" and len(args) in (1, 2):
            local = (1, 0, 0, 1, args[0], args[1] if len(args) == 2 else 0)
        else:
            raise ValueError(f"unsupported transform {match[0]!r}")
        matrix = compose(matrix, local)
        pos = match.end()
    if value[pos:].strip(" ,"):
        raise ValueError(f"unsupported transform {value!r}")
    return matrix


@dataclass(frozen=True)
class Mark:
    element: object
    transform: tuple
    clip: str

    def point(self, x, y):
        a, b, c, d, tx, ty = self.transform
        return (a*x + c*y + tx, b*x + d*y + ty)

    def xy(self):
        return self.point(float(self.element.get("x", "0")), float(self.element.get("y", "0")))

    def vertices(self):
        path = self.element.get("d", "")
        if not LINE.fullmatch(path):
            return ()
        return tuple(self.point(float(x), float(y)) for x, y in re.findall(rf"[ML]{POINT}", path))

    def radius(self):
        match = CIRCLE.fullmatch(self.element.get("d", ""))
        if match:
            radius, *rest = map(float, match.groups())
            if radius > 0 and rest == [radius, radius, -radius, radius, radius, radius]:
                return radius
        return None


def visible_marks(element, matrix=IDENTITY, clip=""):
    style = element.get("style", "")
    if (element.tag == SVG + "defs" or "hidden" in element.attrib or element.get("aria-hidden") == "true"
            or element.get("display") == "none" or element.get("visibility") == "hidden"
            or re.search(r"(?:display:\s*none|visibility:\s*hidden)", style)):
        return
    matrix = compose(matrix, svg_matrix(element.get("transform", "")))
    clip = element.get("clip-path", clip)
    if element.tag in (SVG + "path", SVG + "text"):
        yield Mark(element, matrix, clip)
    for child in element:
        yield from visible_marks(child, matrix, clip)


def same(a, b):
    return abs(a - b) <= TOLERANCE


def read_labels(key, text_marks, span_shift, report):
    labels = sorted(text_marks, key=lambda pair: pair[0].xy()[::-1])
    offset = 0
    for panel, expected in PANELS[key]:
        actual = labels[offset:offset+len(expected)]
        offset += len(expected)
        for i, wanted in enumerate(expected):
            if i >= len(actual) or actual[i][1] != wanted:
                got = actual[i][1] if i < len(actual) else None
                report(f"{panel} painted label {i + 1}: expected {wanted!r}, found {got!r}")
                continue
            element = actual[i][0].element
            expected_runs = [("sub", sub) if sub else ("super", sup) for sub, sup in RUN.findall(wanted)]
            runs = [(span_shift(span), "".join(span.itertext())) for span in element if span_shift(span)]
            if runs != expected_runs:
                report(f"{panel} SVG subscript/superscript runs for {wanted!r}: expected {expected_runs}, found {runs}")
    if len(labels) != offset:
        report(f"expected {offset} painted labels, found {len(labels)}")


def check_prose(element, phrases, role, report):
    if element is None:
        return
    source = " ".join("".join(element.itertext()).split())
    for phrase in phrases:
        if phrase not in source:
            report(f"{role} must state {phrase!r}")


def check_rays(texts, paths, report):
    labels = {label: mark.xy() for mark, label in texts}
    needed = ("0", "½", "1", "Integral converges", "Continuation", "Removable singularity at one",
              "Hypothetical point with ½ < Re ρ < 1")
    if any(label not in labels for label in needed):
        return
    zero, half, one = (labels[key][0] for key in ("0", "½", "1"))
    lines = [(path, path.vertices()) for path in paths]
    lines = [(path, points) for path, points in lines if points]
    for label in ("0", "½", "1"):
        x, y = labels[label]
        ticks = [a for _, (a, b) in ((p, v) for p, v in lines if len(v) == 2)
                 if same(x, a[0]) and same(x, b[0]) and max(a[1], b[1]) < y]
        if len(ticks) != 1:
            report(f"real-part tick {label!r} must have one aligned vertical stroke")
    if not (zero < half < one and same(half, (zero + one)/2)):
        report("real-part ticks 0, ½, 1 must increase uniformly")

    circles = [m for m in paths if m.radius() is not None]
    for title, x, color, tick in (("Integral converges", one, TEAL, "1"), ("Continuation", zero, BLUE, "0")):
        y = labels[title][1]
        shaft = [v for path, v in lines if len(v) == 2 and path.element.get("stroke") == color
                 and same(v[0][0], x) and same(v[0][1], y) and same(v[1][1], y) and v[1][0] > x]
        heads = [v for path, v in lines if len(v) == 3 and path.element.get("fill") == color
                 and same(v[0][1], y) and same(v[1][0], v[2][0])
                 and min(v[1][1], v[2][1]) < y < max(v[1][1], v[2][1])]
        if len(shaft) != 1 or len(heads) != 1 or not (heads[0][0][0] > shaft[0][1][0]
                                                     and same(heads[0][1][0], shaft[0][1][0])):
            report(f"{title} ray must start at the {tick} tick and point right")
        ends = [m for m in circles if same(m.xy()[0], x) and same(m.xy()[1], y)]
        if (len(ends) != 2 or ends[0].element.get("fill") != WHITE
                or ends[1].element.get("stroke") != color or ends[1].element.get("fill") != "none"
                or ends[0].radius() != ends[1].radius()):
            report(f"{title} ray requires an open endpoint at the {tick} tick")

    for name in ("Continuation", "Removable singularity at one"):
        x, y = labels[name]
        dots = [m for m in circles if same(m.xy()[1], y) and m.element.get("fill") == AMBER]
        if len(dots) != 1 or (not same(dots[0].xy()[0], one) if name == "Continuation" else dots[0].xy()[0] >= x):
            report(f"{name} requires its amber removable-singularity marker")
    for title in ("Continuation", "Hypothetical point with ½ < Re ρ < 1"):
        x, y = labels[title]
        diamonds = [v for path, v in lines if len(v) == 4 and path.element.get("fill") == INK
                    and path.element.get("d", "").endswith("Z") and same(v[1][1], y) and same(v[3][1], y)
                    and same(v[0][0], v[2][0]) and same(v[0][0], (v[1][0] + v[3][0])/2)
                    and v[0][1] < y < v[2][1] and v[3][0] < v[0][0] < v[1][0]]
        if len(diamonds) != 1 or not (half < diamonds[0][0][0] < one if title == "Continuation"
                                      else diamonds[0][0][0] < x):
            report(f"{title} hypothetical diamond must {'lie strictly between ½ and 1' if title == 'Continuation' else 'mark the hypothetical annotation'}")


def axis(ticks, report, name):
    """An affine map from labeled data values to observed SVG tick coordinates."""
    value, pixel = ticks[0]
    scale = (ticks[-1][1] - pixel)/(ticks[-1][0] - value)
    if scale == 0 or any(not same(p, pixel + scale*(v - value)) for v, p in ticks):
        report(f"{name} tick strokes do not define a consistent affine scale")
        return None
    return lambda v: pixel + scale*(v - value)


def plot_axes(texts, lines, boundary, lower, report):
    panel = "lower" if lower else "upper"
    texts = [(m, label) for m, label in texts if (m.xy()[1] > boundary) == lower]
    ordinates = (("0", 0), ("−⅛", -1/8), ("−¼", -1/4)) if lower else (
        ("0", 0), ("¼", 1/4), ("½", 1/2), ("¾", 3/4))
    x_ticks, y_ticks = [], []
    for dimension, labels, selected in (
        ("horizontal", [(str(n), n) for n in range(1, 7)], x_ticks),
        ("vertical", ordinates, y_ticks),
    ):
        for label, value in labels:
            anchor = "middle" if dimension == "horizontal" else "end"
            centers = [m.xy() for m, text in texts if text == label and m.element.get("text-anchor") == anchor]
            if len(centers) != 1:
                report(f"{panel} {dimension} axis needs the exact tick label {label!r}")
                continue
            x, y = centers[0]
            if dimension == "horizontal":
                strokes = [(a, b) for a, b in lines if same(a[0], x) and same(b[0], x)
                           and 0 < y - max(a[1], b[1]) < 30 and abs(a[1] - b[1]) < 15]
                index = 0
            else:
                strokes = [(a, b) for a, b in lines if same(a[1], y) and same(b[1], y)
                           and 0 < min(a[0], b[0]) - x < 20 and abs(a[0] - b[0]) < 15]
                index = 1
            if len(strokes) != 1:
                report(f"{panel} {dimension} tick {label!r} lacks its aligned stroke")
            else:
                selected.append((value, strokes[0][0][index]))
    if len(x_ticks) != 6 or len(y_ticks) != len(ordinates):
        return None
    x_axis = axis(x_ticks, report, f"{panel} horizontal")
    y_axis = axis(y_ticks, report, f"{panel} vertical")
    if x_axis and y_axis:
        if x_axis(1) >= x_axis(6) or y_axis(0) <= y_axis(1):
            report(f"{panel} plot axes must increase rightward and upward")
            return None
        return x_axis, y_axis
    return None


def cutoff(z, t):
    return max(1/t - 1/z, 0)


# Curve order also determines which integer marker is painted on top at common zeros.
SERIES = (
    ("K₄", BLUE, WHITE, 8, "none", lambda t: cutoff(4, t)),
    ("K₂", TEAL, TEAL, 3.8, "16 8", lambda t: cutoff(2, t)),
    ("K₂−K₄", AMBER, AMBER, 4.5, "none", lambda t: cutoff(2, t) - cutoff(4, t)),
)


def marker_pairs(paths):
    circles = [path for path in paths if path.radius() is not None]
    pairs = list(zip(circles[::2], circles[1::2]))
    if len(circles) != 2*len(pairs):
        return []
    return pairs


def check_marker(pair, color, fill, radius):
    painted, border = pair
    return (painted.element.get("fill") == fill and border.element.get("fill") == "none"
            and border.element.get("stroke") == color and same(painted.radius(), radius)
            and same(border.radius(), radius) and painted.xy() == border.xy()
            and same(abs(painted.transform[0]), 1) and same(abs(painted.transform[3]), 1)
            and same(painted.transform[1], 0) and same(painted.transform[2], 0)
            and painted.transform == border.transform)


def check_kernel(texts, paths, report):
    headings = {label: mark.xy() for mark, label in texts}
    if "Difference K_2(t) − K_4(t)" not in headings:
        return
    boundary = headings["Difference K_2(t) − K_4(t)"][1]
    shapes = [(path, path.vertices()) for path in paths]
    strokes = [points for path, points in shapes if not path.clip and len(points) == 2]
    axes = [plot_axes(texts, strokes, boundary, lower, report) for lower in (False, True)]
    if all(axes) and any(not same(axes[0][0](n), axes[1][0](n)) for n in range(1, 7)):
        report("upper and lower panels must share the same horizontal scale")
    clips = list(dict.fromkeys(path.clip for path in paths if path.clip))
    if len(clips) != 2:
        report("expected two clipped panels for data curves and integer markers")
        return
    for clip, panel_series, panel_axes in zip(clips, (SERIES[:2], SERIES[2:]), axes):
        curves = [(path, points) for path, points in shapes if path.clip == clip and len(points) > 2]
        markers = marker_pairs([path for path in paths if path.clip == clip])
        if len(curves) != len(panel_series):
            report(f"{panel_series[0][0]} panel curve count: expected {len(panel_series)}, found {len(curves)}")
        if len(markers) != 6*len(panel_series):
            report(f"{panel_series[0][0]} panel integer marker count: expected {6*len(panel_series)}, found {len(markers)}")
        for i, ((name, color, fill, radius, dash, fn), (path, points)) in enumerate(zip(panel_series, curves)):
            if (path.element.get("stroke"), path.element.get("stroke-dasharray")) != (color, dash):
                report(f"{name} curve needs its expected solid/dashed encoding")
            if len(points) != 161:
                report(f"{name} curve needs all 161 vertices including its breakpoints")
            elif panel_axes:
                x_axis, y_axis = panel_axes
                for index, (x, y) in enumerate(points):
                    t = 1 + index/32
                    if not (same(x, x_axis(t)) and same(y, y_axis(fn(t)))):
                        report(f"{name} curve vertex t={t:g} differs from the kernel value {fn(t):.8g}")
            if len(markers) != 6*len(panel_series):
                continue
            for n, pair in enumerate(markers[i*6:(i+1)*6], 1):
                if not check_marker(pair, color, fill, radius):
                    report(f"{name} integer marker {n} has the wrong filled/open encoding")
                if panel_axes:
                    x, y = pair[0].xy()
                    if not (same(x, x_axis(n)) and same(y, y_axis(fn(n)))):
                        report(f"{name} integer marker {n} differs from the kernel value {fn(n):.8g}")

    legend = ("K_2 (z = x = 2)", "K_4 (z = x₁ = 4)")
    if any(label not in headings for label in legend):
        return
    left = 0
    for label, (name, color, fill, radius, dash, _) in zip(legend, reversed(SERIES[:2])):
        right, y = headings[label]
        swatches = [(m, v) for m, v in shapes if not m.clip and len(v) == 2
                    and same(v[0][1], y) and same(v[1][1], y) and left < v[0][0] < v[1][0] < right]
        markers = marker_pairs([m for m in paths if not m.clip and same(m.xy()[1], y) and left < m.xy()[0] < right])
        if (len(swatches) != 1 or len(markers) != 1 or not check_marker(markers[0], color, fill, radius)
                or (swatches[0][0].element.get("stroke"), swatches[0][0].element.get("stroke-dasharray")) != (color, dash)
                or not same(markers[0][0].xy()[0], (swatches[0][1][0][0] + swatches[0][1][1][0])/2)):
            report(f"{name} legend swatch must match its curve and integer marker encoding")
        left = right


def check_wave3(key, svg, caption, desc, svg_label, span_shift, report):
    check_prose(caption, CAPTION[key], "caption", report)
    check_prose(desc, DESCRIPTION[key], "description", report)
    try:
        marks = list(visible_marks(svg))
        texts = [(mark, svg_label(mark.element)) for mark in marks if mark.element.tag == SVG + "text"]
        paths = [mark for mark in marks if mark.element.tag == SVG + "path"]
        read_labels(key, texts, span_shift, report)
        if key == "prime-remainders":
            check_rays(texts, paths, report)
        elif key == "cutoff-kernel":
            check_kernel(texts, paths, report)
    except ValueError as exc:
        report(f"malformed painted SVG geometry: {exc}")
