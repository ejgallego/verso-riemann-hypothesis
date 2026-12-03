"""Check the explorer's painted vertices and integer samples independently of Lean."""
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

from audit_wave3 import AMBER, BLUE, TEAL, WHITE, SVG, check_marker, marker_pairs, same, visible_marks


def verify(file, x, y):
    marks = list(visible_marks(ET.parse(file).getroot()))
    paths = [m for m in marks if m.element.tag == SVG + "path" and m.clip]
    lines = [p for p in paths if len(p.vertices()) > 2]
    dots = marker_pairs(paths)
    if len(lines) != 3 or len(dots) != 18:
        raise ValueError(f"{file}: expected three curves and eighteen integer samples")

    def expected(t, series):
        if series == 2:
            if t <= x:
                return 1/y - 1/x
            return 1/y - 1/t if t < y else 0
        z = (y, x)[series]
        return 1/t - 1/z if t < z else 0

    def position(t, w, lower):
        px = 94 + (t - 0.8) * 486 / 5.4
        if lower:
            return px, 670 + (0.04 - w) * 134 / 0.61
        return px, 272 + (0.9 - w) * 233 / 0.99

    def check_point(actual, t, i):
        want = position(t, expected(t, i), i == 2)
        if not all(same(v, w) for v, w in zip(actual, want)):
            raise ValueError(f"{file}: series {i}, t={t}: {actual} vs {want}")

    for i, (curve, color, fill, r) in enumerate(zip(lines, [BLUE, TEAL, AMBER],
                                                    [WHITE, TEAL, AMBER], [8, 3.8, 4.5])):
        points = curve.vertices()
        if len(points) != 161 or curve.element.get("stroke") != color:
            raise ValueError(f"{file}: unexpected series {i} path")
        for j, point in enumerate(points):
            check_point(point, 1 + j/32, i)
        for n, pair in enumerate(dots[6*i:6*i+6], 1):
            if not check_marker(pair, color, fill, r):
                raise ValueError(f"{file}: unexpected marker at {n}")
            check_point(pair[0].xy(), n, i)


if __name__ == "__main__":
    directory = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("_out/site/html-multi/-verso-data/cutoff")
    for x, y in [(2, 4), (2, 5), (3, 6)]:
        verify(directory / f"preset-{x}-{y}.svg", x, y)
    print("Verified 1,449 curve vertices and 54 integer samples across three presets.")
