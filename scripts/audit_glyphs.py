#!/usr/bin/env python3
"""Audit figure text against the embedded figure face.

Usage: audit_glyphs.py [SITE_DIR] [--font-lean PATH] [--fonts DIR]
(SITE_DIR defaults to _out/site/html-multi.)

Checks, for every HTML page and every SVG under SITE_DIR:
  1. each <text> element names "GRH Figure Sans" first in font-family;
  2. each character it draws has an advance in FigureFont.lean for its weight
     (regular, or bold for font-weight bold/≥600), i.e. the bundled subset has it;
  3. each standalone SVG that carries its own @font-face covers its characters
     with the unicode-range of those rules (an <img> SVG cannot use page fonts);
  4. the bundled WOFF2 files and their licence notices are present, and, if
     fontTools is importable, each weight's combined cmap equals the Lean table.
Exits non-zero on any failure. Standard library only, except the optional (4b).
"""
import argparse, html, pathlib, re, sys

FAMILY = "GRH Figure Sans"
HERE = pathlib.Path(__file__).resolve().parent
TEXT = re.compile(r"<text\b([^>]*)>(.*?)</text>", re.S)
TSPAN = re.compile(r"<tspan\b([^>]*)>(.*?)</tspan>", re.S)

def lean_tables(path):
    src = pathlib.Path(path).read_text()
    out = {}
    for name in ("regular", "bold"):
        m = re.search(rf"def {name} : Array \(Nat × Float\) := #\[(.*?)\]", src, re.S)
        if not m: sys.exit(f"{path}: no {name} table")
        out[name] = {int(k) for k, _ in re.findall(r"\((\d+), ([0-9.]+)\)", m.group(1))}
    return out

def attr(attrs, name):
    m = re.search(rf'\b{name}="([^"]*)"', attrs)
    return m.group(1) if m else None

def is_bold(attrs, inherited=False):
    w = attr(attrs, "font-weight")
    if w is None: return inherited
    return w == "bold" or (w.isdigit() and int(w) >= 600)

def runs(markup):
    """(family, bold, text) for every text node, honouring tspan font-weight overrides."""
    for attrs, body in TEXT.findall(markup):
        family, bold = attr(attrs, "font-family") or "", is_bold(attrs)
        rest = TSPAN.sub("", body)
        yield family, bold, html.unescape(re.sub(r"<[^>]+>", "", rest))
        for tattrs, tbody in TSPAN.findall(body):
            yield attr(tattrs, "font-family") or family, is_bold(tattrs, bold), html.unescape(re.sub(r"<[^>]+>", "", tbody))

def ranges_of(css):
    cps = set()
    for r in re.findall(r"unicode-range:\s*([^;}]+)", css):
        for part in r.split(","):
            part = part.strip()[2:]
            a, _, b = part.partition("-")
            cps |= set(range(int(a, 16), int(b or a, 16) + 1))
    return cps

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("site", nargs="?", default="_out/site/html-multi")
    ap.add_argument("--font-lean", default=str(HERE.parent / "GRHBlueprint/Diagrams/FigureFont.lean"))
    ap.add_argument("--fonts", default=None, help="directory with the bundled WOFF2 (default SITE/-verso-data/fonts)")
    args = ap.parse_args()
    site = pathlib.Path(args.site)
    tables = lean_tables(args.font_lean)
    errors, texts, files = [], 0, 0
    for f in sorted(list(site.rglob("*.html")) + list(site.rglob("*.svg"))):
        markup = f.read_text(errors="replace")
        if "<text" not in markup: continue
        files += 1
        own = ranges_of(markup) if f.suffix == ".svg" and "@font-face" in markup else None
        if f.suffix == ".svg" and own is None:
            errors.append(f"{f}: standalone SVG with text but no embedded @font-face")
        for family, bold, s in runs(markup):
            texts += 1
            if family.partition(",")[0].strip().strip("\"'") != FAMILY:
                errors.append(f"{f}: text not set in {FAMILY}: {family!r} {s[:40]!r}"); continue
            table = tables["bold" if bold else "regular"]
            for c in set(s) - {"\n", "\t"}:
                if ord(c) not in table:
                    errors.append(f"{f}: {c!r} U+{ord(c):04X} ({'bold' if bold else 'regular'}) not in the figure face")
                if own is not None and not c.isspace() and ord(c) not in own:
                    errors.append(f"{f}: {c!r} U+{ord(c):04X} not covered by the SVG's embedded faces")
    fonts = pathlib.Path(args.fonts) if args.fonts else site / "-verso-data" / "fonts"
    woff2 = sorted(fonts.glob("*.woff2"))
    for face in ("main", "symbols", "math"):
        for weight in ("regular", "bold"):
            expected = fonts / f"grh-figure-sans-{face}-{weight}.woff2"
            if not expected.is_file():
                errors.append(f"{expected}: bundled WOFF2 missing")
    for source in ("liberation", "dejavu", "notomath"):
        notice = fonts / "LICENSES" / f"{source}.txt"
        if not notice.is_file() or not notice.read_bytes().strip():
            errors.append(f"{notice}: licence notice missing or empty")
    try:
        from fontTools.ttLib import TTFont
        got = {"regular": set(), "bold": set()}
        for w in woff2:
            got["bold" if "-bold" in w.name else "regular"] |= set(TTFont(w).getBestCmap())
        for weight in got:
            if got[weight] != tables[weight]:
                errors.append(f"{weight}: WOFF2 cmap and Lean table differ "
                              f"(+{len(got[weight] - tables[weight])} / -{len(tables[weight] - got[weight])})")
        cmap_note = "cmaps match the Lean tables" if got == tables else "cmap mismatch"
    except ImportError:
        cmap_note = "fontTools not available; cmap comparison skipped"
    for e in errors[:50]: print("FAIL", e)
    print(f"{files} files, {texts} text runs, {len(woff2)} faces; {cmap_note}; "
          f"{'FAILED with ' + str(len(errors)) + ' problems' if errors else 'all glyphs covered'}")
    sys.exit(1 if errors else 0)

if __name__ == "__main__":
    main()
