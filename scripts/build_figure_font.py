"""Build the embedded figure face "GRH Figure Sans" and its Lean metrics.

Sources (system packages, pinned by SHA-256 in fonts/SOURCES.json):
  * Liberation Sans 2.x Regular/Bold (SIL OFL 1.1; Reserved Font Names
    "Liberation", "Arimo", "Tinos", "Cousine") - primary face, the one the
    existing figures were laid out with.
  * DejaVu Sans / Bold (Bitstream Vera licence; derivatives must not be named
    "Bitstream" or "Vera") - symbols Liberation lacks (arrows, ⋯, ∣, ∗, ⌈⌉,
    most sub/superscripts, double-struck letters).
  * Noto Sans Math Regular (SIL OFL 1.1, no reserved names) - mathematical
    alphanumerics such as 𝒪.

Every code point of the repertoire is served by exactly one face per weight.
The faces are subset (no hinting, no kerning so advances add exactly), renamed,
and written as WOFF2 with one @font-face rule each under a single family name,
restricted by unicode-range. The same advance widths (in em) are written to
GRHBlueprint/Diagrams/FigureFont.lean so Lean and the browser agree.

Usage: python3 scripts/build_figure_font.py [--scan SITE]
  SITE defaults to _out/site/html-multi. Scan its figure text and cut-off
  presets so both the page and the standalone images retain their glyphs.
Needs fontTools with brotli (pip install 'fonttools[woff]'). Writes
GRHBlueprint/Diagrams/fonts/, GRHBlueprint/Diagrams/FigureFont.lean and
GRHBlueprint/Diagrams/GlyphBounds.lean (vertical ink bounds, measured on the shipped subsets).
"""
import argparse, base64, hashlib, html, io, json, pathlib, re, sys
from fontTools.ttLib import TTFont
from fontTools.pens.boundsPen import BoundsPen
from fontTools import subset

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "GRHBlueprint" / "Diagrams" / "fonts"
LEAN = ROOT / "GRHBlueprint" / "Diagrams" / "FigureFont.lean"
BOUNDS = ROOT / "GRHBlueprint" / "Diagrams" / "GlyphBounds.lean"
FAMILY = "GRH Figure Sans"

SOURCES = {
    "liberation": {"regular": "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
                   "bold": "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
                   "license": "/usr/share/doc/fonts-liberation/copyright", "tag": "Main"},
    "dejavu": {"regular": "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
               "bold": "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
               "license": "/usr/share/doc/fonts-dejavu-core/copyright", "tag": "Symbols"},
    "notomath": {"regular": "/usr/share/fonts/truetype/noto/NotoSansMath-Regular.ttf",
                 "bold": "/usr/share/fonts/truetype/noto/NotoSansMath-Regular.ttf",
                 "license": "/usr/share/doc/fonts-noto-core/copyright", "tag": "Math"},
}
ORDER = ["liberation", "dejavu", "notomath"]

# Liberation's arrows are small and light next to its letters (⇔ especially), while the arrows it
# lacks would come from DejaVu at full size. Serve every arrow from DejaVu so they match.
def prefer_dejavu(c):
    cp = ord(c)
    return 0x2190 <= cp <= 0x21FF or 0x27F0 <= cp <= 0x27FF

def rng(a, b): return [chr(c) for c in range(ord(a), ord(b) + 1)]

REPERTOIRE = set(
    rng(" ", "~")
    + list("ÀÁÂÄÅÇÈÉÊËÍÎÏÑÓÔÖØÚÜßàáâäåçèéêëíîïñóôöøúüĳ")
    + [c for c in rng("Α", "Ω") if c != "\u03a2"] + rng("α", "ω") + list("ϑϕϵϰϱϖ")
    + list("–—‘’“”…·×÷±°′″‖§†")
    + list("−∓≤≥≠≈≡∼≃≅≪≫∝")
    + list("→←↔⇒⇐⇔↦↑↓⟶⟹")
    + list("∈∉∋⊂⊆⊃⊇∪∩∖∅∀∃¬∧∨")
    + list("∑∏∫∮∞∂∇√∗∘∙⋅⋯⋮∣∤∥⊕⊗⊥")
    + list("⌈⌉⌊⌋⟨⟩")
    + list("ℓℂℕℚℝℤℙ𝒪𝔪𝔭")
    + list("⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱ")
    + list("₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₒₓₕₖₗₘₙₚₛₜᵢⱼᵥᵛ")
    + list("¼½¾⅓⅔⅛Ỹ")
)

def sha(path): return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()

def scan(out_dir):
    """Characters in SVG <text> content of every lab page."""
    chars = set()
    for f in pathlib.Path(out_dir).rglob("*.html"):
        for m in re.finditer(r"<text\b[^>]*>(.*?)</text>", f.read_text(), re.S):
            chars |= set(html.unescape(re.sub(r"<[^>]+>", "", m.group(1))))
    return chars - {"\n"}

def assign(fonts, chars):
    """code point -> source per weight; first source that has the glyph wins."""
    plan, missing = {}, {}
    for weight in ("regular", "bold"):
        plan[weight] = {}
        for c in sorted(chars):
            order = ["dejavu"] + [o for o in ORDER if o != "dejavu"] if prefer_dejavu(c) else ORDER
            for src in order:
                if ord(c) in fonts[src][weight].getBestCmap():
                    plan[weight].setdefault(src, set()).add(c); break
            else:
                missing.setdefault(weight, set()).add(c)
    return plan, missing

def ranges(chars):
    cps = sorted(ord(c) for c in chars); out = []; start = prev = cps[0]
    for cp in cps[1:]:
        if cp == prev + 1: prev = cp; continue
        out.append((start, prev)); start = prev = cp
    out.append((start, prev))
    return ", ".join(f"U+{a:04X}" if a == b else f"U+{a:04X}-{b:04X}" for a, b in out)

def rename(font, style):
    full = f"{FAMILY} {style}".replace(" Regular", "") if style != "Regular" else FAMILY
    ps = (FAMILY.replace(" ", "") + "-" + style.replace(" ", ""))
    name = font["name"]
    for rec in list(name.names):
        if rec.nameID in (1, 2, 3, 4, 6, 16, 17, 21, 22):
            name.removeNames(nameID=rec.nameID)
    for nid, val in {1: FAMILY, 2: style, 3: f"{ps};subset", 4: full, 6: ps}.items():
        name.setName(val, nid, 3, 1, 0x409)

def build_subset(path, chars, style):
    opts = subset.Options()
    opts.flavor = "woff2"; opts.hinting = False; opts.layout_features = []
    opts.name_IDs = ["*"]; opts.name_languages = ["*"]; opts.notdef_outline = True
    opts.drop_tables += ["kern", "GPOS", "GSUB", "DSIG"]
    font = subset.load_font(path, opts)
    sub = subset.Subsetter(opts); sub.populate(unicodes=[ord(c) for c in chars]); sub.subset(font)
    # The subsetter keeps every code point that maps to a kept glyph (DejaVu shares some glyphs
    # between operators); keep exactly the requested ones so the cmap equals the Lean table.
    wanted = {ord(c) for c in chars}
    for table in font["cmap"].tables:
        table.cmap = {cp: g for cp, g in table.cmap.items() if cp in wanted}
    rename(font, style)
    buf = io.BytesIO(); font.flavor = "woff2"; font.save(buf)
    return buf.getvalue()

def advances(font, chars):
    upm = font["head"].unitsPerEm; cmap = font.getBestCmap(); hmtx = font["hmtx"]
    return {c: hmtx[cmap[ord(c)]][0] / upm for c in chars}

def vmetrics(font):
    upm = font["head"].unitsPerEm; hhea = font["hhea"]
    return hhea.ascent / upm, -hhea.descent / upm

def ink_bounds(data, chars):
    """Vertical ink bounds (yMin, yMax in em, y up) of each character in a shipped WOFF2 subset.
    Blank glyphs (spaces) have no bounds and are left out."""
    font = TTFont(io.BytesIO(data)); upm = font["head"].unitsPerEm
    glyphs = font.getGlyphSet(); cmap = font.getBestCmap(); out = {}
    for c in chars:
        pen = BoundsPen(glyphs); glyphs[cmap[ord(c)]].draw(pen)
        if pen.bounds:
            out[c] = (pen.bounds[1] / upm, pen.bounds[3] / upm)
    return out

def bounds_lean(ink):
    def table(name):
        rows = ",\n    ".join(f"({ord(c)}, {lo:.5f}, {hi:.5f})"
                              for c, (lo, hi) in sorted(ink[name].items(), key=lambda kv: ord(kv[0])))
        return f"def {name} : Array (Nat × Float × Float) := #[\n    {rows}]\n"
    return (
        "/-! Vertical ink bounds of the embedded figure face. Generated by\n"
        "scripts/build_figure_font.py from the same WOFF2 subsets as `FigureFont`; do not edit.\n"
        "Bounds are (yMin, yMax) in em with y up from the alphabetic baseline. Blank glyphs are absent. -/\n\n"
        "namespace GRHBlueprint.Diagrams.GlyphBounds\n\n"
        "/-- Regular ink bounds, sorted by code point. -/\n" + table("regular") + "\n"
        "/-- Bold ink bounds, sorted by code point. -/\n" + table("bold") + "\n"
        "private def lookup (table : Array (Nat × Float × Float)) (c : Char) : Option (Float × Float) := Id.run do\n"
        "  let key := c.toNat\n  let mut lo := 0\n  let mut hi := table.size\n"
        "  while lo < hi do\n    let mid := (lo + hi) / 2\n    let (k, a, b) := table[mid]!\n"
        "    if k == key then return some (a, b)\n    if k < key then lo := mid + 1 else hi := mid\n  return none\n\n"
        "/-- Ink extent of a run in em: (lowest yMin, highest yMax), or (0, 0) if it draws nothing. -/\n"
        "def ink (bold : Bool) (s : String) : Float × Float :=\n"
        "  let table := if bold then GlyphBounds.bold else regular\n"
        "  s.foldl (fun (acc : Option (Float × Float)) c => match lookup table c, acc with\n"
        "    | none, acc => acc\n    | some (a, b), none => some (a, b)\n"
        "    | some (a, b), some (lo, hi) => some (min lo a, max hi b)) none |>.getD (0, 0)\n\n"
        "end GRHBlueprint.Diagrams.GlyphBounds\n")

def lean_table(name, table):
    rows = ",\n    ".join(f"({ord(c)}, {w:.6f})" for c, w in sorted(table.items(), key=lambda kv: ord(kv[0])))
    return f"def {name} : Array (Nat × Float) := #[\n    {rows}]\n"

def preset_css(fonts, chars):
    """@font-face rules with data URIs for the standalone preset SVGs."""
    if not chars: return ""
    plan, _ = assign(fonts, chars); rules = []
    for weight, num in (("regular", 400), ("bold", 700)):
        for src, cs in plan[weight].items():
            tag = SOURCES[src]["tag"]; style = f"{tag} {'Bold' if weight == 'bold' else 'Regular'}"
            data = base64.b64encode(build_subset(SOURCES[src][weight], cs, style)).decode()
            rules.append(f"@font-face{{font-family:\\\"{FAMILY}\\\";src:url(data:font/woff2;base64,{data}) "
                         f"format(\\\"woff2\\\");font-weight:{num};unicode-range:{ranges(cs)}}}")
    return "".join(rules)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scan", type=pathlib.Path, default=ROOT / "_out/site/html-multi")
    args = ap.parse_args()
    preset_files = sorted((args.scan / "-verso-data/cutoff").glob("preset-*.svg"))
    if not preset_files:
        ap.error(f"no rendered cut-off presets under {args.scan}; build the site first")
    chars = set(REPERTOIRE)
    used = scan(args.scan)
    chars |= used
    fonts = {s: {w: TTFont(SOURCES[s][w]) for w in ("regular", "bold")} for s in ORDER}
    plan, missing = assign(fonts, chars)
    if missing:
        print("not covered by any source:", {w: "".join(sorted(m)) for w, m in missing.items()})
        bad = used & set().union(*missing.values())
        if bad: sys.exit(f"used characters without a glyph: {''.join(sorted(bad))}")
    OUT.mkdir(parents=True, exist_ok=True)
    for old in OUT.glob("*.woff2"): old.unlink()
    faces, adv, meta = [], {"regular": {}, "bold": {}}, {}
    ink = {"regular": {}, "bold": {}}
    for weight, num in (("regular", 400), ("bold", 700)):
        for src, cs in plan[weight].items():
            tag = SOURCES[src]["tag"]; style = f"{tag} {'Bold' if weight == 'bold' else 'Regular'}"
            data = build_subset(SOURCES[src][weight], cs, style)
            fname = f"grh-figure-sans-{tag.lower()}-{weight}.woff2"
            (OUT / fname).write_bytes(data)
            adv[weight].update(advances(fonts[src][weight], cs))
            ink[weight].update(ink_bounds(data, cs))
            meta[fname] = {"source": pathlib.Path(SOURCES[src][weight]).name, "sha256": sha(SOURCES[src][weight]),
                           "glyphs": len(cs), "bytes": len(data), "vmetrics": vmetrics(fonts[src][weight])}
            faces.append((fname, num, ranges(cs)))
    licenses = OUT / "LICENSES"; licenses.mkdir(exist_ok=True)
    for src in ORDER:
        (licenses / f"{src}.txt").write_text(pathlib.Path(SOURCES[src]["license"]).read_text())
    (OUT / "README.txt").write_text(
        f"{FAMILY}: subsets of Liberation Sans (SIL OFL 1.1), DejaVu Sans (Bitstream Vera licence)\n"
        "and Noto Sans Math (SIL OFL 1.1), renamed as their licences require (no Reserved Font\n"
        "Names, no 'Bitstream'/'Vera'). Subsets remain under their source licences; see LICENSES/.\n"
        "Generated by scripts/build_figure_font.py from the Debian\n"
        "packages fonts-liberation, fonts-dejavu-core and fonts-noto-core; SOURCES.json pins each\n"
        "source file by SHA-256. face.css holds the @font-face rules the figure block inlines.\n")
    (OUT / "SOURCES.json").write_text(json.dumps(meta, indent=1))
    def face_css(prefix):
        return "\n".join(
            "@font-face {\n"
            f"  font-family: \"{FAMILY}\";\n  src: url(\"{prefix}{f}\") format(\"woff2\");\n"
            f"  font-weight: {w};\n  font-style: normal;\n  font-display: block;\n"
            f"  unicode-range: {r};\n}}" for f, w, r in faces)
    (OUT / "face.css").write_text(face_css("-verso-data/fonts/") + "\n")
    lib = fonts["liberation"]["regular"]; asc, desc = vmetrics(lib)
    preset_chars = set()
    for f in preset_files:
        for m in re.finditer(r"<text\b[^>]*>(.*?)</text>", f.read_text(), re.S):
            preset_chars |= set(html.unescape(re.sub(r"<[^>]+>", "", m.group(1))))
    preset_chars = (preset_chars | set("0123456789.")) - {"\n"} if preset_chars else set()
    pcss = preset_css(fonts, preset_chars)
    import hashlib
    digest = hashlib.sha256()
    for f in sorted([*OUT.glob("*.woff2"), OUT / "face.css", OUT / "README.txt", *licenses.glob("*.txt")]):
        digest.update(f.name.encode() + b"\0" + f.read_bytes())
    LEAN.write_text(
        "/-! Metrics of the embedded figure face. Generated by scripts/build_figure_font.py;\n"
        "do not edit. Advances are in em, without kerning, for the subset the page loads. -/\n\n"
        "namespace GRHBlueprint.Diagrams.FigureFont\n\n"
        "/-- SHA-256 of the bundled font files. `Diagrams.lean` embeds those files with\n"
        "`include_bin_dir`, which Lake does not track; it imports this module, so any change to the\n"
        "bytes changes this value and rebuilds the embedding. -/\n"
        f"def buildId : String := \"{digest.hexdigest()}\"\n\n"
        f"/-- The family every figure label requests; system faces follow only as a last resort. -/\n"
        f"def family : String := \"{FAMILY}, Liberation Sans, Arial, DejaVu Sans, sans-serif\"\n\n"
        f"/-- Ascent and descent of the primary face, in em. -/\n"
        f"def ascent : Float := {asc:.6f}\n\ndef descent : Float := {desc:.6f}\n\n"
        "/-- Regular advances, sorted by code point. -/\n" + lean_table("regular", adv["regular"]) + "\n"
        "/-- Bold advances, sorted by code point. -/\n" + lean_table("bold", adv["bold"]) + "\n"
        "private def lookup (table : Array (Nat × Float)) (c : Char) : Option Float := Id.run do\n"
        "  let key := c.toNat\n  let mut lo := 0\n  let mut hi := table.size\n"
        "  while lo < hi do\n    let mid := (lo + hi) / 2\n    let (k, w) := table[mid]!\n"
        "    if k == key then return some w\n    if k < key then lo := mid + 1 else hi := mid\n  return none\n\n"
        "/-- The advance of one character in em, if the embedded face covers it. -/\n"
        "def advance? (bold : Bool) (c : Char) : Option Float :=\n  lookup (if bold then FigureFont.bold else regular) c\n\n"
        "/-- Whether the embedded face has a glyph for this character in this weight. -/\n"
        "def covers (bold : Bool) (c : Char) : Bool := (advance? bold c).isSome\n\n"
        "/-- Width of a single-style run in user units at the given font size. Uncovered characters\n"
        "count as 0.6 em; the glyph audit rejects them before publication. -/\n"
        "def width (size : Float) (bold : Bool) (s : String) : Float :=\n"
        "  size * s.foldl (fun acc c => acc + (advance? bold c).getD 0.6) 0\n\n"
        "/-- `@font-face` rules with data URIs for standalone SVGs loaded through `<img>`, covering the\n"
        "characters of the cut-off presets plus digits. -/\n"
        f"def presetFaceCss : String := \"{pcss}\"\n\n"
        "end GRHBlueprint.Diagrams.FigureFont\n")
    BOUNDS.write_text(bounds_lean(ink))
    total = sum(m["bytes"] for m in meta.values())
    print(f"{len(chars)} code points ({len(used)} used by figures); {len(faces)} faces, {total} bytes WOFF2")
    for f, m in meta.items(): print(f"  {f}: {m['glyphs']} glyphs, {m['bytes']} bytes")
    print(f"preset faces: {len(preset_chars)} characters, {len(pcss)} bytes of CSS per preset SVG")

if __name__ == "__main__":
    main()
