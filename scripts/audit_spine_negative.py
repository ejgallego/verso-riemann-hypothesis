#!/usr/bin/env python3
"""Negative controls for scripts/audit_spine.py.

Each case mutates query answers, site files, Reader text, or catalog rows on
disposable copies. It passes when the audit exits nonzero and reports
the expected failure. The original copy must pass. Run from the repository
root after building the site.
"""

import argparse
import contextlib
import copy
import importlib.util
import io
import json
import re
import shutil
import sys
import tempfile
from collections import Counter
from pathlib import Path

AUDIT = Path(__file__).with_name("audit_spine.py")
UNPUBLISHED = "1a631494858d10e38468b0b238c9cc174f89f4ae"


def load_audit():
    spec = importlib.util.spec_from_file_location("audit_spine", AUDIT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


_answers = {}

def answer(*args):
    """Real `vbp query` answers from the pristine copy, cached."""
    if args not in _answers:
        _answers[args] = _reference.query(*args)
    return copy.deepcopy(_answers[args])


def run(name, expect=None, mutate=None, files=None, catalog_change=None, reader_change=None):
    """Run the audit on a fresh copy; `expect` is a regex one FAIL line must match."""
    site = WORK / "case"
    shutil.rmtree(site, ignore_errors=True)
    shutil.copytree(PRISTINE, site)
    if files:
        files(site / "html-multi")
    catalog = CATALOG
    if catalog_change:
        data = json.loads(CATALOG.read_text(encoding="utf-8"))
        catalog_change(data)
        catalog = WORK / "case_catalog.json"
        catalog.write_text(json.dumps(data), encoding="utf-8")
    audit = load_audit()
    if reader_change:
        audit.READER_ROOT = site / "Reader"
        shutil.copytree(_reference.READER_ROOT, audit.READER_ROOT)
        reader_change(audit.READER_ROOT)
    audit.query = lambda *args: (mutate or (lambda a, r: r))(args, answer(*args))
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        try:
            audit.main(["--site", str(site), "--catalog", str(catalog)])
            code = 0
        except SystemExit as exc:
            code = exc.code or 0
    fails = [line for line in out.getvalue().splitlines() if line.startswith("FAIL")]
    if expect is None:
        ok = code == 0 and not fails
        print(f"{'ok    ' if ok else 'BROKEN'} baseline passes: {fails[:2]}")
    else:
        hit = [line for line in fails if re.search(expect, line)]
        ok = code != 0 and bool(hit)
        print(f"{'caught' if ok else 'MISSED'} {name}: {(hit or fails or ['(no failure)'])[0][:150]}")
    return ok


def on(label, kind, change):
    def mutate(args, result):
        if args == (kind, label):
            change(result)
        return result
    return mutate


def assessment(result):
    return result["validation"]["details"]["assessment"]


def native(result, role):
    for ev in assessment(result)["evidence"]:
        obs = ((ev.get("observation") or {}).get("check") or {}).get("observation")
        if obs and ev["requirement"]["name"] == role:
            return ev, obs
    raise KeyError(role)


def realization(result, language, role="statement"):
    return next(r for r in assessment(result)["realizations"]
                if r["value"]["context"]["language"] == language and r["value"]["role"] == role)


def edit(path, old, new, count=1):
    text = path.read_text(encoding="utf-8")
    assert old in text, (path, old)
    path.write_text(text.replace(old, new, count), encoding="utf-8")


def redirect_use(result):
    links = {entry["label"]: entry for entry in result["uses"]}
    links["grh_half_plane"]["href"] = links["zeta_reflection"]["href"]


def swap_document(result):
    rh = answer("status", "public_rh")
    realization(result, "markdown")["value"]["documents"] = realization(rh, "markdown")["value"]["documents"]


def erase_reader_selection(result):
    selections = assessment(result)["reviewSelections"]
    selection = next(row for row in selections if row["judgment"] == "public_half_plane.astraReaderReview")
    selections.remove(selection)


def stale_reader_evidence(result):
    evidence = next(row for row in assessment(result)["evidence"]
                    if row["id"] == f"{result['label']}.astraReaderReview")
    evidence["suitability"] = {"matchesCurrentRequirement": False, "mismatch": "stale-content"}


def erase_reader_native_target(result):
    link = next(row["value"] for row in assessment(result)["translations"]
                if row["value"]["key"]["name"] == "public_half_plane.readerCorrespondence")
    link["target"].pop(0)


def restore_reader_explanation(result):
    explanation = result["explanations"][0]
    assert explanation["name"] == "verso.proof"
    result["explanations"].insert(0, explanation | {"name": "reader.statement"})


def redirect_comparison_address(html_dir):
    edit(html_dir / "Zeros-on-the-critical-line/index.html",
         'data-bp-popup-address="public_half_plane/halfPlaneProof"',
         'data-bp-popup-address="public_half_plane/public_half_plane.readerCorrespondence"')


def swap_comparison_cards(html_dir):
    page = html_dir / "Zeros-on-the-critical-line/index.html"
    text = page.read_text(encoding="utf-8")
    stanzas = []
    for label in ("public_dirichlet_zeros", "public_rh"):
        address = f'{label}/{label}.readerCorrespondence'
        match = re.search(
            rf'<button\b[^>]*data-bp-popup-address="{re.escape(address)}"[^>]*>[^<]*</button>'
            r'<template data-bp-popup-template>.*?</template>', text, re.S)
        assert match, address
        stanzas.append(match)
    first, second = stanzas
    assert first.end() <= second.start()
    page.write_text(text[:first.start()] + second[0] + text[first.end():second.start()] +
                    first[0] + text[second.end():], encoding="utf-8")


def edit_template(page, marker, change):
    text = page.read_text(encoding="utf-8")
    start = text.index(marker)
    end = text.index("</template>", start)
    window, changed = change(text[start:end])
    assert changed == 1
    page.write_text(text[:start] + window + text[end:], encoding="utf-8")


def edit_main_comparison(html_dir, change):
    edit_template(html_dir / "The-main-inequality/index.html",
                  'data-bp-popup-address="main_inequality/main_inequality.readerCorrespondence"', change)


def edit_main_menu(html_dir, change):
    edit_template(html_dir / "The-main-inequality/index.html", 'data-bp-view-switcher="main_inequality"', change)


def erase_rendered_review_note(html_dir):
    edit_main_comparison(html_dir, lambda text: re.subn(
        r'<q class="bp_evidence_note">.*?</q>', "", text, count=1, flags=re.S))


def redirect_lean_comparison_slot(html_dir):
    edit_main_comparison(html_dir, lambda text: re.subn(
        r'data-bp-preview-slot="Informal\.LeanCodePreview\.New\.star_inequality"',
        'data-bp-preview-slot="Informal.LeanCodePreview.New.Data.integral_forms_long"', text))


def restore_raw_markdown_comparison(html_dir):
    edit_main_comparison(html_dir, lambda text: re.subn(
        r'<div class="bp_comparison_preview" data-bp-preview-slot="main_inequality--statement"></div>',
        '<figure class="bp_comparison_document bp_comparison_document_prose"><figcaption>Lean docstring</figcaption>'
        '<pre data-bp-document-node="main_inequality" data-bp-document-slug="markdown.statement" '
        'data-bp-document-index="0"></pre></figure>', text))


def redirect_colength_comparison_markdown(html_dir):
    edit_template(html_dir / "Colength-and-heights/index.html",
                  'data-bp-popup-address="colength_of_det/colength_of_det.readerCorrespondence"',
                  lambda text: re.subn('data-bp-preview-slot="colength_of_det--statement"',
                                       'data-bp-preview-slot="colength_trans--statement"', text))


def unwrap_reader_comparison(html_dir):
    edit_main_comparison(html_dir, lambda text: re.subn(
        r'class="bp_comparison_document bp_comparison_document_prose"', 'class="bp_comparison_document"', text))


def alter_cached_lean_signature(html_dir):
    path = html_dir / "-verso-data/blueprint-html-cache.json"
    cache = json.loads(path.read_text(encoding="utf-8"))
    entry = next(row for row in cache["entries"] if row["key"] == "Informal.LeanCodePreview.New.star_inequality")
    entry["html"], changed = re.subn(r'>5</span></pre>', '>6</span></pre>', entry["html"])
    assert changed == 2
    path.write_text(json.dumps(cache), encoding="utf-8")


def edit_reader_projection(html_dir, change):
    path = html_dir / "-verso-data/blueprint-manifest.json"
    manifest = json.loads(path.read_text(encoding="utf-8"))
    node = next(row for row in manifest["nodes"] if row["label"] == "public_half_plane")
    change(node["realizations"])
    path.write_text(json.dumps(manifest), encoding="utf-8")


def change_checked_through(html_dir):
    def change(display):
        reader = next(row for row in display["realizations"] if row["slug"] == "reader.statement")
        reader["checkedThrough"] = ["halfPlaneProof"]
    edit_reader_projection(html_dir, change)


def turn_linked_view_into_direct_check(html_dir):
    def change(display):
        reader = next(row for row in display["views"] if row["language"] == "reader")
        reader.update(status="complete", through=[])
    edit_reader_projection(html_dir, change)


def erase_name_breaks(html_dir):
    edit_main_menu(html_dir, lambda text: re.subn(
        r'<code>New\.<wbr\s*/?>star_<wbr\s*/?>inequality</code>', '<code>New.star_inequality</code>', text))


def erase_reader_menu_mark(html_dir):
    edit_main_menu(html_dir, lambda text: re.subn(
        r'(data-bp-view-choice="reader"[^>]*data-bp-view-status-text=")reviewed against Lean',
        r'\1not assessed', text))


def delay_comparison_label_hydrator(html_dir):
    page = html_dir / "The-main-inequality/index.html"
    text = page.read_text(encoding="utf-8")
    labels = f'<script type="module" src="{_reference.COMPARISON_LABELS_MODULE}"></script>'
    runtime = f'<script type="module" src="{_reference.PAGE_RUNTIME_MODULE}"></script>'
    assert text.count(labels) == text.count(runtime) == 1
    page.write_text(text.replace(labels, "").replace(runtime, runtime + labels), encoding="utf-8")


def clip_linked_review_badge(html_dir):
    page = html_dir / "The-main-inequality/index.html"
    text = page.read_text(encoding="utf-8")
    selector = re.escape(_reference.LINKED_SEGMENT_STATUS)
    text, changed = re.subn(rf"({selector}\s*\{{[^}}]*?white-space:\s*)normal\b", r"\1nowrap", text)
    assert changed
    page.write_text(text, encoding="utf-8")


def mislabel_cached_structure_group(html_dir):
    path = html_dir / "-verso-data/blueprint-html-cache.json"
    cache = json.loads(path.read_text(encoding="utf-8"))
    structure = next(row for row in cache["entries"] if row["key"] == "Informal.LeanCodePreview.New.Data.IsChainDatum")
    structure["html"], changed = re.subn(
        r'(aria-labelledby="bp-external-decl-section-[^"]+003A)Fields"', r'\1Extends"', structure["html"])
    assert changed == 1
    path.write_text(json.dumps(cache), encoding="utf-8")


def stale_projected_reader_evidence(html_dir):
    def change(display):
        link = next(row for row in display["links"] if row["name"] == "public_half_plane.readerCorrespondence")
        evidence = link["claims"][0]["requirements"][0]["evidence"][0]
        evidence.update(current=False, mismatch="stale-content")
    edit_reader_projection(html_dir, change)


def alter_captured_markdown(html_dir):
    path = html_dir / "-verso-data/blueprint-manifest.json"
    manifest = json.loads(path.read_text(encoding="utf-8"))
    node = next(row for row in manifest["nodes"] if row["label"] == "public_half_plane")
    markdown = next(row for row in node["realizations"]["realizations"] if row["slug"] == "markdown.statement")
    document = markdown["documents"][0]
    assert "s = 1" in document["text"]
    document["text"] = document["text"].replace("s = 1", "s = 0", 1)
    path.write_text(json.dumps(manifest), encoding="utf-8")


def alter_chapter_body(html_dir):
    page = html_dir / "Zeros-on-the-critical-line/index.html"
    text = page.read_text(encoding="utf-8")
    anchor = text.index('id="--informal-preview-public_half_plane--statement"')
    body = text.index('<div class="bp_content', anchor)
    at = text.index("s = 1", body)
    page.write_text(text[:at] + "s = 0" + text[at + 5:], encoding="utf-8")


def alter_cached_body(html_dir):
    edit_cached_statement(html_dir, "public_half_plane", lambda body: body.replace("s = 1", "s = 0", 1))


def erase_cached_panel(html_dir):
    path = html_dir / "-verso-data/blueprint-html-cache.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    for entry in data["entries"]:
        if entry["key"] == "Informal.LeanCodePreview.LFunction_ne_zero_of_half_lt_re":
            entry["html"] = ""
    path.write_text(json.dumps(data), encoding="utf-8")


def swap_same_file_document(result):
    other = answer("status", "covolume_le")
    realization(result, "markdown")["value"]["documents"] = realization(other, "markdown")["value"]["documents"]


def drop_cached_list_item(html_dir):
    path = html_dir / "-verso-data/blueprint-html-cache.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    for entry in data["entries"]:
        if entry["key"] == "covolume_add_index_nonneg--statement":
            entry["html"] = re.sub(r"<li\b.*?</li>", "", entry["html"], count=1, flags=re.S)
    path.write_text(json.dumps(data), encoding="utf-8")


def edit_cached_statement(html_dir, label, change):
    path = html_dir / "-verso-data/blueprint-html-cache.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    for entry in data["entries"]:
        if entry["key"] == f"{label}--statement":
            new = change(entry["html"])
            assert new != entry["html"], label
            entry["html"] = new
    path.write_text(json.dumps(data), encoding="utf-8")


def list_items_to_paragraphs(html):
    """Flatten the list: each <li> becomes a <p>, keeping every word."""
    html = re.sub(r"</?ul\b[^>]*>", "", html)
    return re.sub(r"<(/?)li\b", r"<\1p", html)


def move_item_boundary(html):
    """Move the opening code span of item 2 to item 1, keeping count and text."""
    return re.sub(r";</p></li><li><p>(<code>[^<]+</code>,) ",
                  r"; \1</p></li><li><p>", html, count=1)


def flatten_chapter_list(html_dir):
    page = html_dir / "Twisted-lattices/index.html"
    text = page.read_text(encoding="utf-8")
    body = _reference.statement_body(text, "covolume_add_index_nonneg")
    assert body and "<li" in body
    page.write_text(text.replace(body, list_items_to_paragraphs(body), 1), encoding="utf-8")


def unpublished_links(html_dir):
    edit(html_dir / "Zeros-on-the-critical-line/index.html", _reference.PUBLISHED_REV, UNPUBLISHED)


def erase_graph_edge(html_dir):
    path = html_dir / "-verso-data/blueprint-manifest.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    data["graphs"][0]["edges"].pop()
    path.write_text(json.dumps(data), encoding="utf-8")


def move_group_member(html_dir):
    path = html_dir / "-verso-data/blueprint-manifest.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    groups = {group["label"]: group for group in data["groups"]}
    public = groups["public_conclusions"]["entries"]
    member = next(entry for entry in public if entry["label"] == "public_half_plane")
    public.remove(member)
    groups["analytic_reduction"]["entries"].append(member)
    path.write_text(json.dumps(data), encoding="utf-8")


def erase_group_view(html_dir):
    path = html_dir / "-verso-data/blueprint-manifest.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    views = data["graphs"][0]["variants"]
    count = len(views)
    data["graphs"][0]["variants"] = [v for v in views if v["key"] != "parent:second_moment"]
    assert len(data["graphs"][0]["variants"]) == count - 1
    path.write_text(json.dumps(data), encoding="utf-8")


def erase_overview_edge(html_dir):
    path = html_dir / "-verso-data/blueprint-manifest.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    graph = data["graphs"][0]
    overview = next(view for view in graph["variants"] if view["key"] == "group")
    dot = overview["dot"]
    edge = _reference.DOT_EDGE.search(dot)
    assert edge is not None
    overview["dot"] = dot[:edge.start()] + dot[dot.index("\n", edge.end()) + 1:]
    path.write_text(json.dumps(data), encoding="utf-8")

    page = html_dir / "Dependency-Graph/index.html"
    text = page.read_text(encoding="utf-8")
    payload = re.search(r'<script type="application/json" class="bp-graph-data">(.*?)</script>', text, re.S)
    assert payload is not None
    page.write_text(text[:payload.start(1)] + json.dumps(graph) + text[payload.end(1):], encoding="utf-8")


def misdirect_landing_reference(html_dir):
    page = html_dir / "index.html"
    text = page.read_text(encoding="utf-8")
    trigger = _reference.REFERENCE_TRIGGER.search(text)
    assert trigger is not None
    rendered = _reference.REFERENCE_LINK.match(text, trigger.end())
    assert rendered is not None
    href = _reference.html_attribute(rendered["attrs"], "href")
    assert href
    data = json.loads((html_dir / "-verso-data/blueprint-manifest.json").read_text(encoding="utf-8"))
    other = next(p["href"] for p in data["previews"]
                 if p["key"] in {"main_inequality--statement", "enough_forms--statement"} and p["href"] != href)
    changed = rendered[0].replace(f'href="{href}"', f'href="{other}"', 1)
    assert changed != rendered[0]
    page.write_text(text[:rendered.start()] + changed + text[rendered.end():], encoding="utf-8")


def swap_landing_references(html_dir):
    page = html_dir / "index.html"
    text = page.read_text(encoding="utf-8")
    first, second = list(_reference.REFERENCE_TRIGGER.finditer(text))[:2]
    assert (_reference.html_attribute(first[0], "data-bp-preview-header-label")
            != _reference.html_attribute(second[0], "data-bp-preview-header-label"))
    ends = []
    for trigger in (first, second):
        link = _reference.REFERENCE_LINK.match(text, trigger.end())
        assert link is not None and text.startswith("</span>", link.end())
        ends.append(link.end() + len("</span>"))
    first_end, second_end = ends
    changed = (text[:first.start()] + text[second.start():second_end] + text[first_end:second.start()]
               + text[first.start():first_end] + text[second_end:])
    page.write_text(changed, encoding="utf-8")


def swap_landing_chapters(html_dir):
    page = html_dir / "index.html"
    text = page.read_text(encoding="utf-8")
    toc = re.search(r'<ol class="section-toc">(.*?)</ol>', text, re.S)
    assert toc is not None
    chapters = json.loads(CATALOG.read_text(encoding="utf-8"))["chapters"]
    slugs = {chapters[chapter] for chapter in ("CriticalLine", "OneSidedBound")}
    links = [m for m in re.finditer(r'<a href="([^"]+)"[^>]*>.*?</a>', toc[1], re.S)
             if m[1].partition("/#")[0] in slugs]
    assert len(links) == 2
    first, second = links
    body = toc[1]
    changed = body[:first.start()] + second[0] + body[first.end():second.start()] + first[0] + body[second.end():]
    page.write_text(text[:toc.start(1)] + changed + text[toc.end(1):], encoding="utf-8")


def wrong_tau_source(html_dir):
    catalog = json.loads(CATALOG.read_text(encoding="utf-8"))
    height = catalog["nodes"]["height_le"]
    path = html_dir / catalog["chapters"][height["chapter"]] / "index.html"
    text = path.read_text(encoding="utf-8")
    (start,) = _reference.panels(text, height["decl"])
    panel = _reference.element_at(text, start)
    old = f"https://github.com/{_reference.TAUCETI_REPO}/blob/{_reference.TAUCETI_REV}/"
    new = f"https://github.com/{_reference.REPO}/blob/{_reference.PUBLISHED_REV}/"
    assert panel.count(old) == 1
    edit(path, panel, panel.replace(old, new))


def erase_proof_anchor(html_dir):
    edit(html_dir / "Integral-forms-are-long/index.html",
         'id="--informal-preview-long_forms--proof"',
         'id="--informal-preview-long_forms--proof-missing"')


def find_figure(document, key):
    matches = [match for match in _reference.FIGURE_MARKUP.finditer(document)
               if _reference.html_attribute(match["attrs"], "id") == f"grh-figure-{key}"]
    assert len(matches) == 1, (key, len(matches))
    return matches[0]


def edit_figure(path, key, change):
    document = path.read_text(encoding="utf-8")
    figure = find_figure(document, key)
    changed = change(figure[0])
    assert changed != figure[0], (path, key)
    path.write_text(document[:figure.start()] + changed + document[figure.end():], encoding="utf-8")


def edit_painted_label(figure, contains, change):
    # Leave <desc> and the caption intact. The audited value is the one drawn.
    label = next(match for match in re.finditer(r"<text\b[^>]*>.*?</text>", figure, re.S)
                 if contains in match[0])
    changed = change(label[0])
    assert changed != label[0], contains
    return figure[:label.start()] + changed + figure[label.end():]


def change_painted_label(figure, old, new):
    return edit_painted_label(figure, old, lambda label: label.replace(old, new, 1))


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new, 1)


def change_figure_prose(figure, tag, old, new):
    part = re.search(rf'<{tag}\b[^>]*>.*?</{tag}>', figure, re.S)
    assert part, tag
    return figure[:part.start()] + replace_once(part[0], old, new) + figure[part.end():]


def swap_figure_parts(figure, left, right, new_left, new_right):
    assert left.end() <= right.start()
    return (figure[:left.start()] + new_left + figure[left.end():right.start()]
            + new_right + figure[right.end():])


def swap_height_ratios(figure):
    rows = list(re.finditer(r'<text\b[^>]*>(<tspan>Z\((?:ξ|1\) / Z\(ξ)</tspan>.*?)</text>', figure, re.S))
    assert len(rows) == 2, rows
    forward, inverse = rows
    return swap_figure_parts(
        figure, forward, inverse, forward[0].replace(forward[1], inverse[1]),
        inverse[0].replace(inverse[1], forward[1]))


def flatten_adjoint(figure):
    return edit_painted_label(figure, "Z(ξ) = det(Θ",
        lambda label: re.sub(r'<tspan\b[^>]*baseline-shift="[^"]+"[^>]*>∗</tspan>',
                             "<tspan>^{∗}</tspan>", label, count=1))


def close_convergence_circle(figure):
    start = figure.index('transform="matrix(1,0,0,1,412,-94)"')
    end = figure.index("</g>", start)
    return (figure[:start] + replace_once(figure[start:end], 'fill="rgb(255,255,255)"', 'fill="rgb(17,107,102)"')
            + figure[end:])


def reverse_G_residue(figure):
    return edit_painted_label(figure, "<tspan> = (W</tspan>",
        lambda label: replace_once(replace_once(label, " = (W", " = (U"), " − U", " − W"))


def drop_short_zero_marker(figure):
    marker = re.search(r'<g transform="matrix\(1,0,0,1,472,-486\.4659\)">\s*'
                       r'<path d="M3\.8 0 .*?</g>', figure, re.S)
    assert marker
    return figure[:marker.start()] + figure[marker.end():]


def swap_legend_swatches(figure):
    short = re.search(r'<path d="M47 -189 L111 -189".*?<g transform="matrix\(1,0,0,1,79,-189\)">.*?</g>',
                      figure, re.S)
    long = re.search(r'<path d="M320 -189 L384 -189".*?<g transform="matrix\(1,0,0,1,352,-189\)">.*?</g>',
                     figure, re.S)
    assert short and long
    new_short = long[0].replace("M320 -189 L384 -189", "M47 -189 L111 -189").replace(",352,-189)", ",79,-189)")
    new_long = short[0].replace("M47 -189 L111 -189", "M320 -189 L384 -189").replace(",79,-189)", ",352,-189)")
    return swap_figure_parts(figure, short, long, new_short, new_long)


WAVE3_PAGES = {
    "long-forms": "Integral-forms-are-long/index.html",
    "prime-remainders": "Weighted-prime-remainders-and-their-poles/index.html",
    "cutoff-kernel": "Weighted-prime-remainders-and-their-poles/index.html",
}
WAVE3_CASES = (
    ("long-forms", "reciprocal volume labels swapped", r"reciprocal height rows painted label 2", swap_height_ratios),
    ("long-forms", "one index contribution erased",
     r"reciprocal height rows painted label 3.*found 'Height ≤ c \+ δ",
     lambda f: change_painted_label(f, "Height ≤ c + 2δ", "Height ≤ c + δ")),
    ("long-forms", "one completion factor b lost its square",
     r"reciprocal height rows painted label 3.*found 'Height ≤ c \+ 2δ \+ n′\(2x₁²b \+ b\)",
     lambda f: change_painted_label(f, "Height ≤ c + 2δ + n′(2x₁²b²", "Height ≤ c + 2δ + n′(2x₁²b")),
    ("long-forms", "final size allowance sign reversed", r"Theorem C conclusion painted label 1.*M − 3S",
     lambda f: change_painted_label(f, "M − 3S", "M + 3S")),
    ("long-forms", "adjoint no longer superscripted", r"basis completion SVG subscript/superscript runs",
     flatten_adjoint),
    ("long-forms", "near-full fraction changed only in caption", r"caption must state.*fraction 1 − 4/b²",
     lambda f: change_figure_prose(f, "figcaption", "1 − 4/b²", "1 − 5/b²")),
    ("long-forms", "description uses different local twists", r"description must state.*same twist for both ratios",
     lambda f: change_figure_prose(f, "desc", "use the same twist for both ratios", "use independent twists for the ratios")),
    ("prime-remainders", "convergence endpoint closed", r"Integral converges ray requires an open endpoint at the 1 tick",
     close_convergence_circle),
    ("prime-remainders", "hypothetical diamond placed exactly at one half",
     r"Continuation hypothetical diamond must lie strictly between ½ and 1",
     lambda f: replace_once(f, "matrix(1,0,0,1,370,-146)", "matrix(1,0,0,1,328.5,-146)")),
    ("prime-remainders", "Laplace exponent reversed", r"absolute convergence painted label 6.*\(1−s\)v",
     lambda f: change_painted_label(f, "(1−s)v", "(s−1)v")),
    ("prime-remainders", "s divisor omitted inside analytic derivative", r"removable singularity painted label 3.*\(s\)/s",
     lambda f: change_painted_label(f, "(s)/s)′|", "(s))′|")),
    ("prime-remainders", "zero orders reversed in G residue", r"continuation and residues painted label 3.*W_ρ − U_ρ",
     reverse_G_residue),
    ("prime-remainders", "wrong factor in residue denominator", r"continuation and residues painted label 4.*1 − ρ",
     lambda f: change_painted_label(f, "1 − ρ", "1 + ρ")),
    ("prime-remainders", "caption swaps twisted and untwisted orders", r"caption must state.*untwisted and quadratically twisted",
     lambda f: change_figure_prose(f, "figcaption", "untwisted and quadratically twisted", "quadratically twisted and untwisted")),
    ("prime-remainders", "description treats diamond as established", r"description must state.*diamond.*hypothetical",
     lambda f: change_figure_prose(f, "desc", "is hypothetical", "is a pole")),
    ("cutoff-kernel", "middle difference branch slope reversed", r"difference branches painted label 2.*¼ − 1/t",
     lambda f: change_painted_label(f, "¼ − 1/t", "¼ + 1/t")),
    ("cutoff-kernel", "only K4 integer marker at three moved to one sixth", r"K₄ integer marker 3 differs from the kernel value",
     lambda f: replace_once(f, "matrix(1,0,0,1,292,-464.4015)", "matrix(1,0,0,1,292,-442.3371)")),
    ("cutoff-kernel", "only noninteger difference vertex at five halves bent", r"K₂−K₄ curve vertex t=2\.5 differs",
     lambda f: replace_once(f, "L247 -747.1515", "L247 -717.1515")),
    ("cutoff-kernel", "small shared-zero marker at five dropped", r"K₄ panel integer marker count: expected 12, found 11",
     drop_short_zero_marker),
    ("cutoff-kernel", "two upper legend encodings swapped", r"K₂ legend swatch must match its curve and integer marker encoding",
     swap_legend_swatches),
    ("cutoff-kernel", "lower one-eighth tick sign reversed", r"lower vertical axis needs the exact tick label '−⅛'",
     lambda f: change_painted_label(f, ">−⅛<", ">+⅛<")),
)


def run_wave3_controls(html_dir):
    """Run isolated mutations through the same figure checker used in the full audit."""
    pages = {page: (html_dir / page).read_text(encoding="utf-8") for page in set(WAVE3_PAGES.values())}
    figures = {key: find_figure(pages[page], key)[0] for key, page in WAVE3_PAGES.items()}
    outcomes = []
    for key, name, expect, mutate in WAVE3_CASES:
        page = WAVE3_PAGES[key]
        original = figures[key]
        changed = mutate(original)
        assert changed != original, name
        _reference.failures.clear()
        with contextlib.redirect_stdout(io.StringIO()):
            ids = Counter(_reference.HTML_ID.findall(pages[page].replace(original, changed, 1)))
            _reference.check_figure(changed, ids, f"grh-figure-{key}", key, f"{page}: figure {key}",
                                    pages, _reference.FIGURE_SITE_ROOT)
        found = [message for message in _reference.failures if re.search(expect, message)]
        outcomes.append(bool(found))
        diagnostic = (found or _reference.failures or ["(no failure)"])[0]
        print(f"{'caught' if found else 'MISSED'} {name}: {diagnostic}")
    return outcomes


def alter_index_coefficient(html_dir):
    edit_figure(html_dir / "The-main-inequality/index.html", "cancellation",
                lambda figure: change_painted_label(figure, "20 log(1 + 2b²)", "21 log(1 + 2b²)"))


def alter_spanning_fraction(html_dir):
    edit_figure(html_dir / "Spanning-and-the-second-moment/index.html", "spanning",
                lambda figure: change_painted_label(figure, "4d", "5d"))


def swap_place_weights(html_dir):
    def swap(figure):
        # Swap the a-place weight and the selected b-place weight. Both values
        # still occur the right number of times, but they describe wrong rows.
        figure = change_painted_label(figure, ">Weight a/x₁<", ">swap-weight-placeholder<")
        figure = change_painted_label(figure, ">b = a/x<", ">Weight a/x₁<")
        return change_painted_label(figure, ">swap-weight-placeholder<", ">b = a/x<")

    edit_figure(html_dir / "Admissible-data-and-the-target-lattice/index.html", "places", swap)


def repaint_place_weight(html_dir):
    edit_figure(html_dir / "Admissible-data-and-the-target-lattice/index.html", "places",
                lambda figure: edit_painted_label(figure, ">Weight a/x₁<",
                    lambda label: label.replace('fill="rgb(17,107,102)"', 'fill="rgb(143,74,22)"', 1)))


def flatten_twists_exponent(html_dir):
    # The serialized math still has the expected textual notation. It has lost
    # its actual raised exponent, which is an independent figure requirement.
    edit_figure(html_dir / "Twisted-lattices/index.html", "twists",
                lambda figure: re.sub(r'<tspan\b[^>]*baseline-shift="[^"]*"[^>]*>−e\(ℓ\)</tspan>',
                                      "<tspan>^{−e(ℓ)}</tspan>", figure, count=1))


def misdirect_spine_box(html_dir):
    edit_figure(html_dir / "index.html", "spine",
                lambda figure: figure.replace('href="The-main-inequality/"',
                                              'href="Spanning-and-the-second-moment/"', 1))


def break_spine_mount(html_dir):
    path = html_dir / "index.html"
    text = path.read_text(encoding="utf-8")
    match = re.search(r'<base\b[^>]*>', text)
    if match:
        path.write_text(text[:match.start()] + '<base href="/">' + text[match.end():], encoding="utf-8")
    else:
        edit(path, "</head>", '<base href="/"></head>')


def erase_spine_destination(html_dir):
    edit(html_dir / "The-one-sided-bound-and-nonvanishing/index.html",
         'id="--informal-preview-one_sided_bound--statement"',
         'id="--informal-preview-one_sided_bound--statement-missing"')


def remove_twists_description(html_dir):
    edit_figure(html_dir / "Twisted-lattices/index.html", "twists",
                lambda figure: re.sub(r"<desc\b[^>]*>.*?</desc>", "", figure, count=1, flags=re.S))


def redirect_seesaw_title(html_dir):
    edit_figure(html_dir / "The-seesaw-identity-and-bounds-for-the-composite-lift/index.html", "seesaw",
                lambda figure: figure.replace('aria-labelledby="grh-figure-seesaw-title"',
                                              'aria-labelledby="grh-figure-seesaw-desc"', 1))


def move_exchange_figure(html_dir):
    source = html_dir / "The-determinant-lower-bound/index.html"
    figure = find_figure(source.read_text(encoding="utf-8"), "exchange")[0]
    edit(source, figure, "")
    edit(html_dir / "Blueprint-Summary/index.html", "</body>", figure + "</body>")


def attach_detached_fixture(catalog):
    row = copy.deepcopy(catalog["nodes"]["half_plane_statement"])
    row["decl"] = "New.auditDetachedFixture"
    catalog["nodes"]["detached_fixture"] = row


CATALOG_CASES = [
    ("catalog dangling dependency", r"catalog one_sided_criterion: dangling dependencies",
     lambda c: c["nodes"]["one_sided_criterion"]["proofUses"].append("no_such_label")),
    ("catalog statement/proof overlap", r"catalog main_inequality: statement/proof dependency overlap",
     lambda c: c["nodes"]["main_inequality"]["proofUses"].append("admissible_data")),
    ("catalog dependency cycle", r"catalog: dependency cycle",
     lambda c: c["nodes"]["one_sided_criterion"]["proofUses"].append("grh_half_plane")),
    ("catalog expects a shorter axiom list", r"public_rh/proof: assumptions .*expected exactly",
     lambda c: c["nodes"]["public_rh"]["axioms"].pop()),
    ("catalog node detached from the conclusions", r"catalog: nodes detached .*detached_fixture",
     attach_detached_fixture),
    ("catalog path without an intermediate", r"catalog path .*must be a nonempty array",
     lambda c: c.setdefault("paths", []).append({"from": "public_rh", "axis": "proof",
                                                "to": "grh_half_plane", "via": []})),
]


CASES = [
    ("empty uses response", r"one_sided_criterion: uses answered for None",
     on("one_sided_criterion", "uses", lambda r: r.clear()), None),
    ("empty combined uses for public_rh", r"public_rh: combined uses \[\]",
     on("public_rh", "uses", lambda r: r.__setitem__("uses", [])), None),
    ("use links another existing anchor", r"public_rh: use of grh_half_plane links",
     on("public_rh", "uses", redirect_use), None),
    ("proof witness project changed", r"main_inequality/proof: witness =",
     on("main_inequality", "status",
        lambda r: native(r, "proof")[1]["declaration"]["context"].__setitem__("project", "Other")), None),
    ("native half-plane proof relation loses its witness",
     r"public_half_plane: halfPlaneProof lacks current Lean evidence",
     on("public_half_plane", "status", lambda r: native(r, "nativeSupport")[1].pop("declaration")), None),
    ("Astra Reader review selection omitted",
     r"public_half_plane: Reader correspondence has no selected Astra review",
     on("public_half_plane", "status", erase_reader_selection), None),
    ("selected Reader evidence marked stale",
     r"public_half_plane: Reader correspondence lacks current passing Astra evidence",
     on("public_half_plane", "status", stale_reader_evidence), None),
    ("one-lift determinant review marked stale",
     r"one_lift_height: Reader correspondence lacks current passing Astra evidence",
     on("one_lift_height", "status", stale_reader_evidence), None),
    ("Reader correspondence reduced to the Markdown target",
     r"public_half_plane: Reader correspondence has no complete typed translations record",
     on("public_half_plane", "status", erase_reader_native_target), None),
    ("comparison hash address redirected to another comparison on the same chapter",
     r"Zeros-on-the-critical-line/index.html comparison route addresses: .*missing.*halfPlaneProof",
     None, redirect_comparison_address),
    ("complete comparison controls and templates swapped within one chapter",
     r"public_dirichlet_zeros card comparison route addresses: .*missing.*public_dirichlet_zeros",
     None, swap_comparison_cards),
    ("selected review rationale erased from a comparison route",
     r"main_inequality: comparison route lacks the selected Astra review rationale",
     None, erase_rendered_review_note),
    ("displayed selected review made stale while typed review remains current",
     r"public_half_plane: displayed public_half_plane.readerCorrespondence requirement differs",
     None, stale_projected_reader_evidence),
    ("linked Reader reintroduced in Why not complete",
     r"main_inequality: why-not-complete must omit linked statements",
     on("main_inequality", "why-not-complete", restore_reader_explanation), None),
    ("independent Verso proof omitted from Why not complete",
     r"main_inequality: why-not-complete must omit linked statements and retain any unassessed Verso proof",
     on("main_inequality", "why-not-complete", lambda r: r["explanations"].clear()), None),
    ("Reader checkedThrough redirected to the native proof relation",
     r"public_half_plane: reader.statement checkedThrough must be", None, change_checked_through),
    ("linked Reader view presented as a direct check",
     r"public_half_plane: expected complete Lean view and Markdown and Reader views linked",
     None, turn_linked_view_into_direct_check),
    ("rendered Reader menu loses its reviewed mark",
     r"main_inequality: rendered menu must mark Markdown and Reader as reviewed against Lean",
     None, erase_reader_menu_mark),
    ("Lean signature slot redirected to another existing declaration",
     r"main_inequality: comparison must open its own Lean signature and rendered Markdown previews",
     None, redirect_lean_comparison_slot),
    ("both cached Lean signature layouts change the power of log b",
     r"main_inequality: attached Lean comparison preview must contain the exact owning declaration signature",
     None, alter_cached_lean_signature),
    ("adopted Markdown comparison restored to an unrendered document",
     r"main_inequality: comparison must open its own Lean signature and rendered Markdown previews",
     None, restore_raw_markdown_comparison),
    ("colength comparison loads another valid rendered Markdown statement",
     r"colength_of_det: comparison must open its own Lean signature and rendered Markdown previews",
     None, redirect_colength_comparison_markdown),
    ("Chapter 11 polar remainder loses its Reader menu",
     r"realization switcher cohort: .*missing.*polar_prime_remainder",
     None, lambda d: edit(d / "Weighted-prime-remainders-and-their-poles/index.html",
                          'data-bp-view-switcher="polar_prime_remainder"', 'data-bp-inert-switcher')),
    ("forward volume-ratio Reader evidence marked stale",
     r"height_volume_div: Reader correspondence lacks current passing Astra evidence",
     on("height_volume_div", "status", stale_reader_evidence), None),
    ("Reader comparison loses its prose class",
     r"main_inequality: comparison Reader text must occupy a wrapped prose document",
     None, unwrap_reader_comparison),
    ("prose style retains the code font",
     r"The-main-inequality/index.html: comparison prose must wrap in the proportional text font",
     None, lambda d: edit(d / "The-main-inequality/index.html",
                          "font-family: var(--verso-text-font-family, inherit);",
                          "font-family: monospace;", count=-1)),
    ("long Lean menu name loses its word break opportunities",
     r"main_inequality: Lean menu name must allow breaks", None, erase_name_breaks),
    ("ArrowRight no longer advances focus and selection",
     r"realization view runtime: bindRadioKeys lacks keyboard selection",
     None, lambda d: edit(d / "-verso-data/Informal/Block/realization-views.mjs",
                          "ArrowRight: 1", "ArrowRight: 0")),
    ("narrow radio row loses the single roving tab stop",
     r"realization view runtime: applyCard lacks keyboard selection",
     None, lambda d: edit(d / "-verso-data/Informal/Block/realization-views.mjs",
                          "syncRadioTabStops(card.segments);", "")),
    ("comparison label hydrator starts after direct comparison links open",
     r"The-main-inequality/index.html: comparison label hydrator must load once in the head before the page runtime",
     None, delay_comparison_label_hydrator),
    ("comparison label module calls a runner instead of registering its hook",
     r"comparison label hydrator: generated module must register the shared VBP hydration hook",
     None, lambda d: edit(d / _reference.COMPARISON_LABELS_MODULE, "{ registerPreviewHydrator }",
                          "{ runPreviewHydrators as registerPreviewHydrator }")),
    ("narrow Reader rows clip the full reviewed-against-Lean badge",
     r"The-main-inequality/index.html: narrow radio rows must allow the full linked review badge to wrap",
     None, clip_linked_review_badge),
    ("cached structure Fields group points to the Extends heading",
     r"upper_chain_datum: cached Lean preview group must reference its own unique heading before hydration",
     None, mislabel_cached_structure_group),
    ("captured Markdown changed while chapter and cached statements stay intact",
     r"public_half_plane: captured Markdown text differs from its owning Lean docstring",
     None, alter_captured_markdown),
    ("requirement node changed", r"main_inequality/proof: requirement =",
     on("main_inequality", "status", lambda r: native(r, "proof")[0]["requirement"]["subject"]
        ["declaration"]["key"].__setitem__("node", "long_forms")), None),
    ("requirement realization-key name changed", r"main_inequality/proof: requirement =",
     on("main_inequality", "status", lambda r: native(r, "proof")[0]["requirement"]["subject"]
        ["declaration"]["key"].__setitem__("name", "«[\"s6c65616e/\",\"s73746174656d656e74/\"]»")), None),
    ("dependency selects statement instead of proof",
     r"main_inequality: proof dependency on long_forms selects \('statement'",
     on("main_inequality", "status", lambda r: next(u for u in r["validation"]["details"]["uses"]
        if u["reference"]["label"] == "long_forms")["selection"]["ok"][0].__setitem__("name", "statement")),
     None),
    ("sorryAx added to one proof", r"public_rh/proof: assumptions .*sorryAx",
     on("public_rh", "status", lambda r: native(r, "proof")[1]["assumptions"].append("sorryAx")), None),
    ("adopted Markdown statement dropped", r"long_forms: realizations",
     on("long_forms", "status", lambda r: assessment(r).__setitem__("realizations", [
         x for x in assessment(r)["realizations"] if x["value"]["context"]["language"] != "markdown"])), None),
    ("source diagnostic present", r"short_span: source diagnostics",
     on("short_span", "status",
        lambda r: r["validation"]["details"].__setitem__("sourceDiagnostics", [{"code": "x"}])), None),
    ("public_rh's document substituted for public_half_plane's",
     r"public_half_plane: adopted Markdown document key",
     on("public_half_plane", "status", swap_document), None),
    ("same-file swap of two TwistedLattice.lean documents",
     r"index_le: adopted Markdown document key",
     on("index_le", "status", swap_same_file_document), None),
    ("cached list item of covolume_add_index_nonneg removed",
     r"covolume_add_index_nonneg: cache statement list items differ from the source bullets \(3 vs 4\)",
     None, drop_cached_list_item),
    ("cached <li> items flattened to <p>, every word kept",
     r"covolume_add_index_nonneg: cache statement list items differ from the source bullets \(0 vs 4\)",
     None, lambda d: edit_cached_statement(d, "covolume_add_index_nonneg", list_items_to_paragraphs)),
    ("cached short_span <li> items flattened to <p>, every word kept",
     r"short_span: cache statement list items differ from the source bullets \(0 vs 3\)",
     None, lambda d: edit_cached_statement(d, "short_span", list_items_to_paragraphs)),
    ("chapter <li> items flattened to <p>, every word kept",
     r"covolume_add_index_nonneg: Twisted-lattices/index.html statement list items differ "
     r"from the source bullets \(0 vs 4\)", None, flatten_chapter_list),
    ("same-count move of item 2 opening phrase to item 1",
     r"covolume_add_index_nonneg: cache statement list items differ from the source bullets \(4 vs 4\)",
     None, lambda d: edit_cached_statement(d, "covolume_add_index_nonneg", move_item_boundary)),
    ("Markdown document project changed", r"public_half_plane: adopted Markdown document key",
     on("public_half_plane", "status", lambda r: realization(r, "markdown")["value"]["documents"][0]
        ["context"].__setitem__("project", "Other")), None),
    ("rendered chapter pole exception s = 1 -> s = 0",
     r"public_half_plane: Zeros-on-the-critical-line/index.html statement body differs",
     None, alter_chapter_body),
    ("cached pole exception s = 1 -> s = 0", r"public_half_plane: cache statement body differs",
     None, alter_cached_body),
    ("cached native panel erased",
     r"public_half_plane: 0 cached panels for LFunction_ne_zero_of_half_lt_re",
     None, erase_cached_panel),
    ("source links to the unpublished revision", r"expected leanprover-community/riemann-hypothesis@",
     None, unpublished_links),
    ("stale nested page", r"unexpected \(stale\?\) page The-main-inequality/Old/index\.html", None,
     lambda d: ((d / "The-main-inequality/Old").mkdir(), (d / "The-main-inequality/Old/index.html")
                .write_text("x"))),
    ("missing homepage", r"missing page index\.html", None, lambda d: (d / "index.html").unlink()),
    ("published graph edge removed", r"dependency graph edges: .*missing", None, erase_graph_edge),
    ("rendered proof anchor removed", r"long_forms: proof preview is missing the expected anchor",
     None, erase_proof_anchor),
    ("declaration moved to the wrong group", r"manifest group public_conclusions members: .*public_half_plane",
     None, move_group_member),
    ("focused group view removed", r"dependency graph view keys: .*parent:second_moment",
     None, erase_group_view),
    ("group overview edge removed from manifest and page", r"dependency graph group overview edges: .*missing",
     None, erase_overview_edge),
    ("landing prose reference pointed at another valid statement", r"index.html: prose reference .*no visible link",
     None, misdirect_landing_reference),
    ("whole valid prose references swapped", r"index.html: rendered prose reference sequence differs at position 1",
     None, swap_landing_references),
    ("destination and reduction chapters swapped", r"landing page chapter order:", None, swap_landing_chapters),
    ("wrong painted index coefficient",
     r"The-main-inequality/index.html: figure cancellation: SVG label .*20 log",
     None, alter_index_coefficient),
    ("wrong painted spanning fraction",
     r"Spanning-and-the-second-moment/index.html: figure spanning: SVG label .*d_T − n ≤ 4d_T/b²",
     None, alter_spanning_fraction),
    ("two place weights swapped", r"figure places: SVG label order differs",
     None, swap_place_weights),
    ("place weight rendered in the other weight’s color", r"figure places: SVG weight label .*expected rgb",
     None, repaint_place_weight),
    ("twist exponent rendered on the baseline", r"figure twists: determinant norm needs a real SVG subscript and exponent",
     None, flatten_twists_exponent),
    ("spine box links to a different built chapter", r"figure spine: box 'Main inequality': chapter href .*Spanning",
     None, misdirect_spine_box),
    ("spine base URL exits the site mount", r"figure spine:.*does not resolve under /rh-bp/",
     None, break_spine_mount),
    ("spine link’s statement anchor removed", r"figure spine: box 'One-sided bound': .*has no built destination",
     None, erase_spine_destination),
    ("twists SVG description removed", r"Twisted-lattices/index.html: figure twists: expected one nonempty SVG <desc>",
     None, remove_twists_description),
    ("seesaw SVG label points to the description", r"figure seesaw: aria-labelledby does not name its own <title>",
     None, redirect_seesaw_title),
    ("exchange figure moved to a different page",
     r"Blueprint-Summary/index.html: rendered figures .*exchange.* expected authored figures",
     None, move_exchange_figure),
]


def main():
    global WORK, PRISTINE, CATALOG, _reference
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, default=Path("_out/site"))
    parser.add_argument("--catalog", type=Path, default=AUDIT.with_name("wave1_spine.json"))
    args = parser.parse_args()
    CATALOG = args.catalog
    html_dir = args.site / "html-multi"
    if not (html_dir / "-verso-data/blueprint-manifest.json").is_file():
        parser.error(f"{args.site} does not contain a generated html-multi site")
    with tempfile.TemporaryDirectory(prefix="audit-spine-negative-") as temp_dir:
        WORK = Path(temp_dir)
        PRISTINE = WORK / "pristine"
        shutil.copytree(html_dir, PRISTINE / "html-multi")
        _reference = load_audit()
        _reference.SITE_ROOT = PRISTINE
        cases = CASES.copy()
        height = json.loads(CATALOG.read_text(encoding="utf-8"))["nodes"].get("height_le", {})
        if height.get("package") == "TauCeti":
            cases.append(("TauCeti source link changed to GRH",
                          r"height_le: .*expected TauCetiProject/TauCeti@", None, wrong_tau_source))
        results = [run("baseline")]
        results += run_wave3_controls(PRISTINE / "html-multi")
        results += [run(name, expect, mutate, files) for name, expect, mutate, files in cases]
        results += [run(name, expect, catalog_change=change) for name, expect, change in CATALOG_CASES]
        results.append(run("Reader source pole exception s = 1 -> s = 0 without rebinding",
                           r"public_half_plane: captured Reader text differs",
                           reader_change=lambda d: edit(d / "public_half_plane.txt", "s = 1", "s = 0")))
        results.append(run("Reader remainder window excludes its endpoint without rebinding",
                           r"prime_remainder_window: captured Reader text differs",
                           reader_change=lambda d: edit(d / "prime_remainder_window.txt", "0 < y ≤ A", "0 < y < A")))
    caught = sum(results[1:])
    controls = len(results) - 1
    print(f"baseline {'passes' if results[0] else 'FAILS'}; {caught}/{controls} mutations caught")
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()
