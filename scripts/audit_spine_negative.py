#!/usr/bin/env python3
"""Negative controls for scripts/audit_spine.py.

First audit the supplied site and share its VBP query answers. Each mutation
must then fail its own expected check in isolation. The baseline and figure
mutations run all figure checks. Other mutations reuse the validated figures.
Run from the repository root after building the site. Use --jobs 1 for serial replay.
"""

import argparse
from collections import Counter
import contextlib
import copy
import html
import io
import json
import multiprocessing
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable
from dataclasses import dataclass
from functools import partial
from pathlib import Path
from unittest.mock import patch

import audit_spine as audit

UNPUBLISHED = "1a631494858d10e38468b0b238c9cc174f89f4ae"


def batch_answers(site, labels):
    """Use VBP's CLI query plans, sharing the parse of this particular manifest."""
    keys = [("labels",), ("stats",), ("diagnostics",)]
    for label in labels:
        keys.extend([("uses", label), ("status", label)])
        if label in audit.READER_STATEMENTS:
            keys.append(("why-not-complete", label))
        keys.append(("realizations", label))
    binary = os.environ.get("VBP_BIN")
    if binary and Path(binary).expanduser().resolve() != audit.VBP_DEFAULT.resolve():
        # An explicitly selected CLI can have different query semantics.
        audit.SITE_ROOT = site
        return {key: audit.query(*key) for key in keys}
    script = Path(__file__).with_name("spine_queries.lean")
    proc = subprocess.run(["./scripts/ro.sh", "lake", "env", "lean", "--run", str(script), str(site)],
                          input=json.dumps(keys) + "\n", capture_output=True, text=True)
    if proc.returncode:
        sys.exit(f"VBP batch query failed:\n{proc.stdout[-1000:]}\n{proc.stderr[-2000:]}")
    rows = (json.loads(line) for line in proc.stdout.splitlines())
    return dict(zip(keys, rows, strict=True))


@dataclass(frozen=True)
class Case:
    name: str
    expect: str | None = None
    mutate: Callable | None = None
    files: Callable | None = None
    catalog_change: Callable | None = None
    chapter_change: Callable | None = None
    figures: bool = False


class Fixture:
    """Inputs shared across cases from one generated site in this invocation."""

    def __init__(self, site, catalog, work):
        self.site = site
        self.catalog = catalog
        self.work = work
        self.html = site / "html-multi"
        source = audit.load_json(catalog)
        self.nodes = source["nodes"]
        self.chapters = source["chapters"]
        self.answers = batch_answers(site, self.nodes)
        self.dirs = []
        self.files = set()
        self.pages = {}
        for path in self.html.rglob("*"):
            relative = path.relative_to(self.html)
            if path.is_dir():
                self.dirs.append(relative)
            else:
                self.files.add(relative)
                if path.suffix == ".html":
                    self.pages[path.resolve()] = path.read_text(encoding="utf-8")
        self.json = {}
        for name in ("blueprint-manifest.json", "blueprint-html-cache.json"):
            path = self.html / "-verso-data" / name
            self.json[path.resolve()] = audit.load_json(path)

    def read_text(self, path, *, encoding):
        original = path.resolve()
        if original in self.pages:
            return self.pages[original]
        return path.read_text(encoding=encoding)

    def read_json(self, path):
        original = path.resolve()
        if original in self.json:
            return self.json[original]
        return audit.load_json(path)


def answer(*args):
    return FIXTURE.answers[args]


class CaseFiles:
    """Give mutations private files. Only after editing, link in untouched inputs."""

    def __init__(self, directory):
        self.directory = directory
        self.touched = set()

    def writable(self, name):
        relative = Path(name)
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError(f"expected a relative case path: {relative}")
        target = self.directory / relative
        if relative not in self.touched:
            target.parent.mkdir(parents=True, exist_ok=True)
            original = FIXTURE.html / relative
            if original.is_file():
                shutil.copyfile(original, target)
            self.touched.add(relative)
        return target

    def complete(self):
        for directory in FIXTURE.dirs:
            (self.directory / directory).mkdir(parents=True, exist_ok=True)
        for relative in FIXTURE.files - self.touched:
            (self.directory / relative).symlink_to(FIXTURE.html / relative)


BASELINE_FAILURES = Counter()


def run(index):
    case = CASE_LIST[index]
    with tempfile.TemporaryDirectory(dir=FIXTURE.work) as tmp:
        root = Path(tmp)
        site, catalog = FIXTURE.site, FIXTURE.catalog
        if case.files:
            site = root / "site"
            overlay = CaseFiles(site / "html-multi")
            case.files(overlay.writable)
            overlay.complete()
        if case.catalog_change:
            data = audit.load_json(catalog)
            case.catalog_change(data)
            catalog = root / "catalog.json"
            catalog.write_text(json.dumps(data), encoding="utf-8")
        chapters = audit.CHAPTER_ROOT
        if case.chapter_change:
            chapters = root / "Chapters"
            shutil.copytree(audit.CHAPTER_ROOT, chapters)
            case.chapter_change(chapters)

        def query(*args):
            row = answer(*args)
            return case.mutate(args, row) if case.mutate else row

        with (patch.object(audit, "query", query),
              patch.object(audit, "CHAPTER_ROOT", chapters), contextlib.redirect_stdout(io.StringIO())):
            try:
                audit.main(["--site", str(site), "--catalog", str(catalog)], read_text=FIXTURE.read_text,
                           read_json=FIXTURE.read_json, skip_figures=not case.figures)
                code = 0
            except SystemExit as exc:
                code = exc.code
        failures = [f"FAIL {line}" for line in audit.failures]
        if isinstance(code, str):
            failures.append(code)
        if case.expect is None:
            BASELINE_FAILURES.clear()
            BASELINE_FAILURES.update(failures)
            ok = code == 0 and not failures
            return ok, "ok     baseline passes: []" if ok else f"BROKEN baseline: {failures[:2]}"
        failures = list((Counter(failures) - BASELINE_FAILURES).elements())
        hit = [line for line in failures if re.search(case.expect, line)]
        ok = code != 0 and bool(hit)
        return ok, f"{'caught' if ok else 'MISSED'} {case.name}: {(hit or failures or ['(no failure)'])[0][:150]}"


def on(label, kind, change):
    def mutate(args, result):
        if args == (kind, label):
            result = copy.deepcopy(result)
            change(result)
        return result
    return mutate


def realization(result, language, role="statement"):
    slug = ("docstring" if language == "markdown" else language) + "." + role
    return next(r for r in result["realizations"]["realizations"] if r["slug"] == slug)


def native(result, role):
    return realization(result, "lean", role)["requirements"][0]


def relation(result, kind="correspondence"):
    return next(link for link in result["realizations"]["links"] if link["kind"] == kind)


def review(result):
    return relation(result)["claims"][0]["requirements"][0]["evidence"][0]


def change_citation(case_file, change):
    path = case_file("-verso-data/blueprint-manifest.json")
    manifest = json.loads(path.read_text())
    edge = next(e for e in manifest["frontier"]["uses"] if e["source"]["node"] == "onto_up_to_colength"
                and e["authoredSelector"]["bare"]["label"] == "colength_dvd")
    change(edge)
    path.write_text(json.dumps(manifest))


def edit(path, old, new, count=1):
    text = path.read_text(encoding="utf-8")
    assert old in text, (path, old)
    path.write_text(text.replace(old, new, count), encoding="utf-8")


def redirect_use(result):
    links = {entry["label"]: entry for entry in result["uses"]}
    links["grh_half_plane"]["href"] = links["zeta_reflection"]["href"]


def swap_document(result):
    rh = answer("realizations", "public_rh")
    realization(result, "markdown")["documents"] = realization(rh, "markdown")["documents"]


def stale_reader_evidence(result):
    review(result).update(current=False, mismatch="stale-content")


def restore_reader_explanation(result):
    explanation = next(e for e in result["explanations"] if e["name"] == "verso.proof")
    assert explanation["name"] == "verso.proof"
    result["explanations"].insert(0, explanation | {"name": "verso.statement"})


def redirect_comparison_address(case_file):
    edit(case_file("Zeros-on-the-critical-line/index.html"),
         'id="bp-compare=public_half_plane/halfPlaneProof"',
         'id="bp-compare=public_half_plane/public_half_plane-readerCorrespondence"')


def swap_comparison_cards(case_file):
    page = case_file("Zeros-on-the-critical-line/index.html")
    text = page.read_text(encoding="utf-8")
    stanzas = []
    for label in ("public_dirichlet_zeros", "public_rh"):
        address = f'{label}/{label}-readerCorrespondence'
        match = re.search(
            rf'<button\b[^>]*id="bp-compare={re.escape(address)}"[^>]*>[^<]*</button>'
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


def edit_main_comparison(case_file, change):
    edit_template(case_file("The-main-inequality/index.html"),
                  'id="bp-compare=main_inequality/main_inequality-readerCorrespondence"', change)


def erase_rendered_review_note(case_file):
    edit_main_comparison(case_file, lambda text: re.subn(
        r'<q class="bp_evidence_note">.*?</q>', "", text, count=1, flags=re.S))


def redirect_lean_comparison_slot(case_file):
    edit_main_comparison(case_file, lambda text: re.subn(
        r'data-bp-preview-slot="Informal\.LeanCodePreview\.New\.star_inequality"',
        'data-bp-preview-slot="Informal.LeanCodePreview.New.Data.integral_forms_long"', text))


def corrupt_docstring_file(case_file):
    name = audit.document_file(audit.source_docstring(FIXTURE.nodes["long_forms"]["source"], "GRH"))
    path = case_file("-verso-data/documents/" + name)
    path.write_bytes(path.read_bytes() + b"!")


def redirect_colength_comparison_markdown(case_file):
    def address(label):
        row = FIXTURE.nodes[label]
        doc = audit.source_docstring(row["source"], row.get("package", "GRH"))
        return audit.document_file(doc)

    edit_template(case_file("Colength-and-heights/index.html"),
                  'id="bp-compare=colength_of_det/colength_of_det-readerCorrespondence"',
                  lambda text: re.subn(re.escape(address("colength_of_det")), address("colength_trans"), text))


def redirect_reader_comparison(case_file):
    edit_template(case_file("Integral-forms-are-long/index.html"),
                  'id="bp-compare=long_forms/long_forms-readerCorrespondence"',
                  lambda text: re.subn('data-bp-preview-slot="long_forms--statement"',
                                       'data-bp-preview-slot="main_inequality--statement"', text))


def alter_cached_lean_signature(case_file):
    path = case_file("-verso-data/blueprint-html-cache.json")
    cache = json.loads(path.read_text(encoding="utf-8"))
    entry = next(row for row in cache["entries"] if row["key"] == "Informal.LeanCodePreview.New.star_inequality")
    entry["html"], changed = re.subn(r'>5</span></pre>', '>6</span></pre>', entry["html"])
    assert changed == 2
    path.write_text(json.dumps(cache), encoding="utf-8")


def edit_reader_projection(case_file, change):
    path = case_file("-verso-data/blueprint-manifest.json")
    manifest = json.loads(path.read_text(encoding="utf-8"))
    node = next(row for row in manifest["nodes"] if row["label"] == "public_half_plane")
    change(node["realizations"])
    path.write_text(json.dumps(manifest), encoding="utf-8")


def change_checked_through(case_file):
    def change(display):
        reader = next(row for row in display["realizations"] if row["slug"] == "verso.statement")
        reader["checkedThrough"] = ["halfPlaneProof"]
    edit_reader_projection(case_file, change)


def turn_linked_view_into_direct_check(case_file):
    def change(display):
        reader = next(row for row in display["views"] if row["language"] == "verso")
        reader.update(standing="complete", through=[])
    edit_reader_projection(case_file, change)


def erase_reader_menu_mark(case_file):
    page = case_file("The-main-inequality/index.html")
    edit(page, 'bp_realization_status_linked">⇄ via its link</span>',
         'bp_realization_status_unassessed">not assessed</span>', count=-1)


def mislabel_cached_structure_group(case_file):
    path = case_file("-verso-data/blueprint-html-cache.json")
    cache = json.loads(path.read_text(encoding="utf-8"))
    structure = next(row for row in cache["entries"] if row["key"] == "Informal.LeanCodePreview.New.Data.IsChainDatum")
    structure["html"], changed = re.subn(
        r'(aria-labelledby="bp-external-decl-section-[^"]+003A)Fields"', r'\1Extends"', structure["html"])
    assert changed == 1
    path.write_text(json.dumps(cache), encoding="utf-8")


def stale_projected_reader_evidence(case_file):
    def change(display):
        link = next(row for row in display["links"] if row["name"] == "public_half_plane.readerCorrespondence")
        evidence = link["claims"][0]["requirements"][0]["evidence"][0]
        evidence.update(current=False, mismatch="stale-content")
    edit_reader_projection(case_file, change)


def alter_captured_markdown(case_file):
    path = case_file("-verso-data/blueprint-manifest.json")
    manifest = json.loads(path.read_text(encoding="utf-8"))
    node = next(row for row in manifest["nodes"] if row["label"] == "public_half_plane")
    markdown = next(row for row in node["realizations"]["realizations"] if row["slug"] == "docstring.statement")
    document = markdown["documents"][0]
    assert "s = 1" in document["text"]
    document["text"] = document["text"].replace("s = 1", "s = 0", 1)
    path.write_text(json.dumps(manifest), encoding="utf-8")


def swap_docstring_layer(label, case_file):
    page = case_file(FIXTURE.chapters[FIXTURE.nodes[label]["chapter"]] + "/index.html")
    text = page.read_text(encoding="utf-8")
    owner = text.index(f'id="--informal-preview-{label}--statement"')
    start = text.index('data-bp-layer="docstring"', owner)
    end = text.index("</section>", start)
    layer, count = re.subn(r'<pre data-bp-document-file="[^"]+"></pre>',
                           f'<div data-bp-preview-slot="{label}--statement"></div>', text[start:end])
    assert count == 1
    page.write_text(text[:start] + layer + text[end:], encoding="utf-8")


def alter_chapter_body(case_file):
    page = case_file("Zeros-on-the-critical-line/index.html")
    text = page.read_text(encoding="utf-8")
    anchor = text.index('id="--informal-preview-public_half_plane--statement"')
    body = text.index('<div class="bp_content', anchor)
    at = text.index("s = 1", body)
    page.write_text(text[:at] + "s = 0" + text[at + 5:], encoding="utf-8")


def edit_typed_record(case_file, store, key, change):
    """Mutate a private chunk. Each semantic control must trip even beyond the revision mismatch."""
    for path in (FIXTURE.html / "-verso-data" / store).glob("*.json"):
        chunk = audit.load_json(path)
        for row in chunk["records"]:
            if row["fst"] == key:
                change(row["snd"])
                case_file(path.relative_to(FIXTURE.html)).write_text(json.dumps(chunk), encoding="utf-8")
                return
    raise AssertionError(f"missing {store} record {key}")


def alter_typed_body(case_file):
    def change(blocks):
        blocks[:] = json.loads(json.dumps(blocks).replace("s = 1", "s = 0", 1))

    edit_typed_record(case_file, "bodies", "public_half_plane--statement", change)


def change_typed_signature(case_file):
    def change(snippet):
        snippet["signatureNarrow?"]["value"] = "0"

    edit_typed_record(case_file, "snippets", "New.star_inequality", change)


def change_typed_group(case_file):
    def change(snippet):
        snippet["sections"][1]["label"] = "Extends"

    edit_typed_record(case_file, "snippets", "New.Data.IsChainDatum", change)


def change_typed_link(case_file):
    path = case_file("-verso-data/blueprint-manifest.json")
    data = audit.load_json(path)
    preview = next(p for p in data["previews"] if p["key"] == "Informal.LeanCodePreview.New.star_inequality")
    preview["declPopupItems"][0]["fields"]["origin"]["value"]["href?"]["value"] += "0"
    path.write_text(json.dumps(data), encoding="utf-8")


def change_adopted_panel(case_file):
    path = case_file("-verso-data/blueprint-html-cache.json")
    data = audit.load_json(path)
    entry = next(row for row in data["entries"] if row["key"] == "chain_gram--statement")
    entry["codeOverrides"][0][1] = ""
    path.write_text(json.dumps(data), encoding="utf-8")


def erase_cached_panel(case_file):
    path = case_file("-verso-data/blueprint-html-cache.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    for entry in data["entries"]:
        if entry["key"] == "Informal.LeanCodePreview.LFunction_ne_zero_of_half_lt_re":
            entry["html"] = ""
    path.write_text(json.dumps(data), encoding="utf-8")


def swap_same_file_document(result):
    other = answer("realizations", "covolume_le")
    realization(result, "markdown")["documents"] = realization(other, "markdown")["documents"]


def edit_typed_list(case_file, label, change):
    def edit_blocks(blocks):
        group = next(block for block in blocks if block["kind"] == "ul")
        change(group)

    if label == "covolume_add_index_nonneg":
        # Its four bullets now belong to the Lean docstring, behind the Verso headline.
        edit_typed_record(case_file, "snippets", FIXTURE.nodes[label]["decl"],
                          lambda snippet: edit_blocks(snippet["docstring?"]["value"]))
    else:
        edit_typed_record(case_file, "bodies", f"{label}--statement", edit_blocks)


def demote_display(blocks):
    math = next(i["fields"]["container"]["data"] for b in blocks for i in b["value"]
                if i["kind"] == "other" and i["fields"]["container"]["data"]["mode"] == "display")
    math["mode"] = "inline"


def flatten_typed_list(group):
    group["kind"] = "concat"
    group["value"] = [block for item in group["value"] for block in item["contents"]]


def move_item_boundary(group):
    """Move the opening code span of item 2 to item 1, keeping count and text."""
    first, second = [item["contents"][0]["value"] for item in group["value"][:2]]
    first.extend([{"kind": "text", "value": " "}, second.pop(0), {"kind": "text", "value": ","}])
    second[0]["value"] = second[0]["value"].removeprefix(",")


def list_items_to_paragraphs(html):
    """Flatten the list: each <li> becomes a <p>, keeping every word."""
    html = re.sub(r"</?ul\b[^>]*>", "", html)
    return re.sub(r"<(/?)li\b", r"<\1p", html)


def flatten_chapter_list(case_file):
    page = case_file("The-determinant-lower-bound/index.html")
    text = page.read_text(encoding="utf-8")
    body = audit.statement_body(text, "chain_gram")
    assert body and "<li" in body
    page.write_text(text.replace(body, list_items_to_paragraphs(body), 1), encoding="utf-8")


def unpublished_links(case_file):
    edit(case_file("Zeros-on-the-critical-line/index.html"), audit.PUBLISHED_REV, UNPUBLISHED)


def edit_graph(case_file, change):
    page = case_file("Dependency-Graph/index.html")
    text = page.read_text(encoding="utf-8")
    payload = audit.GRAPH_PAYLOAD.search(text)
    assert payload
    graph = json.loads(payload[1])
    change(graph)
    page.write_text(text[:payload.start(1)] + json.dumps(graph) + text[payload.end(1):], encoding="utf-8")


def erase_graph_edge(case_file):
    edit_graph(case_file, lambda graph: graph["edges"].pop())


def move_group_member(case_file):
    path = case_file("-verso-data/blueprint-manifest.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    groups = {group["label"]: group for group in data["groups"]}
    public = groups["public_conclusions"]["entries"]
    member = next(entry for entry in public if entry["label"] == "public_half_plane")
    public.remove(member)
    groups["analytic_reduction"]["entries"].append(member)
    path.write_text(json.dumps(data), encoding="utf-8")


def erase_group_view(case_file):
    def change(graph):
        views = graph["variants"]
        views.remove(next(v for v in views if v["key"] == "parent:second_moment"))
    edit_graph(case_file, change)


def erase_overview_edge(case_file):
    def change(graph):
        overview = next(view for view in graph["variants"] if view["key"] == "group")
        dot = overview["dot"]
        edge = audit.DOT_EDGE.search(dot)
        assert edge is not None
        overview["dot"] = dot[:edge.start()] + dot[dot.index("\n", edge.end()) + 1:]
    edit_graph(case_file, change)


def misdirect_landing_reference(case_file):
    page = case_file("index.html")
    text = page.read_text(encoding="utf-8")
    trigger = audit.REFERENCE_TRIGGER.search(text)
    assert trigger is not None
    rendered = audit.REFERENCE_LINK.match(text, trigger.end())
    assert rendered is not None
    href = audit.html_attribute(rendered["attrs"], "href")
    assert href
    data = FIXTURE.read_json(FIXTURE.html / "-verso-data/blueprint-manifest.json")
    other = next(p["href"] for p in data["previews"]
                 if p["key"] in {"main_inequality--statement", "enough_forms--statement"} and p["href"] != href)
    changed = rendered[0].replace(f'href="{href}"', f'href="{other}"', 1)
    assert changed != rendered[0]
    page.write_text(text[:rendered.start()] + changed + text[rendered.end():], encoding="utf-8")


def swap_landing_references(case_file):
    page = case_file("index.html")
    text = page.read_text(encoding="utf-8")
    first, second = list(audit.REFERENCE_TRIGGER.finditer(text))[:2]
    assert (audit.html_attribute(first[0], "data-bp-preview-header-label")
            != audit.html_attribute(second[0], "data-bp-preview-header-label"))
    ends = []
    for trigger in (first, second):
        link = audit.REFERENCE_LINK.match(text, trigger.end())
        assert link is not None and text.startswith("</span>", link.end())
        ends.append(link.end() + len("</span>"))
    first_end, second_end = ends
    changed = (text[:first.start()] + text[second.start():second_end] + text[first_end:second.start()]
               + text[first.start():first_end] + text[second_end:])
    page.write_text(changed, encoding="utf-8")


def swap_landing_chapters(case_file):
    page = case_file("index.html")
    text = page.read_text(encoding="utf-8")
    toc = re.search(r'<ol class="section-toc">(.*?)</ol>', text, re.S)
    assert toc is not None
    chapters = audit.load_json(FIXTURE.catalog)["chapters"]
    slugs = {chapters[chapter] for chapter in ("CriticalLine", "OneSidedBound")}
    links = [m for m in re.finditer(r'<a href="([^"]+)"[^>]*>.*?</a>', toc[1], re.S)
             if m[1].partition("/#")[0] in slugs]
    assert len(links) == 2
    first, second = links
    body = toc[1]
    changed = body[:first.start()] + second[0] + body[first.end():second.start()] + first[0] + body[second.end():]
    page.write_text(text[:toc.start(1)] + changed + text[toc.end(1):], encoding="utf-8")


def wrong_tau_source(case_file):
    catalog = audit.load_json(FIXTURE.catalog)
    height = catalog["nodes"]["height_le"]
    path = case_file(catalog["chapters"][height["chapter"]] + "/index.html")
    text = path.read_text(encoding="utf-8")
    (start,) = audit.panels(text, height["decl"])
    panel = audit.element_at(text, start)
    old = f"https://github.com/{audit.TAUCETI_REPO}/blob/{audit.TAUCETI_REV}/"
    new = f"https://github.com/{audit.REPO}/blob/{audit.PUBLISHED_REV}/"
    assert panel.count(old) == 1
    edit(path, panel, panel.replace(old, new))


def erase_proof_anchor(case_file):
    edit(case_file("Integral-forms-are-long/index.html"),
         'id="--informal-preview-long_forms--proof"',
         'id="--informal-preview-long_forms--proof-missing"')


def find_figure(document, key):
    matches = [match for match in audit.FIGURE_MARKUP.finditer(document)
               if audit.html_attribute(match["attrs"], "id") == f"grh-figure-{key}"]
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


def group_span(markup, opening, index=0):
    """Start and end of the index-th balanced <g> element that starts with `opening`."""
    starts = [i for i in range(len(markup)) if markup.startswith(opening, i)]
    start = starts[index]
    depth = 0
    for tag in re.finditer(r"<g\b|</g>", markup[start:]):
        depth += 1 if tag[0] == "<g" else -1
        if depth == 0:
            return start, start + tag.end()
    raise AssertionError(opening)


def edit_math_label(figure, label, change):
    # Keep data-label, <desc> and the caption intact: the audits must read what is painted.
    start, end = group_span(figure, f'<g class="grh-math" data-label="{html.escape(label, quote=False)}"')
    changed = change(figure[start:end])
    assert changed != figure[start:end], label
    return figure[:start] + changed + figure[end:]


def edit_math_part(markup, cls, change, index=0):
    start, end = group_span(markup, f'<g class="{cls}"', index)
    return markup[:start] + change(markup[start:end]) + markup[end:]


def invert_fraction(markup):
    (ns, ne), (ds, de) = group_span(markup, '<g class="grh-num"'), group_span(markup, '<g class="grh-den"')
    inner = lambda s, e: markup[markup.index(">", s) + 1:e - len("</g>")]
    num, den = inner(ns, ne), inner(ds, de)
    return (markup[:ns] + '<g class="grh-num">' + den + "</g>" + markup[ne:ds]
            + '<g class="grh-den">' + num + "</g>" + markup[de:])


def erase_paths(markup):
    return re.sub(r"<path\b[^>]*/>", "", markup)


def demote_part(markup):
    return re.sub(r'^<g class="[^"]+"', "<g", markup)


def drop_script(markup):
    # Same runs, same reading; only the script returns to its base's baseline.
    return re.sub(r"matrix\(1,0,0,1,([-0-9.]+),[-0-9.]+\)", r"matrix(1,0,0,1,\1,0)", markup, count=1)


def lower_numerator(markup):
    # Same runs, same reading; only the numerator moves below its rule.
    return re.sub(r"matrix\(1,0,0,1,([-0-9.]+),[-0-9.]+\)", r"matrix(1,0,0,1,\1,-40)", markup, count=1)


def drop_runs(markup):
    return re.sub(r"<text\b[^>]*>.*?</text>", "", markup, flags=re.S)


CONNECTOR = r'<path d="M[-0-9.]+ [-0-9.]+ L[-0-9.]+ [-0-9.]+ L[-0-9.]+ [-0-9.]+ L([-0-9.]+) [-0-9.]+"[^>]*stroke="rgb\(115,134,160\)" stroke-width="2"[^>]*/>'


def drop_inverse_connector(figure):
    wires = list(re.finditer(CONNECTOR, figure))
    assert len(wires) == 2, wires
    return figure[:wires[1].start()] + figure[wires[1].end():]


def push_arrow_into_product(figure):
    # Move both connector ends and their arrowheads 30 units left, into the label's text.
    tip = re.search(CONNECTOR, figure)[1]
    return figure.replace(f"{tip} ", f"{float(tip) - 30:.4f} ")


STOP = "stop at 2/b^{2} = 1/32"
RATIO = "(V + 2δ)/d_T"
MISSING = "d_T − n ≤ 4d_T/b^{2}"
NORM = "‖ι(det u)‖_ℓ ≥ ℓ^{−e(ℓ)}"
# The norm as the earlier one-line formula drew it: same reading, unstretched bars.
FLAT_NORM = ('<text text-anchor="middle" dominant-baseline="central" transform="scale(1,-1)" '
             'xml:space="preserve" font-family="GRH Figure Sans, Liberation Sans, Arial, DejaVu Sans, sans-serif" '
             'font-weight="bold" font-size="30" fill="rgb(24,38,59)"><tspan>‖ι(det u)‖</tspan>'
             '<tspan baseline-shift="-0.24em" font-size="0.78em">ℓ</tspan><tspan> ≥ ℓ</tspan>'
             '<tspan baseline-shift="0.44em" font-size="0.78em">−e(ℓ)</tspan></text>')
UPPER = "M − (n/d_T)mR + E_AB"
TURNS = "m^{2} turns · one per square"
PHI = "Φ_q(1) = (G_q(s)/s)′|_s=1"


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
    ("long-forms", "inverse ratio no longer joins the product", r"ratio panel 'Z\(1\) / Z\(ξ_ι\)' must connect to Pointwise product = 1",
     drop_inverse_connector),
    ("long-forms", "product arrow runs into its text", r"must stop 4 units clear of the product's text",
     push_arrow_into_product),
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
     lambda f: edit_math_label(f, PHI, lambda m: edit_math_part(m, "grh-den", drop_runs))),
    ("prime-remainders", "evaluation bar erased with its label intact", r"MathBox .*evaluation bar needs a painted bar",
     lambda f: edit_math_label(f, PHI, lambda m: edit_math_part(m, "grh-bar", erase_paths))),
    ("prime-remainders", "evaluation point no longer a subscript", r"removable singularity SVG subscript/superscript runs|painted label 3.*\|s=1",
     lambda f: edit_math_label(f, PHI, lambda m: edit_math_part(m, "grh-sub", demote_part, index=2))),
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


def change_wave3(key, mutate, case_file):
    edit_figure(case_file(WAVE3_PAGES[key]), key, mutate)


# The stacked stopping allowance in `greedy-translates`. Each mutation keeps its data-label.
STOP_CASES = (
    ("stop fraction inverted with its label intact", r"MathBox 'stop at 2/b\^\{2\} = 1/32' paints 'stopatb\^\{2\}/2=1/32'",
     lambda m: invert_fraction(m)),
    ("stop fraction rule erased", r"MathBox 'stop at 2/b\^\{2\} = 1/32' paints 'stopat2b\^\{2\}=1/32'",
     lambda m: edit_math_part(m, "grh-rule", erase_paths)),
    ("stop fraction rule given a black outline", r"rule must be fill-only",
     lambda m: edit_math_part(m, "grh-rule", lambda g: g.replace("<path ", '<path stroke="black" ', 1))),
    ("stop denominator hidden with its reading intact", r"hidden painted part",
     lambda m: edit_math_part(m, "grh-den", lambda g: g.replace("<g ", '<g display="none" ', 1))),
    ("stop exponent flattened", r"MathBox 'stop at 2/b\^\{2\} = 1/32' paints 'stopat2/b2=1/32'",
     lambda m: edit_math_part(m, "grh-sup", demote_part)),
    ("stop numerator moved below its rule", r"MathBox 'stop at 2/b\^\{2\} = 1/32': numerator must sit above its rule",
     lambda m: edit_math_part(m, "grh-num", lower_numerator)),
)


# Wave 5. Semantic mutations change the painted runs and the data-label alike, so the figure stays
# self-consistent and only the independent reconstruction in audit_wave5 can reject it.
PRIME_SUMS_PAGE = "Prime-sums-and-the-main-amount/index.html"
COLENGTH_PAGE = "Colength-and-heights/index.html"
INK_FILL, AMBER_FILL = 'fill="rgb(24,38,59)"', 'fill="rgb(143,74,22)"'


def run_text(markup, old, new, index=0):
    """Replace the text of the index-th painted run that reads `old`."""
    runs = [m for m in re.finditer(r"(<text\b[^>]*>)([^<]*)(</text>)", markup) if m[2] == old]
    run = runs[index]
    return markup[:run.start(2)] + new + markup[run.end(2):]


def restate(page, key, label, new_label, change):
    """Edit one MathBox label's painted parts with `change` and its data-label to `new_label`."""
    def edit(figure):
        old_attr = f'data-label="{html.escape(label, quote=False)}"'
        start, end = group_span(figure, f'<g class="grh-math" {old_attr}')
        changed = change(figure[start:end]).replace(old_attr, f'data-label="{html.escape(new_label, quote=False)}"', 1)
        assert changed != figure[start:end], label
        return figure[:start] + changed + figure[end:]
    return lambda case_file: edit_figure(case_file(page), key, edit)


def drop_group(markup, cls, index=0):
    start, end = group_span(markup, f'<g class="{cls}"', index)
    return markup[:start] + markup[end:]


def swap_math_labels(page, key, first, second):
    """Swap two MathBox labels in the drawing order, each keeping the other's position."""
    def swap(figure):
        (a, b) = group_span(figure, f'<g class="grh-math" data-label="{html.escape(first, quote=False)}"')
        (c, d) = group_span(figure, f'<g class="grh-math" data-label="{html.escape(second, quote=False)}"')
        assert b <= c
        return figure[:a] + figure[c:d] + figure[b:c] + figure[a:b] + figure[d:]
    return lambda case_file: edit_figure(case_file(page), key, swap)


def edit_cancel_connector(change):
    def edit(figure):
        line = re.search(r'<path d="M(-?[0-9.]+) (-?[0-9.]+) L(-?[0-9.]+) (-?[0-9.]+)" fill="none" '
                         r'stroke="rgb\(143,74,22\)"', figure)
        return figure[:line.start()] + change(line) + figure[line.end():]
    return lambda case_file: edit_figure(case_file(PRIME_SUMS_PAGE), "remainder-terms", edit)


def shift_cancel_connector(dx, dy_top, dy_bottom):
    return edit_cancel_connector(lambda m: m[0].replace(
        f"M{m[1]} {m[2]} L{m[3]} {m[4]}",
        f"M{float(m[1]) + dx:.4f} {float(m[2]) + dy_top:.4f} L{float(m[3]) + dx:.4f} {float(m[4]) + dy_bottom:.4f}"))


def drop_path(page, key, pattern, index=0):
    def edit(figure):
        path = list(re.finditer(pattern, figure))[index]
        return figure[:path.start()] + figure[path.end():]
    return lambda case_file: edit_figure(case_file(page), key, edit)


def edit_prose(page, key, tag, old, new):
    return lambda case_file: edit_figure(case_file(page), key, lambda figure: change_figure_prose(figure, tag, old, new))


def swap_module_labels(case_file):
    def swap(figure):
        figure = change_painted_label(figure, "rows in N", "rows in X")
        figure = change_painted_label(figure, "rows in P", "rows in N")
        return change_painted_label(figure, "rows in X", "rows in P")
    edit_figure(case_file(COLENGTH_PAGE), "colength-family", swap)


def move_failing_row_paint(markup):
    markup = edit_math_part(markup, "grh-mrow", lambda row: row.replace(AMBER_FILL, INK_FILL), 0)
    return edit_math_part(markup, "grh-mrow", lambda row: row.replace(INK_FILL, AMBER_FILL), 1)


def swap_matrix_rows(markup):
    (a, b), (c, d) = group_span(markup, '<g class="grh-mrow"', 0), group_span(markup, '<g class="grh-mrow"', 1)
    inner = lambda s, e: markup[markup.index(">", s) + 1:e - len("</g>")]
    first, second = inner(a, b), inner(c, d)
    return markup[:a] + '<g class="grh-mrow">' + second + "</g>" + markup[b:c] + '<g class="grh-mrow">' + first + "</g>" + markup[d:]


def nudge_cell(markup):
    # Slide one entry sideways inside its cell: the reading is unchanged, the column is not aligned.
    start, end = group_span(markup, '<g class="grh-cell"', 3)
    cell = markup[start:end]
    moved = re.sub(r"matrix\(1,0,0,1,([-0-9.]+),", lambda m: f"matrix(1,0,0,1,{float(m[1]) + 9:.4f},", cell, count=1)
    return markup[:start] + moved + markup[end:]


SEESAW_PAGE = "The-seesaw-identity-and-bounds-for-the-composite-lift/index.html"
STRIP_PAGE = "Zeros-on-the-critical-line/index.html"
PLACES_PAGE = "Admissible-data-and-the-target-lattice/index.html"
MATH_PAGES = {"cancellation": "The-main-inequality/index.html",
              "spanning": "Spanning-and-the-second-moment/index.html",
              "twists": "Twisted-lattices/index.html",
              "exchange": "The-determinant-lower-bound/index.html",
              "seesaw": SEESAW_PAGE,
              "critical-strip": STRIP_PAGE,
              "places": PLACES_PAGE,
              "remainder-terms": "Prime-sums-and-the-main-amount/index.html",
              "colength-family": "Colength-and-heights/index.html"}

# Stacked MathBox labels outside Wave 4. Each mutation keeps its data-label.
MATH_CASES = (
    ("cancellation", "cancellation ratio inverted with its label intact", RATIO,
     r"MathBox '\(V \+ 2δ\)/d_T' paints 'd_T/\(V\+2δ\)'", invert_fraction),
    ("cancellation", "cancellation compound numerator demoted to a plain group", RATIO,
     r"MathBox '\(V \+ 2δ\)/d_T': fraction parts", lambda m: edit_math_part(m, "grh-num", demote_part)),
    ("cancellation", "cancellation parentheses no longer stretched over n/d_T", UPPER,
     r"MathBox 'M − \(n/d_T\)mR \+ E_AB': delimiter .* must stretch over its body",
     lambda m: re.sub(r"matrix\(1,0,0,[0-9.]+,0,0\)", "matrix(1,0,0,1,0,0)", m)),
    ("cancellation", "cancellation main amount painted amber", UPPER,
     r"SVG label 'M − \(n/d_T\)mR \+ E_AB' must paint M teal",
     lambda m: m.replace('fill="rgb(17,107,102)"', 'fill="rgb(143,74,22)"', 1)),
    ("spanning", "spanning missing-dimension fraction inverted", MISSING,
     r"MathBox 'd_T − n ≤ 4d_T/b\^\{2\}' paints 'd_T−n≤b\^\{2\}/4d_T'", invert_fraction),
    ("spanning", "spanning exponent flattened", MISSING,
     r"MathBox 'd_T − n ≤ 4d_T/b\^\{2\}' paints 'd_T−n≤4d_T/b2'",
     lambda m: edit_math_part(m, "grh-sup", demote_part)),
    ("twists", "twist exponent set on the baseline", NORM,
     r"MathBox '‖ι\(det u\)‖_ℓ ≥ ℓ\^\{−e\(ℓ\)\}': superscript '−e\(ℓ\)' must be smaller and raised",
     lambda m: edit_math_part(m, "grh-sup", drop_script)),
    ("twists", "twist determinant norm reverted to a one-line formula", NORM,
     r"figure twists: determinant norm needs a real SVG subscript and exponent",
     lambda m: FLAT_NORM),
    ("exchange", "exchange turn count exponent flattened", TURNS,
     r"MathBox 'm\^\{2\} turns · one per square' paints 'm2turns·onepersquare'",
     lambda m: edit_math_part(m, "grh-sup", demote_part)),
    ("exchange", "exchange turn count exponent set on the baseline", TURNS,
     r"MathBox 'm\^\{2\} turns · one per square': superscript '2' must be smaller and raised",
     lambda m: edit_math_part(m, "grh-sup", drop_script)),
    ("seesaw", "seesaw node subscript set on its base's baseline", "X_m",
     r"MathBox 'X_m': subscript 'm' must be smaller and lowered",
     lambda m: edit_math_part(m, "grh-sub", drop_script)),
    ("seesaw", "seesaw node subscript flattened into its base", "Y_0",
     r"figure seesaw: SVG label 'Y_0' occurs 0 times", lambda m: edit_math_part(m, "grh-sub", demote_part)),
    ("critical-strip", "zero-free half-plane bound's fraction inverted", "Re s > 1/2",
     r"MathBox 'Re s > 1/2' paints 'Res>2/1'", invert_fraction),
    ("critical-strip", "partner character's inverse flattened", "1 − s for χ^{−1}",
     r"MathBox '1 − s for χ\^\{−1\}' paints '1−sforχ−1'", lambda m: edit_math_part(m, "grh-sup", demote_part)),
    ("places", "a-place weight inverted", "Weight a/x_1", r"MathBox 'Weight a/x_1' paints 'Weightx_1/a'",
     invert_fraction),
    ("places", "cut-off weight's subscript flattened", "Weight a/x_1 → cut-off x_1",
     r"MathBox 'Weight a/x_1 → cut-off x_1' paints 'Weighta/x1→cut-offx_1'",
     lambda m: edit_math_part(m, "grh-sub", demote_part)),
    ("remainder-terms", "main-term quotient by φ inverted", "+B(log x/φ + c_q)",
     r"MathBox '\+B\(log x/φ \+ c_q\)' paints '\+B\(φ/logx\+c_q\)'", invert_fraction),
    ("remainder-terms", "class-1 constant's subscript set on its base's baseline", "−B(log x_1/φ + c_q)",
     r"MathBox '−B\(log x_1/φ \+ c_q\)': subscript 'q' must be smaller and lowered",
     lambda m: edit_math_part(m, "grh-sub", drop_script, 1)),
    ("colength-family", "matrix rows painted in the wrong order", "U = [[2, 1], [0, 1]]",
     r"MathBox 'U = \[\[2, 1\], \[0, 1\]\]' paints 'U=\[\[0,1\],\[2,1\]\]'", swap_matrix_rows),
    ("colength-family", "matrix entry slid out of its column", "V = [[1, −1], [0, 4]]",
     r"MathBox 'V = \[\[1, −1\], \[0, 4\]\]': matrix column 2 must be centred on one line", nudge_cell),
    ("colength-family", "matrix brackets no longer stretched over the rows", "[[2, 0], [0, 4]]",
     r"MathBox '\[\[2, 0\], \[0, 4\]\]': delimiter .* must stretch over its body",
     lambda m: re.sub(r"matrix\(1,0,0,[0-9.]+,0,0\)", "matrix(1,0,0,1,0,0)", m)),
)


def change_math_label(key, label, mutate, case_file):
    edit_figure(case_file(MATH_PAGES[key]), key, lambda figure: edit_math_label(figure, label, mutate))


def change_stop_label(mutate, case_file):
    edit_figure(case_file("Spanning-and-the-second-moment/index.html"), "greedy-translates",
                lambda figure: edit_math_label(figure, STOP, mutate))


def alter_index_coefficient(case_file):
    edit_figure(case_file("The-main-inequality/index.html"), "cancellation",
                lambda figure: change_painted_label(figure, "20 log(1 + 2b²)", "21 log(1 + 2b²)"))


def alter_spanning_fraction(case_file):
    edit_figure(case_file("Spanning-and-the-second-moment/index.html"), "spanning",
                lambda figure: change_painted_label(figure, "4d", "5d"))


def swap_place_weights(case_file):
    def swap(figure):
        # Swap the a-place weight and the selected b-place weight, each label keeping the other's
        # place. Both values still occur the right number of times, but they describe wrong rows.
        (ws, we) = group_span(figure, '<g class="grh-math" data-label="Weight a/x_1"')
        (bs, be) = group_span(figure, '<g class="grh-math" data-label="b = a/x"')
        assert we <= bs
        return figure[:ws] + figure[bs:be] + figure[we:bs] + figure[ws:we] + figure[be:]

    edit_figure(case_file(PLACES_PAGE), "places", swap)


def repaint_place_weight(case_file):
    edit_figure(case_file(PLACES_PAGE), "places",
                lambda figure: edit_math_label(figure, "Weight a/x_1",
                    lambda label: label.replace('fill="rgb(17,107,102)"', 'fill="rgb(143,74,22)"')))


def shift_place_weight(case_file):
    # The weight's centre stays inside the panel while the fraction crosses its right edge.
    edit_figure(case_file(PLACES_PAGE), "places",
                lambda figure: edit_math_label(figure, "Weight a/x_1",
                    lambda label: label.replace("<g ", '<g transform="translate(46,0)" ', 1)))


def widen_b_places(case_file):
    # Widen the b-places outline by half: it crosses the remaining places and leaves class −1.
    def widen(figure):
        outline = re.search(r'<path d="([^"]*A12[^"]*)" fill="none" stroke="rgb\(143,74,22\)"', figure)
        wide = re.sub(r"(-?[0-9.]+) (-?[0-9.]+)( |$)",
                      lambda m: f"{float(m[1]) * 1.5:.4f} {m[2]}{m[3]}", outline[1])
        return figure[:outline.start(1)] + wide + figure[outline.end(1):]
    edit_figure(case_file(PLACES_PAGE), "places", widen)


def misdirect_spine_box(case_file):
    edit_figure(case_file("index.html"), "spine",
                lambda figure: figure.replace('href="The-main-inequality/"',
                                              'href="Spanning-and-the-second-moment/"', 1))


SPINE_HEAD = (r'<path d="M(-?[0-9.]+) (-?[0-9.]+)( L-?[0-9.]+ -?[0-9.]+ L-?[0-9.]+ -?[0-9.]+ Z)" '
              r'fill="rgb\([0-9,]+\)" fill-opacity="1"/>')


def edit_spine(case_file, change):
    edit_figure(case_file("index.html"), "spine", change)


def drop_spine_arrow(case_file):
    # The last arrowhead leads from the data into the one-sided bound.
    def drop(figure):
        head = list(re.finditer(SPINE_HEAD, figure))[-1]
        return figure[:head.start()] + figure[head.end():]
    edit_spine(case_file, drop)


def push_spine_arrow(case_file):
    # Move the first arrow's tip 6 units up, into the box of the five public results.
    def push(figure):
        head = re.search(SPINE_HEAD, figure)
        moved = f'<path d="M{head[1]} {float(head[2]) + 6:.4f}{head[3]}'
        return figure[:head.start()] + moved + figure[head.start() + head[0].index('" fill'):]
    edit_spine(case_file, push)


def drop_spine_shaft(case_file):
    # Keep the first arrowhead in place while removing its vertical shaft.
    edit_spine(case_file, lambda figure: re.sub(r'<path d="M0 [0-9.]+ L0 [0-9.]+"[^>]*/>', "",
                                                figure, count=1))


def drop_lattices_route(case_file):
    # Remove all three segments together so no dangling segment remains.
    def drop(figure):
        route = r'<path d="M-(?:307|292) [-0-9.]+ L-[-0-9.]+ [-0-9.]+"[^>]*/>'
        changed, count = re.subn(route, "", figure)
        assert count == 3
        return changed
    edit_spine(case_file, drop)


# An arrow: its shaft, then its filled head.
ARROW = (r'<path d="M(?P<x1>-?[0-9.]+) (?P<y1>-?[0-9.]+) L(?P<x2>-?[0-9.]+) (?P<y2>-?[0-9.]+)" '
         r'fill="none" stroke="(?P<color>rgb\([0-9,]+\))"[^>]*/>\s*'
         r'<path d="M[-0-9. LZ]+" fill="rgb\([0-9,]+\)" fill-opacity="1"/>')


def edit_seesaw(case_file, change):
    edit_figure(case_file(SEESAW_PAGE), "seesaw", change)


def seesaw_arrow(figure, index):
    arrows = list(re.finditer(ARROW, figure))
    assert len(arrows) == 8, len(arrows)
    return arrows[index]


def shift_x(markup, dx):
    return re.sub(r"([ML])(-?[0-9.]+) ", lambda m: f"{m[1]}{float(m[2]) + dx:.4f} ", markup)


def drop_poincare_arrow(case_file):
    # The seventh arrow runs down from X_0 to Y_0.
    def drop(figure):
        arrow = seesaw_arrow(figure, 6)
        return figure[:arrow.start()] + figure[arrow.end():]
    edit_seesaw(case_file, drop)


def recolor_restriction(case_file):
    # Paint the restriction arrow, shaft and head, in the lower chain's teal.
    def recolor(figure):
        arrow = seesaw_arrow(figure, 7)
        return (figure[:arrow.start()] + arrow[0].replace("rgb(23,72,139)", "rgb(17,107,102)")
                + figure[arrow.end():])
    edit_seesaw(case_file, recolor)


def push_seesaw_arrow(case_file):
    # Move the arrow from X_0 to X_1, shaft and head, 12 units right: its tip enters X_1.
    def push(figure):
        arrow = seesaw_arrow(figure, 0)
        return figure[:arrow.start()] + shift_x(arrow[0], 12) + figure[arrow.end():]
    edit_seesaw(case_file, push)


def drop_seesaw_shaft(case_file):
    def drop(figure):
        arrow = seesaw_arrow(figure, 3)
        shaft = re.match(r"<path\b[^>]*/>\s*", arrow[0])
        return figure[:arrow.start()] + arrow[0][shaft.end():] + figure[arrow.end():]
    edit_seesaw(case_file, drop)


def swap_seesaw_map_names(case_file):
    # Each name keeps its place and colour, so it now names the other vertical arrow.
    def swap(figure):
        figure = change_painted_label(figure, ">Poincaré map<", ">swap-name-placeholder<")
        figure = change_painted_label(figure, ">Restriction<", ">Poincaré map<")
        return change_painted_label(figure, ">swap-name-placeholder<", ">Restriction<")
    edit_seesaw(case_file, swap)


def edit_strip(case_file, old, new):
    edit_figure(case_file(STRIP_PAGE), "critical-strip", lambda figure: replace_once(figure, old, new))


def mirror_strip_partner(case_file):
    # Draw the partner at 1 − s̄, the mirror image across the critical line, instead of the half-turn.
    edit_strip(case_file, '<g transform="matrix(1,0,0,1,94,-61)">', '<g transform="matrix(1,0,0,1,94,61)">')


def slide_strip_partner(case_file):
    edit_strip(case_file, '<g transform="matrix(1,0,0,1,94,-61)">', '<g transform="matrix(1,0,0,1,120,-61)">')


def bury_reflection_tail(case_file):
    # The partner and the arrowhead stay in place, but the shaft starts inside s.
    edit_strip(case_file, 'd="M-125.1829 56.2821 L', 'd="M-134 61 L')


def move_strip_pole(case_file):
    # Move the pole's cross from 1 to 1/2.
    def move(figure):
        for d in ("M200 8 L216 -8", "M200 -8 L216 8"):
            figure = replace_once(figure, f'<path d="{d}"', f'<path d="{shift_x(d + " ", -228).strip()}"')
        return figure
    edit_figure(case_file(STRIP_PAGE), "critical-strip", move)


def move_half_tick(case_file):
    edit_strip(case_file, '<g transform="matrix(1,0,0,1,-20,-37.062)">', '<g transform="matrix(1,0,0,1,-40,-37.062)">')


def move_trivial_zero(case_file):
    # Move the zero at −4 off its even spacing.
    edit_strip(case_file, '<g transform="matrix(1,0,0,1,-17,-0)">', '<g transform="matrix(1,0,0,1,-30,-0)">')


def cut_spine_side_route(case_file):
    # Remove the right side wire that carries the data up to the main inequality and the bound.
    edit_spine(case_file, lambda figure: re.sub(r'<path d="M307 [-0-9.]+ L307 [-0-9.]+"[^>]*/>', "",
                                                figure, count=1))


def bury_spine_outline(case_file):
    # Draw the first box outline after its labels: same paint, but the focus style misses it.
    def bury(figure):
        link = re.search(r'(<a class="grh-spine-link"[^>]*>)\s*(<g\b[^>]*>.*?</g>)(.*?)(</a>)', figure, re.S)
        return (figure[:link.start()] + link[1] + link[3] + link[2] + link[4] + figure[link.end():])
    edit_spine(case_file, bury)


def break_spine_mount(case_file):
    path = case_file("index.html")
    text = path.read_text(encoding="utf-8")
    match = re.search(r'<base\b[^>]*>', text)
    if match:
        path.write_text(text[:match.start()] + '<base href="/">' + text[match.end():], encoding="utf-8")
    else:
        edit(path, "</head>", '<base href="/"></head>')


def erase_spine_destination(case_file):
    edit(case_file("The-one-sided-bound-and-nonvanishing/index.html"),
         'id="--informal-preview-one_sided_bound--statement"',
         'id="--informal-preview-one_sided_bound--statement-missing"')


def remove_twists_description(case_file):
    edit_figure(case_file("Twisted-lattices/index.html"), "twists",
                lambda figure: re.sub(r"<desc\b[^>]*>.*?</desc>", "", figure, count=1, flags=re.S))


def redirect_seesaw_title(case_file):
    edit_figure(case_file("The-seesaw-identity-and-bounds-for-the-composite-lift/index.html"), "seesaw",
                lambda figure: figure.replace('aria-labelledby="grh-figure-seesaw-title"',
                                              'aria-labelledby="grh-figure-seesaw-desc"', 1))


def move_exchange_figure(case_file):
    source = case_file("The-determinant-lower-bound/index.html")
    figure = find_figure(source.read_text(encoding="utf-8"), "exchange")[0]
    edit(source, figure, "")
    edit(case_file("Blueprint-Summary/index.html"), "</body>", figure + "</body>")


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
     on("main_inequality", "realizations",
        lambda r: native(r, "proof")["ref"]["key"]["subject"]["declaration"]["object"]["context"].__setitem__("project", "Other")), None),
    ("native half-plane proof relation loses its witness",
     r"public_half_plane: displayed halfPlaneProof requirement differs",
     on("public_half_plane", "realizations", lambda r: relation(r, "proves")["requirements"][0].pop("witness")), None),
    ("Astra Reader review selection omitted",
     r"public_half_plane: Reader correspondence has no selected Astra review",
     on("public_half_plane", "realizations", lambda r: review(r).pop("selected")), None),
    ("selected Reader evidence marked stale",
     r"public_half_plane: Reader correspondence lacks current passing Astra evidence",
     on("public_half_plane", "realizations", stale_reader_evidence), None),
    ("one-lift determinant review marked stale",
     r"one_lift_height: Reader correspondence lacks current passing Astra evidence",
     on("one_lift_height", "realizations", stale_reader_evidence), None),
    ("Reader correspondence reduced to the Markdown target",
     r"public_half_plane: realizations query differs from the captured display",
     on("public_half_plane", "realizations", lambda r: relation(r)["target"].pop(0)), None),
    ("contextual docstring silently becomes a semantic target",
     r"public_rh: realizations query differs from the captured display",
     on("public_rh", "realizations", lambda r: relation(r)["target"][-1]
        .update(role="target")), None),
    ("same-origin selection mislabeled as checked by Lean",
     r"onto_up_to_colength: incorrect native classification on colength_dvd",
     None, lambda d: change_citation(d, lambda edge: edge.update(ordinaryNative=True))),
    ("comparison hash address redirected to another comparison on the same chapter",
     r"Zeros-on-the-critical-line/index.html comparison route addresses: .*missing.*halfPlaneProof",
     None, redirect_comparison_address),
    ("complete comparison controls and templates swapped within one chapter",
     r"public_dirichlet_zeros card comparison route addresses: .*missing.*public_dirichlet_zeros",
     None, swap_comparison_cards),
    ("selected review rationale erased from a comparison route",
     r"main_inequality: comparison route lacks the selected Astra review rationale",
     None, erase_rendered_review_note),
    ("displayed selected review made stale while query remains current",
     r"public_half_plane: realizations query differs from the captured display",
     None, stale_projected_reader_evidence),
    ("linked Reader reintroduced in Why not complete",
     r"main_inequality: why-not-complete must omit linked statements",
     on("main_inequality", "why-not-complete", restore_reader_explanation), None),
    ("independent Verso proof omitted from Why not complete",
     r"main_inequality: why-not-complete must omit linked statements and retain any unassessed Verso proof",
     on("main_inequality", "why-not-complete", lambda r: r["explanations"].clear()), None),
    ("Reader checkedThrough redirected to the native proof relation",
     r"public_half_plane: verso.statement checkedThrough must be", None, change_checked_through),
    ("linked Reader view presented as a direct check",
     r"public_half_plane: expected a checked Lean view, contextual docstring, and linked Reader",
     None, turn_linked_view_into_direct_check),
    ("rendered Reader menu loses its reviewed mark",
     r"main_inequality: Reader inventory must show its linked review",
     None, erase_reader_menu_mark),
    ("Lean signature slot redirected to another existing declaration",
     r"main_inequality: comparison must open its own Lean signature and rendered Markdown previews",
     None, redirect_lean_comparison_slot),
    ("both cached Lean signature layouts change the power of log b",
     r"main_inequality: attached Lean comparison preview must contain the exact owning declaration signature",
     None, alter_cached_lean_signature),
    ("retired Reader file remains in generated documents",
     r"captured document files: extra .*retired-reader.txt", None,
     lambda d: d("-verso-data/documents/retired-reader.txt").write_text("Obsolete Reader")),
    ("per-document Docstring file altered independently of manifest",
     r"long_forms: missing or changed document file for docstring.statement",
     None, corrupt_docstring_file),
    ("colength comparison loads another valid rendered Markdown statement",
     r"colength_of_det: comparison must open its own Lean signature and rendered Markdown previews",
     None, redirect_colength_comparison_markdown),
    ("Chapter 11 polar remainder loses its Docstring menu",
     r"polar_prime_remainder inventory realizations: .*missing.*docstring.statement",
     None, lambda d: edit(d("Weighted-prime-remainders-and-their-poles/index.html"),
                          'data-bp-popup-opens="bp-realization=polar_prime_remainder/docstring.statement"', 'data-bp-inert-switcher')),
    ("forward volume-ratio Reader evidence marked stale",
     r"height_volume_div: Reader correspondence lacks current passing Astra evidence",
     on("height_volume_div", "realizations", stale_reader_evidence), None),
    ("Reader comparison opens another Reader",
     r"long_forms: comparison must open its own Lean signature and rendered Markdown previews",
     None, redirect_reader_comparison),
    ("prose style retains the code font",
     r"The-main-inequality/index.html: comparison prose must wrap in the proportional text font",
     None, lambda d: edit(d("The-main-inequality/index.html"),
                          "font-family: var(--verso-text-font-family, inherit);",
                          "font-family: monospace;", count=-1)),
    ("Reader inventory button loses its accessible dialog type",
     r"long_forms: inventory button must expose its closed dialog", None,
     lambda d: edit(d("Integral-forms-are-long/index.html"),
                    'long_forms/docstring.statement" aria-haspopup="dialog"', 'long_forms/docstring.statement" aria-haspopup="menu"')),
    ("direct popup hash no longer mounts the VIR controller",
     r"VIR popup bridge lacks target.matches", None,
     lambda d: edit(d("-verso-data/Commands/page-ui-vir.mjs"), 'target.matches("button[data-bp-popup]")', "false")),
    ("later comparison fragment navigation no longer opens its route",
     r"VIR popup bridge lacks window.addEventListener", None,
     lambda d: edit(d("-verso-data/Commands/page-ui-vir.mjs"),
                    'window.addEventListener("hashchange", openHashDetails)', "void 0")),
    ("chapter drops its VIR page entry point",
     r"The-main-inequality/index.html: page must load the VIR runtime module once", None,
     lambda d: edit(d("The-main-inequality/index.html"), audit.PAGE_RUNTIME_MODULE, "missing-page-module.mjs")),
    ("page entry point no longer initializes PageUi",
     r"missing realization PageUi initialization", None,
     lambda d: edit(d(audit.PAGE_RUNTIME_MODULE), "startPageUi(blueprintPageRuntime);", "void blueprintPageRuntime;")),
    ("layer rows cannot wrap on a narrow screen",
     r"The-main-inequality/index.html: layer rows must allow", None,
     lambda d: edit(d("The-main-inequality/index.html"), ".bp_layer_show_row {\n  display: flex;\n  flex-wrap: wrap;",
                    ".bp_layer_show_row {\n  display: flex;\n  flex-wrap: nowrap;", count=-1)),
    ("cached structure Fields group points to the Extends heading",
     r"upper_chain_datum: cached Lean preview group must reference its own unique heading before hydration",
     None, mislabel_cached_structure_group),
    ("captured Markdown changed while chapter and typed statements stay intact",
     r"public_half_plane: captured Markdown text differs from its owning Lean docstring",
     None, alter_captured_markdown),
    ("requirement node changed", r"main_inequality/proof: requirement =",
     on("main_inequality", "realizations", lambda r: native(r, "proof")["ref"]["key"]["subject"]
        ["declaration"]["key"].__setitem__("node", "long_forms")), None),
    ("requirement realization-key name changed", r"main_inequality/proof: requirement =",
     on("main_inequality", "realizations", lambda r: native(r, "proof")["ref"]["key"]["subject"]
        ["declaration"]["key"].__setitem__("role", "statement")), None),
    ("same-origin citation redirects its selected statement",
     r"onto_up_to_colength: statement dependency on colength_dvd failed its exact selection",
     None, lambda d: change_citation(d, lambda edge: edge["selectedTargets"][0].update(node="height_le"))),
    ("sorryAx added to one proof", r"public_rh/proof: assumptions .*sorryAx",
     on("public_rh", "realizations", lambda r: native(r, "proof")["evidence"][0]["assumptions"].append("sorryAx")), None),
    ("adopted Markdown statement dropped", r"long_forms: realizations",
     on("long_forms", "realizations", lambda r: r["realizations"].__setitem__("realizations", [
         x for x in r["realizations"]["realizations"] if x["key"]["format"] != "docstring"])), None),
    ("source diagnostic present", r"short_span: source diagnostics",
     on("short_span", "status",
        lambda r: r["validation"].__setitem__("sourceDiagnostics", [{"code": "x"}])), None),
    ("public_rh's document substituted for public_half_plane's",
     r"public_half_plane: adopted Markdown document key",
     on("public_half_plane", "realizations", swap_document), None),
    ("same-file swap of two TwistedLattice.lean documents",
     r"index_le: adopted Markdown document key",
     on("index_le", "realizations", swap_same_file_document), None),
    ("typed list item of covolume_add_index_nonneg removed",
     r"covolume_add_index_nonneg: typed Lean panel docstring differs from its owning source",
     None, lambda d: edit_typed_list(d, "covolume_add_index_nonneg", lambda ul: ul["value"].pop())),
    ("typed list flattened to paragraphs, every word kept",
     r"covolume_add_index_nonneg: typed Lean panel docstring differs from its owning source",
     None, lambda d: edit_typed_list(d, "covolume_add_index_nonneg", flatten_typed_list)),
    ("typed chain_gram list flattened to paragraphs, every word kept",
     r"chain_gram: typed statement list items differ from the source bullets \(0 vs 2\)",
     None, lambda d: edit_typed_list(d, "chain_gram", flatten_typed_list)),
    ("chapter <li> items flattened to <p>, every word kept",
     r"chain_gram: The-determinant-lower-bound/index.html statement list items differ "
     r"from the source bullets \(0 vs 2\)", None, flatten_chapter_list),
    ("same-count move of item 2 opening phrase to item 1",
     r"covolume_add_index_nonneg: typed Lean panel docstring differs from its owning source",
     None, lambda d: edit_typed_list(d, "covolume_add_index_nonneg", move_item_boundary)),
    ("Markdown document project changed", r"public_half_plane: invalid realization metadata for docstring",
     on("public_half_plane", "realizations", lambda r: realization(r, "markdown").update(project="Other")), None),
    ("comparison preview adapter omitted", r"missing or changed comparison preview adapter", None,
     lambda d: d("-verso-data/grh-comparison-preview.mjs").write_text("")),
    ("rendered chapter pole exception s = 1 -> s = 0",
     r"public_half_plane: Zeros-on-the-critical-line/index.html statement body differs",
     None, alter_chapter_body),
    ("typed pole exception s = 1 -> s = 0", r"public_half_plane: typed statement body differs",
     None, alter_typed_body),
    ("typed signature points at unrelated code",
     r"main_inequality: typed Lean preview must contain the exact owning declaration signature",
     None, change_typed_signature),
    ("typed Fields group mislabeled as Extends",
     r"upper_chain_datum: typed declaration groups differ from chapter headings", None, change_typed_group),
    ("typed declaration source range changed",
     r"main_inequality: typed source link differs", None, change_typed_link),
    ("typed body chunk bytes no longer match the address",
     r"bodies: content revision mismatch", None,
     lambda d: edit_typed_record(d, "bodies", "public_half_plane--statement", lambda blocks: None)),
    ("adopted code override erased", r"chain_gram: adopted code override differs",
     None, change_adopted_panel),
    ("cached native panel erased",
     r"public_half_plane: 0 cached panels for LFunction_ne_zero_of_half_lt_re",
     None, erase_cached_panel),
    ("source links to the unpublished revision", r"expected leanprover-community/riemann-hypothesis@",
     None, unpublished_links),
    ("stale nested page", r"unexpected \(stale\?\) page The-main-inequality/Old/index\.html", None,
     lambda d: (d("The-main-inequality/Old").mkdir(), (d("The-main-inequality/Old/index.html"))
                .write_text("x"))),
    ("missing homepage", r"missing page index\.html", None, lambda d: d("index.html").unlink()),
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
]

FIGURE_CASES = [
    ("wrong painted index coefficient",
     r"The-main-inequality/index.html: figure cancellation: SVG label .*20 log",
     None, alter_index_coefficient),
    ("wrong painted spanning fraction",
     r"Spanning-and-the-second-moment/index.html: figure spanning: SVG label .*d_T − n ≤ 4d_T/b\^\{2\}",
     None, alter_spanning_fraction),
    ("two place weights swapped", r"figure places: SVG label order differs",
     None, swap_place_weights),
    ("place weight rendered in the other weight’s color", r"figure places: SVG weight label .*expected rgb",
     None, repaint_place_weight),
    ("two place weights swapped between boxes",
     r"figure places: 'a-places' box holds weights \['b = a/x'\], expected \['Weight a/x_1'\]",
     None, swap_place_weights),
    ("a-place fraction outside its box", r"figure places: weight 'Weight a/x_1' extends outside",
     None, shift_place_weight),
    ("b-places box widened out of class −1", r"figure places: 'b-places \(sparse\)' box must lie inside 'Class −1'",
     None, widen_b_places),
    ("spine box links to a different built chapter", r"figure spine: box 'Main inequality': chapter href .*Spanning",
     None, misdirect_spine_box),
    ("spine base URL exits the site mount", r"figure spine:.*does not resolve under /rh-bp/",
     None, break_spine_mount),
    ("spine link’s statement anchor removed", r"figure spine: box 'One-sided bound': .*has no built destination",
     None, erase_spine_destination),
    ("spine range lost from accessible name", r"figure spine: box 'Theorem C': expected accessible name",
     None, partial(edit_spine, change=lambda f: replace_once(
         f, "Chapters 7 and 8; opens Chapter 7", "Chapter 7"))),
    ("spine caption assumes a web page", r"figure spine: qualify chapter selection",
     None, partial(edit_spine, change=lambda f: replace_once(f, "In the web edition, select", "Select"))),
    ("spine arrow into the one-sided bound removed", r"figure spine: arrows lead into .*'One-sided bound': 1",
     None, drop_spine_arrow),
    ("spine arrow pushed into its box", r"figure spine: arrow into '5 public results' must point at it",
     None, push_spine_arrow),
    ("spine arrow shaft removed", r"figure spine: arrowhead at .* has no shaft",
     None, drop_spine_shaft),
    ("spine lattices route removed", r"figure spine: outgoing wires missing .*'Lattices and heights': 1",
     None, drop_lattices_route),
    ("spine side route cut", r"figure spine: connector end at .* is loose",
     None, cut_spine_side_route),
    ("spine box outline drawn after its labels",
     r"figure spine: box '5 public results': the box outline must be the link's first child",
     None, bury_spine_outline),
    ("twists SVG description removed", r"Twisted-lattices/index.html: figure twists: expected one nonempty SVG <desc>",
     None, remove_twists_description),
    ("seesaw Poincaré arrow removed", r"figure seesaw: arrows missing \[\('X_0', 'Y_0'",
     None, drop_poincare_arrow),
    ("seesaw restriction arrow painted in the lower chain's colour",
     r"figure seesaw: arrows missing \[\('X_m', 'Y_m', 'rgb\(23,72,139\)'\)\]", None, recolor_restriction),
    ("seesaw arrow pushed into its node", r"figure seesaw: arrow into 'X_1' must point at it", None,
     push_seesaw_arrow),
    ("seesaw arrow shaft removed", r"figure seesaw: arrowhead at .* has no shaft", None, drop_seesaw_shaft),
    ("seesaw map names swapped", r"figure seesaw: 'Poincaré map' must sit right of the arrow from X_0 to Y_0",
     None, swap_seesaw_map_names),
    ("reflection shaft starts inside s", r"figure critical-strip: the reflection arrow must lead",
     None, bury_reflection_tail),
    ("strip partner drawn as the mirror image 1 − s̄", r"figure critical-strip: 1 − s at .* is not the half-turn of s",
     None, mirror_strip_partner),
    ("strip partner slid along the axis", r"figure critical-strip: 1 − s at .* is not the half-turn of s",
     None, slide_strip_partner),
    ("strip pole moved to 1/2", r"figure critical-strip: the pole must be a cross at 1", None, move_strip_pole),
    ("strip tick 1/2 moved off the critical line", r"figure critical-strip: tick label '1/2' must sit just below",
     None, move_half_tick),
    ("trivial zero −4 moved off its spacing", r"figure critical-strip: trivial zeros .* evenly spaced",
     None, move_trivial_zero),
    ("seesaw SVG label points to the description", r"figure seesaw: aria-labelledby does not name its own <title>",
     None, redirect_seesaw_title),
    # Wave 5: Astra's rejections for remainder-terms (astra-039).
    ("remainder-terms cut-offs x and x_1 swapped between the class-1 remainders",
     r"figure remainder-terms: remainder of Class1,\+Batx: painted '−BR_q\(x_1\)'",
     None, swap_math_labels(PRIME_SUMS_PAGE, "remainder-terms", "+B R_q(x)", "−B R_q(x_1)")),
    ("remainder-terms first window restricted to class 1",
     r"figure remainder-terms: remainder of Alln,\+Aatx_1: painted '\+AR_q\(x_1\)'",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "+A R_1(x_1)", "+A R_q(x_1)", lambda m: run_text(m, "1", "q"))),
    ("remainder-terms first window titled as class 1",
     r"figure remainder-terms: expected one window title for \('1', 'x_1', 'A', 1\), found 0",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "All n, +A at x_1", "Class 1, +A at x_1",
                   lambda m: run_text(m, "All n,", "Class 1,"))),
    ("remainder-terms φ lost from a class-1 main term",
     r"figure remainder-terms: main term of Class1,\+Batx: painted '\+B\(logx\+c_q\)'",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "+B(log x/φ + c_q)", "+B(log x + c_q)",
                   lambda m: drop_group(drop_group(m, "grh-den"), "grh-rule")
                   .replace('<g class="grh-frac">', "<g>").replace('<g class="grh-num">', "<g>"))),
    ("remainder-terms remainder marked as cancelled",
     r"figure remainder-terms: exactly the c_q of the two class-1 windows must be painted amber",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "+B R_q(x)", "+B R_q(x)",
                   lambda m: m.replace(INK_FILL, AMBER_FILL))),
    ("remainder-terms caption drops the multiplicity at x₁",
     r"figure remainder-terms: caption missing 'These add B times",
     None, edit_prose(PRIME_SUMS_PAGE, "remainder-terms", "figcaption",
                      "subtract B times the class-1 window", "subtract the class-1 window")),
    ("remainder-terms c_1 marked as cancelled with c_q",
     r"figure remainder-terms: exactly the c_q of the two class-1 windows must be painted amber",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "+A(log x_1 + c_1)", "+A(log x_1 + c_1)",
                   lambda m: re.sub(r'fill="rgb\(24,38,59\)"([^>]*>c</text>)', r'fill="rgb(143,74,22)"\1', m))),
    ("remainder-terms c_1 dropped from the main-term column sum",
     r"figure remainder-terms: main-term column sum painted '=A\(logx_1\)\+B",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "= A(log x_1 + c_1) + B(log x − log x_1)/φ",
                   "= A(log x_1) + B(log x − log x_1)/φ",
                   lambda m: drop_group(run_text(run_text(m, "+", ""), "c", ""), "grh-sub", 1))),
    ("remainder-terms outer factor a omitted",
     r"figure remainder-terms: total remainder painted '=\[AR_1",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "= a[A R_1(x_1) + B(R_q(x) − R_q(x_1))]",
                   "= [A R_1(x_1) + B(R_q(x) − R_q(x_1))]", lambda m: run_text(m, "a[A", "[A"))),
    ("remainder-terms third window's sign flipped",
     r"figure remainder-terms: remainder of Class1,−Batx_1: painted '\+BR_q\(x_1\)'",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "−B R_q(x_1)", "+B R_q(x_1)", lambda m: run_text(m, "−B", "+B"))),
    ("remainder-terms sign left implicit",
     r"figure remainder-terms: entry 'AR_1\(x_1\)' must show its sign",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "+A R_1(x_1)", "A R_1(x_1)", lambda m: run_text(m, "+A", "A"))),
    ("remainder-terms cancellation connector moved off c_q",
     r"figure remainder-terms: the cancellation connector must run straight down through both c_q",
     None, shift_cancel_connector(-40, 0, 0)),
    ("remainder-terms cancellation connector pushed into c_q",
     r"figure remainder-terms: the cancellation connector must end just clear of each c_q",
     None, shift_cancel_connector(0, 0, -8)),
    ("remainder-terms one c_q left unmarked",
     r"figure remainder-terms: exactly the c_q of the two class-1 windows must be painted amber",
     None, restate(PRIME_SUMS_PAGE, "remainder-terms", "−B(log x_1/φ + c_q)", "−B(log x_1/φ + c_q)",
                   lambda m: m.replace(AMBER_FILL, INK_FILL))),
    ("remainder-terms caption makes a sign claim about R",
     r"figure remainder-terms: caption missing 'nothing is claimed about the sign of R.'",
     None, edit_prose(PRIME_SUMS_PAGE, "remainder-terms", "figcaption", "nothing is claimed about the sign of R.",
                      "the remainders are positive.")),
    ("remainder-terms description reverts to a raw subscript",
     r"figure remainder-terms: description must read as plain text in the TeX summary",
     None, edit_prose(PRIME_SUMS_PAGE, "remainder-terms", "desc", "times R sub q of x and", "times R_q(x) and")),
    # Wave 5: Astra's rejections for colength-family (astra-039).
    ("colength-family composite written in the reversed order",
     r"figure colength-family: the shortcut must multiply the changes in the order of ColengthDvd.trans",
     None, restate(COLENGTH_PAGE, "colength-family", "VU = diag(2, 4), det(VU) = 8", "UV = diag(2, 4), det(UV) = 8",
                   lambda m: run_text(run_text(m, "VU = diag(2, 4),", "UV = diag(2, 4),"), "det(VU) = 8", "det(UV) = 8"))),
    ("colength-family sign of V altered",
     r"figure colength-family: U, V painted as \[\[2, 1\], \[0, 1\]\], \[\[1, 1\], \[0, 4\]\]",
     None, restate(COLENGTH_PAGE, "colength-family", "V = [[1, −1], [0, 4]]", "V = [[1, +1], [0, 4]]",
                   lambda m: run_text(m, "−1", "+1"))),
    ("colength-family last stage's entry altered",
     r"figure colength-family: the stages must be U and then V applied to the rows",
     None, restate(COLENGTH_PAGE, "colength-family", "[[2, 0], [0, 4]]", "[[2, 0], [0, 2]]",
                   lambda m: run_text(m, "4", "2"))),
    ("colength-family wrong determinant on V",
     r"figure colength-family: det V painted 'detV=2'",
     None, lambda case_file: edit_figure(case_file(COLENGTH_PAGE), "colength-family",
                                         lambda figure: change_painted_label(figure, "det V = 4", "det V = 2"))),
    ("colength-family comparison claims a row of P",
     r"figure colength-family: the claim 'Row\(0,4\)∉P,since4∤2in𝒪' must name a row of UV outside P",
     None, restate(COLENGTH_PAGE, "colength-family", "Row (2, 2) ∉ P, since 4 ∤ 2 in 𝒪", "Row (0, 4) ∉ P, since 4 ∤ 2 in 𝒪",
                   lambda m: run_text(m, "Row (2, 2) ∉ P, since 4 ∤ 2 in 𝒪", "Row (0, 4) ∉ P, since 4 ∤ 2 in 𝒪"))),
    ("colength-family failed divisibility misstated",
     r"figure colength-family: the claim 'Row\(2,2\)∉P,since2∤2in𝒪'",
     None, restate(COLENGTH_PAGE, "colength-family", "Row (2, 2) ∉ P, since 4 ∤ 2 in 𝒪", "Row (2, 2) ∉ P, since 2 ∤ 2 in 𝒪",
                   lambda m: run_text(m, "Row (2, 2) ∉ P, since 4 ∤ 2 in 𝒪", "Row (2, 2) ∉ P, since 2 ∤ 2 in 𝒪"))),
    ("colength-family other order's determinant altered",
     r"figure colength-family: the comparison must state its equal determinant",
     None, restate(COLENGTH_PAGE, "colength-family", "UV = [[2, 2], [0, 4]], det(UV) = 8", "UV = [[2, 2], [0, 4]], det(UV) = 4",
                   lambda m: run_text(m, "det(UV) = 8", "det(UV) = 4"))),
    ("colength-family one passing cell also painted amber",
     r"figure colength-family: exactly the failing row must be painted amber",
     None, restate(COLENGTH_PAGE, "colength-family", "UV = [[2, 2], [0, 4]], det(UV) = 8",
                   "UV = [[2, 2], [0, 4]], det(UV) = 8",
                   lambda m: edit_math_part(m, "grh-cell", lambda cell: cell.replace(INK_FILL, AMBER_FILL), 2))),
    ("colength-family amber paint moved to a row of P",
     r"figure colength-family: exactly the failing row must be painted amber",
     None, restate(COLENGTH_PAGE, "colength-family", "UV = [[2, 2], [0, 4]], det(UV) = 8",
                   "UV = [[2, 2], [0, 4]], det(UV) = 8", move_failing_row_paint)),
    ("colength-family modules N and P swapped under the stages",
     r"figure colength-family: stage modules \['M', 'P', 'N'\], expected M, N, P", None, swap_module_labels),
    ("colength-family arrowhead of U removed",
     r"figure colength-family: arrowhead at|figure colength-family: expected two blue changes of family, found 1",
     None, drop_path(COLENGTH_PAGE, "colength-family", r'<path d="M[-0-9. ]+L[-0-9. ]+L[-0-9. ]+Z" fill="rgb\(23,72,139\)"[^>]*/>')),
    ("colength-family shortcut arrowhead removed",
     r"figure colength-family: expected one teal shortcut arrowhead, found 0",
     None, drop_path(COLENGTH_PAGE, "colength-family", r'<path d="M[-0-9. ]+L[-0-9. ]+L[-0-9. ]+Z" fill="rgb\(17,107,102\)"[^>]*/>')),
    ("colength-family caption infers the universal condition from one family",
     r"figure colength-family: caption must not claim",
     None, edit_prose(COLENGTH_PAGE, "colength-family", "figcaption", "treat one family only.",
                      "treat one family only. Hence every finite family in M is carried into P with bound 8.")),
    ("colength-family description draws a Euclidean area",
     r"figure colength-family: description must not claim",
     None, edit_prose(COLENGTH_PAGE, "colength-family", "desc", "concern this one family only.",
                      "concern this one family only. The parallelogram area grows by 8.")),
    ("exchange figure moved to a different page",
     r"Blueprint-Summary/index.html: rendered figures .*exchange.* expected authored figures",
     None, move_exchange_figure),
]


def edit_authored_reader(label, old, new, chapters):
    path = chapters / (FIXTURE.nodes[label]["chapter"] + ".lean")
    text = path.read_text(encoding="utf-8")
    start = re.search(rf'^:::(?:theorem|lemma_|definition) "{label}" .*$', text, re.M).end()
    end = text.index("\n:::", start)
    body = text[start:end]
    assert old in body, (label, old)
    path.write_text(text[:start] + body.replace(old, new, 1) + text[end:], encoding="utf-8")


def cases(nodes):
    yield Case("baseline", figures=True)
    for key, name, expect, change in WAVE3_CASES:
        yield Case(name, expect, files=partial(change_wave3, key, change), figures=True)
    for name, expect, change in STOP_CASES:
        yield Case(name, expect, files=partial(change_stop_label, change), figures=True)
    for key, name, label, expect, change in MATH_CASES:
        yield Case(name, expect, files=partial(change_math_label, key, label, change), figures=True)
    for row in CASES:
        yield Case(*row)
    for row in FIGURE_CASES:
        yield Case(*row, figures=True)
    if nodes.get("height_le", {}).get("package") == "TauCeti":
        yield Case("TauCeti source link changed to GRH", r"height_le: .*expected TauCetiProject/TauCeti@",
                   files=wrong_tau_source)
    for name, expect, change in CATALOG_CASES:
        yield Case(name, expect, catalog_change=change)
    stale_edits = {
        "public_half_plane": ("s = 1", "s = 0"),
        "public_dirichlet_zeros": ("0<\\operatorname{Re}s<1", "0\\le\\operatorname{Re}s<1"),
        "public_primitive_zeros": ("primitive Dirichlet", "Dirichlet"),
        "public_rh": ("-2,-4,-6", "-3,-4,-6"),
        "public_zeta_zeros": ("s=1", "s=0"),
        "one_sided_bound": ("128", "129"),
        "one_sided_criterion": ("\\rho\\ne 1", "\\rho\\ne 0"),
        "main_inequality": ("(\\log b)^5", "(\\log b)^6"),
        "short_span": ("(\\log b)^4", "(\\log b)^5"),
        "short_index": ("(\\log b)^3", "(\\log b)^2"),
        "enough_forms": ("1-4/b^2", "1-3/b^2"),
        "upper_chain_datum": ("3 f m n_m^2", "2 f m n_m^2"),
        "seesaw_identity": ("c\\in\\mathbb C^\\times", "c\\in\\mathbb C"),
        "good_poincare_spread": ("16b^2", "17b^2"),
        "long_forms": ("M-3S", "M-2S"),
        "exchange_identity": ("N_S^{e^2}", "N_S^{e}"),
        "chain_determinant_factorization": ("A(\\xi)^{d_T}", "A(\\xi)^{d_T+1}"),
        "one_lift_height": ("z\\le 5r", "z<5r"),
        "eventually_exists_data": ("0<\\varepsilon<1/100", "0<\\varepsilon\\le 1/100"),
        "total_remainder_eq": ("-R_{q_0}(x_1)", "+R_{q_0}(x_1)"),
        "prime_remainder_window": ("0<y\\le A", "0<y<A"),
        "integral_prime_remainder": ("\\operatorname{Re}s>1", "\\operatorname{Re}s>0"),
        "polar_prime_remainder": ("\\rho(1-\\rho)", "\\rho(\\rho-1)"),
        "height_volume_div": ("Z(\\xi_\\iota)/Z(1)", "Z(1)/Z(\\xi_\\iota)"),
        "covolume_add_index_nonneg": ("c+2\\delta", "c+\\delta"),
        "colength_of_det": ("\\det A\\mid z", "z\\mid\\det A"),
    }
    assert stale_edits.keys() == audit.AUTHORED_READERS.keys()
    for label, (old, new) in stale_edits.items():
        yield Case(f"{label} Docstring layer replaced by the authored Verso headline",
                   rf"{label}: Docstring layer must show the owning Lean docstring",
                   files=partial(swap_docstring_layer, label))
        yield Case(f"{label} Verso Reader {old} -> {new} without rebinding",
                   rf"{label}: authored Reader source changed since the bound review",
                   chapter_change=partial(edit_authored_reader, label, old, new))
        if label not in audit.PUBLIC_CONCLUSIONS:  # The five public Readers use only inline math.
            yield Case(f"{label} display changed to inline math",
                       rf"{label}: typed statement body differs from the reviewed Verso source",
                       files=lambda d, k=label: edit_typed_record(d, "bodies", k + "--statement", demote_display))
    yield Case("Verso Reader strict half-plane weakened without rebinding",
               r"public_half_plane: authored Reader source changed since the bound review",
               chapter_change=partial(edit_authored_reader, "public_half_plane", "s > 1/2", "s ≥ 1/2"))


def run_control(index):
    try:
        return run(index)
    except (AssertionError, KeyError, ValueError, StopIteration, OSError, IndexError) as error:
        return False, f"BROKEN {CASE_LIST[index].name}: {type(error).__name__} {str(error)[:160]}"


def run_mutations(jobs):
    indices = range(1, len(CASE_LIST))
    if jobs == 1:
        yield from map(run_control, indices)
    else:
        # Fork after validating the baseline to share the site and VBP query answers read-only.
        with multiprocessing.get_context("fork").Pool(jobs) as pool:
            yield from pool.imap(run_control, indices)


def main():
    global FIXTURE, CASE_LIST
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1
    can_fork = "fork" in multiprocessing.get_all_start_methods()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, default=Path("_out/site"))
    parser.add_argument("--catalog", type=Path, default=audit.CATALOG)
    parser.add_argument("--jobs", type=int, default=min(8, cpus) if can_fork else 1,
                        help="number of isolated audit workers (default: up to 8)")
    parser.add_argument("--keep-going", action="store_true",
                        help="also exercise mutations on a failing baseline, counting only new failures")
    args = parser.parse_args()
    if args.jobs < 1 or (args.jobs > 1 and not can_fork):
        parser.error("--jobs must be positive; multiple workers require fork support")
    if not (args.site / "html-multi/-verso-data/blueprint-manifest.json").is_file():
        parser.error(f"{args.site} does not contain a generated html-multi site")
    with tempfile.TemporaryDirectory(prefix="audit-spine-negative-") as temp_dir:
        FIXTURE = Fixture(args.site.resolve(), args.catalog.resolve(), Path(temp_dir))
        CASE_LIST = list(cases(FIXTURE.nodes))
        baseline_ok, message = run(0)
        print(message, flush=True)
        if not baseline_ok and not args.keep_going:
            sys.exit(1)
        results = []
        for ok, message in run_mutations(args.jobs):
            print(message, flush=True)
            results.append(ok)
    print(f"baseline {'passes' if baseline_ok else 'fails'}; {sum(results)}/{len(results)} mutations caught")
    sys.exit(0 if baseline_ok and all(results) else 1)


if __name__ == "__main__":
    main()
