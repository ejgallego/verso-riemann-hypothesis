#!/usr/bin/env python3
"""Negative controls for scripts/audit_spine.py.

Every case runs the audit against a disposable copy of `_out/site` (the live
site is never modified), with mutated `vbp query` answers and/or mutated site
files. A case passes only if the audit exits nonzero AND prints the specific
expected failure, so an unrelated failure cannot satisfy it. The unmutated
copy must pass. Run from grh-blueprint/ after a clean build.
"""

import contextlib
import copy
import importlib.util
import io
import re
import shutil
import sys
import tempfile
from pathlib import Path

LIVE = Path("_out/site")
UNPUBLISHED = "1a631494858d10e38468b0b238c9cc174f89f4ae"


def load_audit():
    spec = importlib.util.spec_from_file_location("audit_spine", "scripts/audit_spine.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


WORK = Path(tempfile.mkdtemp(prefix="audit-spine-negative-"))
PRISTINE = WORK / "pristine"
shutil.copytree(LIVE, PRISTINE)
_reference = load_audit()
_reference.SITE_ROOT = PRISTINE
_answers = {}


def answer(*args):
    """Real `vbp query` answers from the pristine copy, cached."""
    if args not in _answers:
        _answers[args] = _reference.query(*args)
    return copy.deepcopy(_answers[args])


def run(name, expect=None, mutate=None, files=None):
    """Run the audit on a fresh copy; `expect` is a regex one FAIL line must match."""
    site = WORK / "case"
    shutil.rmtree(site, ignore_errors=True)
    shutil.copytree(PRISTINE, site)
    if files:
        files(site / "html-multi")
    audit = load_audit()
    audit.query = lambda *args: (mutate or (lambda a, r: r))(args, answer(*args))
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        try:
            audit.main(["--site", str(site)])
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


def swap_document(result):
    rh = answer("status", "public_rh")
    realization(result, "markdown")["value"]["documents"] = realization(rh, "markdown")["value"]["documents"]


def alter_chapter_body(html_dir):
    page = html_dir / "Zeros-on-the-critical-line/index.html"
    text = page.read_text(encoding="utf-8")
    anchor = text.index('id="--informal-preview-public_half_plane--statement"')
    body = text.index('<div class="bp_content', anchor)
    at = text.index("s = 1", body)
    page.write_text(text[:at] + "s = 0" + text[at + 5:], encoding="utf-8")


def alter_cached_body(html_dir):
    path = html_dir / "-verso-data/blueprint-html-cache.json"
    text = path.read_text(encoding="utf-8")
    key = text.index('"key": "public_half_plane--statement"') if '"key": "public_half_plane--statement"' in text \
        else text.index('"key":"public_half_plane--statement"')
    entry = text.rindex('{"html"', 0, key)
    at = text.index("s = 1", entry)
    assert at < key
    path.write_text(text[:at] + "s = 0" + text[at + 5:], encoding="utf-8")


def erase_cached_panel(html_dir):
    path = html_dir / "-verso-data/blueprint-html-cache.json"
    import json
    data = json.loads(path.read_text(encoding="utf-8"))
    for entry in data["entries"]:
        if entry["key"] == "Informal.LeanCodePreview.LFunction_ne_zero_of_half_lt_re":
            entry["html"] = ""
    path.write_text(json.dumps(data), encoding="utf-8")


def swap_same_file_document(result):
    other = answer("status", "covolume_le")
    realization(result, "markdown")["value"]["documents"] = realization(other, "markdown")["value"]["documents"]


def drop_cached_list_item(html_dir):
    import json
    path = html_dir / "-verso-data/blueprint-html-cache.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    for entry in data["entries"]:
        if entry["key"] == "covolume_add_index_nonneg--statement":
            entry["html"] = re.sub(r"<li\b.*?</li>", "", entry["html"], count=1, flags=re.S)
    path.write_text(json.dumps(data), encoding="utf-8")


def edit_cached_statement(html_dir, label, change):
    import json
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
    """Move `γ(ξ) ≠ 0,` from the start of item 2 to the end of item 1; same count, same words."""
    lead = "<code>γ(ξ) ≠ 0</code>, and "
    first_end = html.index(";</p>")
    assert lead in html[first_end:]
    html = html[:first_end] + "; <code>γ(ξ) ≠ 0</code>," + html[first_end + 1:]
    return html.replace(lead, "and ", 1)


def flatten_chapter_list(html_dir):
    page = html_dir / "Twisted-lattices/index.html"
    text = page.read_text(encoding="utf-8")
    body = _reference.statement_body(text, "covolume_add_index_nonneg")
    assert body and "<li" in body
    page.write_text(text.replace(body, list_items_to_paragraphs(body), 1), encoding="utf-8")


def unpublished_links(html_dir):
    edit(html_dir / "Zeros-on-the-critical-line/index.html", _reference.PUBLISHED_REV, UNPUBLISHED)


CASES = [
    ("empty uses response for a leaf", r"one_sided_criterion: uses answered for None",
     on("one_sided_criterion", "uses", lambda r: r.clear()), None),
    ("empty combined uses for public_rh", r"public_rh: combined uses \[\]",
     on("public_rh", "uses", lambda r: r.__setitem__("uses", [])), None),
    ("use links another existing anchor", r"public_rh: use of grh_half_plane links",
     on("public_rh", "uses", lambda r: r["uses"][0].__setitem__("href", r["uses"][1]["href"])), None),
    ("proof witness project changed", r"main_inequality/proof: witness =",
     on("main_inequality", "status",
        lambda r: native(r, "proof")[1]["declaration"]["context"].__setitem__("project", "Other")), None),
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
    ("same-count item-boundary move of `γ(ξ) ≠ 0,` from item 2 to item 1",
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
    ("source links to the unpublished revision", r"expected lsernau/grh-lean@72fead1",
     None, unpublished_links),
    ("stale nested page", r"unexpected \(stale\?\) page The-main-inequality/Old/index\.html", None,
     lambda d: ((d / "The-main-inequality/Old").mkdir(), (d / "The-main-inequality/Old/index.html")
                .write_text("x"))),
    ("missing homepage", r"missing page index\.html", None, lambda d: (d / "index.html").unlink()),
]


def main():
    try:
        results = [run("baseline")]
        results += [run(name, expect, mutate, files) for name, expect, mutate, files in CASES]
    finally:
        shutil.rmtree(WORK, ignore_errors=True)
    caught = sum(results[1:])
    print(f"baseline {'passes' if results[0] else 'FAILS'}; {caught}/{len(CASES)} mutations caught")
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()
