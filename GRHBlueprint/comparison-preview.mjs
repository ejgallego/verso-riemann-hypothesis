import { registerPreviewHydrator } from "./Commands/preview-runtime-hydration.mjs";

const labeledHeadings = new WeakSet();
let nextLabel = 0;

// Comparison previews attach copies of the external declaration markup. Give
// each copied heading its own ID while keeping the page heading's ID intact.
registerPreviewHydrator("grhComparisonLabels", root => {
  if (!(root instanceof Element) || !root.matches(".bp_comparison_preview")) return;
  for (const section of root.querySelectorAll(".bp_external_decl_section[aria-labelledby]")) {
    const heading = section.querySelector(":scope > .bp_external_decl_section_label[id]");
    if (!heading || labeledHeadings.has(heading) ||
        heading.id !== section.getAttribute("aria-labelledby")) continue;

    let id;
    do {
      id = `grh-comparison-label-${++nextLabel}`;
    } while (root.ownerDocument.getElementById(id));
    heading.id = id;
    section.setAttribute("aria-labelledby", id);
    labeledHeadings.add(heading);
  }
});

// #614 gives each document a content-addressed file. Use only a card's
// audited Docstring statement, never a Reader file or an alternate edition.
// The visible statement already has VBP's rendered Markdown. Exclude its
// link pills and leave the original document fallback on any ambiguity.
for (const panel of document.querySelectorAll(".bp_code_panel_wrapper[data-bp-owner]")) {
  const owner = panel.dataset.bpOwner;
  const statement = document.getElementById("--informal-preview-" + owner + "--statement");
  const content = statement?.querySelector(".bp_content");
  const layer = panel.querySelector('.bp_layer[data-bp-layer="docstring"]');
  const doc = layer?.querySelector("pre[data-bp-document-file]");
  if (!content || statement.dataset.bpOwner !== owner || !doc ||
      layer.querySelector(".bp_realization_name")?.dataset.bpPopupOpens !==
        "bp-realization=" + owner + "/docstring.statement") continue;

  const body = content.cloneNode(true);
  body.querySelectorAll(".bp_card_links").forEach(el => el.remove());
  if (!body.textContent.trim() || body.querySelector("[id],button,details")) continue;
  const replace = slot => {
    if (slot.dataset.bpDocumentFile === doc.dataset.bpDocumentFile) {
      slot.closest(".bp_comparison_document")?.replaceWith(body.cloneNode(true));
    }
  };
  for (const trigger of statement.querySelectorAll("button[data-bp-popup]")) {
    const template = trigger.nextElementSibling;
    if (!(template instanceof HTMLTemplateElement)) continue;
    for (const slot of template.content.querySelectorAll("pre[data-bp-document-file]")) {
      const heading = slot.closest(".bp_comparison_side")?.querySelector(".bp_comparison_side_name");
      if (trigger.id === "bp-realization=" + owner + "/docstring.statement" ||
          heading?.textContent === "Docstring statement") replace(slot);
    }
  }
  replace(doc);
}
