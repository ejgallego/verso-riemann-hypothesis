// #614 gives each document a content-addressed file. Use only a card's
// audited Docstring statement, never a Reader file or an alternate edition.
// Reuse the visible statement only when it renders the adopted Markdown.
// Exclude link pills and keep the original document on any ambiguity.
for (const panel of document.querySelectorAll(".bp_code_panel_wrapper[data-bp-owner]")) {
  const owner = panel.dataset.bpOwner;
  // Only a declaration whose docstring supplies this card's headline has
  // VBP's adoption marker. A secondary Docstring layer alone is insufficient.
  const adopted = panel.querySelectorAll(
    '.bp_layer[data-bp-layer="lean"] .bp_external_decl_docstring_adopted'
  );
  const docstringLed = adopted.length === 1 &&
    adopted[0].querySelector(":scope > .bp_external_decl_adopted_note");

  const statement = document.getElementById("--informal-preview-" + owner + "--statement");
  const content = statement?.querySelector(".bp_content");
  const layer = panel.querySelector('.bp_layer[data-bp-layer="docstring"]');
  const doc = layer?.querySelector("pre[data-bp-document-file]");
  if (!content || statement.dataset.bpOwner !== owner || !doc ||
      layer.querySelector(".bp_realization_name")?.dataset.bpPopupOpens !==
        "bp-realization=" + owner + "/docstring.statement") continue;

  const body = docstringLed ? content.cloneNode(true) : null;
  if (body) {
    body.querySelectorAll(".bp_card_links").forEach(el => el.remove());
    if (!body.textContent.trim() || body.querySelector("[id],button,details")) continue;
  }
  const formatDocstring = slot => {
    if (slot.dataset.bpDocumentFile !== doc.dataset.bpDocumentFile) return;
    const figure = slot.closest(".bp_comparison_document");
    if (body) figure?.replaceWith(body.cloneNode(true));
    // Keep the original file and its loader. Only wrap its lines as prose.
    else figure?.classList.add("bp_comparison_document_prose");
  };
  for (const trigger of statement.querySelectorAll("button[data-bp-popup]")) {
    const template = trigger.nextElementSibling;
    if (!(template instanceof HTMLTemplateElement)) continue;
    for (const slot of template.content.querySelectorAll("pre[data-bp-document-file]")) {
      const heading = slot.closest(".bp_comparison_side")?.querySelector(".bp_comparison_side_name");
      if (trigger.id === "bp-realization=" + owner + "/docstring.statement" ||
          heading?.textContent === "Docstring statement") formatDocstring(slot);
    }
  }
  formatDocstring(doc);
}
