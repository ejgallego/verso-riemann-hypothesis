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
