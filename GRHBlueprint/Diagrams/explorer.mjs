const reference = document.getElementById("grh-figure-cutoff-kernel");
if (reference) mount(reference);

function mount(reference) {
  const panel = document.createElement("section");
  panel.className = "grh-cutoff-explorer";
  panel.setAttribute("aria-label", "Explore cut-offs");
  panel.innerHTML = `
    <button type="button" aria-expanded="false" aria-controls="cutoff-options">Explore cut-offs</button>
    <div id="cutoff-options" hidden>
      <fieldset><legend>Illustrative cut-offs (x, x₁)</legend>
        <label><input type="radio" name="cutoff" value="2,4" checked> (2, 4)</label>
        <label><input type="radio" name="cutoff" value="2,5"> (2, 5)</label>
        <label><input type="radio" name="cutoff" value="3,6"> (3, 6)</label>
      </fieldset>
    </div>
    <output aria-live="polite" aria-atomic="true"></output>
    <div class="cutoff-plot"></div>`;
  reference.before(panel);
  const toggle = panel.querySelector("button");
  const controls = panel.querySelector("#cutoff-options");
  const plot = panel.querySelector(".cutoff-plot");
  const status = panel.querySelector("output");
  const images = new Map();
  let generation = 0;

  function imageFor(x, y) {
    const key = x + "-" + y;
    if (!images.has(key)) {
      const image = new Image(640, 891);
      image.style.height = "auto";
      image.alt = `The dashed kernel vanishes at ${x}; the solid kernel at ${y}. The difference is constant through ${x}, rises until ${y}, then stays zero.`;
      image.src = new URL(`preset-${key}.svg`, import.meta.url);
      images.set(key, image.decode().then(() => image).catch(error => {
        images.delete(key);
        throw error;
      }));
    }
    return images.get(key);
  }

  function reset(message = "") {
    generation++;
    reference.classList.remove("exploring");
    controls.hidden = true;
    plot.replaceChildren();
    controls.querySelector("input").checked = true;
    toggle.textContent = "Explore cut-offs";
    toggle.setAttribute("aria-expanded", "false");
    status.textContent = message;
  }

  async function select() {
    const id = ++generation;
    const [x, y] = controls.querySelector(":checked").value.split(",").map(Number);
    try {
      const image = await imageFor(x, y);
      if (id !== generation) return;
      plot.replaceChildren(image);
      reference.classList.add("exploring");
      status.textContent = `x = ${x}, x₁ = ${y}. The difference is zero for t ≥ ${y}.`;
    } catch {
      if (id !== generation) return;
      reset("The explorer could not load. The reference figure is shown.");
      toggle.focus({preventScroll: true});
    }
  }

  toggle.addEventListener("click", () => {
    if (!controls.hidden) return reset();
    controls.hidden = false;
    toggle.textContent = "Reset to reference";
    toggle.setAttribute("aria-expanded", "true");
    select();
    for (const input of controls.querySelectorAll("input")) {
      imageFor(...input.value.split(",").map(Number)).catch(() => {});
    }
  });
  controls.addEventListener("change", select);
}
