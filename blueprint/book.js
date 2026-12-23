/* Folds the Lean declarations of a statement behind "Lean", so that the text of a chapter page
   reads like a book. It is a native disclosure, so keyboard, find in page and assistive technology
   treat it as such. Without this script the declarations are shown in their place. The script also
   keeps punctuation on the line of the formula it follows, and prints every page in its light
   colours. */
(function () {
  "use strict";

  function disclosure(className, words, title) {
    const details = document.createElement("details");
    details.className = className;
    const summary = document.createElement("summary");
    summary.textContent = words;
    summary.title = title;
    details.append(summary);
    return details;
  }

  function foldLean() {
    document.querySelectorAll(".bp_sbs_run > .bp_sbs > .bp_sbs_grid > .bp_sbs_formal").forEach((column) => {
      const details = disclosure("td_lean", "Lean", "The statement in Lean");
      details.append(...column.childNodes);
      column.append(details);
    });
    // Declarations attached to a proof come in an open panel of their own.
    document.querySelectorAll(".bp_sbs_run details.bp_code_panel[open]").forEach((panel) => {
      panel.open = false;
    });
  }

  // A formula is a row of pictures, and a line may break at either end of one. Keep the punctuation
  // that touches a formula on its line; the formula itself still breaks between its pieces.
  function keepPunctuation() {
    document.querySelectorAll("main .bp_math.inline").forEach((formula) => {
      const text = (node) => (node && node.nodeType === Node.TEXT_NODE ? node.data : "");
      const before = text(formula.previousSibling).match(/[(\[“‘]+$/);
      const after = text(formula.nextSibling).match(/^[.,;:!?)\]”’]+/);
      if (!before && !after) return;
      const line = document.createElement("span");
      line.className = "td_keep";
      const opening = before && formula.previousSibling.splitText(before.index);
      if (after) formula.nextSibling.splitText(after[0].length);
      const closing = after && formula.nextSibling;
      formula.before(line);
      line.append(...[opening, formula, closing].filter(Boolean));
      formula.querySelectorAll(":scope > svg ~ svg").forEach((piece) => {
        piece.before(document.createElement("wbr"));
      });
    });
  }

  // A link to a declaration opens the disclosure that holds it.
  function openTarget() {
    let id = window.location.hash.slice(1);
    try {
      id = decodeURIComponent(id);
    } catch {
      // A malformed escape: look the fragment up as it is.
    }
    const target = id && document.getElementById(id);
    const details = target && target.closest("details:is(.td_lean, .bp_code_panel):not([open])");
    if (!details) return;
    details.open = true;
    target.scrollIntoView();
  }

  // Paper is white: a page printed from the dark theme takes the light one while it is printed.
  function printLight() {
    const root = document.documentElement;
    let chosen;
    window.addEventListener("beforeprint", () => {
      chosen ??= { theme: root.getAttribute("data-theme") };
      root.setAttribute("data-theme", "light");
    });
    window.addEventListener("afterprint", () => {
      if (!chosen) return;
      if (chosen.theme === null) root.removeAttribute("data-theme");
      else root.setAttribute("data-theme", chosen.theme);
      chosen = undefined;
    });
  }

  function install() {
    foldLean();
    keepPunctuation();
    openTarget();
    printLight();
    window.addEventListener("hashchange", openTarget);
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", install);
  else install();
})();
