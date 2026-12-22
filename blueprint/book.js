/* Folds the reference matter of a chapter page, so that the text reads like a book: the Lean
   declarations of a statement go behind "Lean", and the source line of a figure behind "Source".
   Both are native disclosures, so keyboard, find in page and assistive technology treat them as
   such. Without this script everything they hold is shown in its place. It also keeps
   punctuation on the line of the formula it follows. */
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

  function foldSources() {
    document.querySelectorAll("main .pilean-figure .pilean-figure-source").forEach((line) => {
      const details = disclosure("td_source", "Source", "The code of this figure and its theorem");
      line.before(details);
      details.append(line);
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

  function install() {
    foldLean();
    foldSources();
    keepPunctuation();
    openTarget();
    window.addEventListener("hashchange", openTarget);
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", install);
  else install();
})();
