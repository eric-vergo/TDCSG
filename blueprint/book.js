/* Where a statement and its Lean code share one column, folds the Lean code behind "Lean". It is a
   native disclosure, so keyboard, find in page and assistive technology treat it as such. Where the
   two stand side by side the code is always shown, as it is everywhere without this script. The
   script also keeps punctuation on the line of the formula it follows and the title's hyphenated
   words on one line, and prints every page in its light colours. */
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

  // The stylesheet lays the columns out by the width of the statement and says so in `--td-pair`.
  // Side by side, every Lean disclosure is open; in one column it is as the reader left it, or open
  // when it holds the declaration a link landed on. The layout of a printed page changes nothing.
  function followLayout() {
    const opened = new WeakMap(); // what the reader opened, kept while the columns are side by side
    let printing = false;
    const apply = (details) => {
      const grid = details.closest(".bp_sbs_grid");
      const pair = getComputedStyle(grid).getPropertyValue("--td-pair").trim() === "1";
      if (printing || pair === opened.has(details)) return;
      if (pair) {
        opened.set(details, details.open);
        details.open = true;
      } else {
        details.open = opened.get(details) || details.querySelector(":target") !== null;
        opened.delete(details);
      }
    };
    const all = [...document.querySelectorAll("main .bp_sbs_run .td_lean")];
    all.forEach(apply);
    window.addEventListener("beforeprint", () => { printing = true; });
    window.addEventListener("afterprint", () => {
      printing = false;
      all.forEach(apply);
    });
    if (!window.ResizeObserver) return;
    // With the next frame: a change of height inside the callback would be reported as an error.
    const observer = new ResizeObserver((entries) => requestAnimationFrame(() => {
      entries.forEach((entry) => entry.target.querySelectorAll(".td_lean").forEach(apply));
    }));
    document.querySelectorAll("main .bp_sbs_run").forEach((run) => observer.observe(run));
  }

  // A line of the title does not break inside a word such as "Two-Disk".
  function keepTitleWords() {
    document.querySelectorAll("main .titlepage > h1").forEach((title) => {
      [...title.childNodes].filter((node) => node.nodeType === Node.TEXT_NODE).forEach((node) => {
        node.replaceWith(...node.data.split(/(\S+-\S+)/).map((words, i) => {
          if (i % 2 === 0) return words;
          const whole = document.createElement("span");
          whole.className = "td_keep";
          whole.textContent = words;
          return whole;
        }));
      });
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
    followLayout();
    keepTitleWords();
    keepPunctuation();
    openTarget();
    printLight();
    window.addEventListener("hashchange", openTarget);
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", install);
  else install();
})();
