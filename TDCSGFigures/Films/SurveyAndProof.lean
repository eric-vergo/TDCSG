/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film
import TDCSGFigures.Films.SurveyAndProof.CriticalMap
import TDCSGFigures.Films.SurveyAndProof.SentenceToProof

/-!
# The films of the chapters "What else is known" and "Checking the proof"

*The map of critical radii* and *From a sentence to its proof* (`notes/storyboards.md`).
-/

namespace TDCSGFigures.Films.SurveyAndProof

/-- The films of this part, in the order of the page. -/
def films : List Film := [
  { name := "critical-map", scene := criticalMap
    caption := "The order $n$ of the turns goes to the right, and the radius $r$ upward from \
      $r = 1$, where the two disks touch. A filled point is an exact value and the flat bar an \
      interval between two bounds, both proved in Lean. An open ring is a value found by \
      computation, from arXiv:2302.12950, with no proof. Order 6 has no critical radius: that \
      group is finite for every $r$. Only whole orders have a meaning: between them the curves \
      lead the eye. Both curves are proved bounds, the lower one for \
      every order that has a critical radius, the upper one from order 25 on." },
  { name := "sentence-to-proof", scene := sentenceToProof
    caption := "Each ring or box in the tree is a theorem of the Lean proof, and a line down \
      leads to a theorem that it uses. Only some of the theorems are drawn. The small pictures \
      are those of the chapters. Which words go with which symbols, the places of the marks and \
      the lines down to Mathlib are an illustration. The last picture is the source of the claim, \
      without its opening lines, its comments and the word that marks the missing proof, and with \
      other line breaks." } ]

end TDCSGFigures.Films.SurveyAndProof
