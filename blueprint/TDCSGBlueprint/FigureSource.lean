/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import PILeanVerso

/-!
# The source line of a figure, folded

PILean writes the source line of a figure (its declaration, fingerprint and theorem) under the
caption. `withFoldedSources` makes the generator put it in a disclosure of its own, "Source", so
that the text reads without it. The disclosure is part of the page: it needs no script.
-/

open Lean Verso Doc Verso.Genre.Manual

namespace TDCSGBlueprint.FigureSource

/-- Whether an element with these attributes is the source line of a figure. -/
def isSourceLine (attrs : Array (String × String)) : Bool :=
  attrs.contains ("class", "pilean-figure-source")

/-- `html` with each source line of a figure put in a closed disclosure "Source". -/
partial def fold : Html → Html
  | .element name attrs children =>
    let line := Html.element name attrs (fold children)
    if isSourceLine attrs then
      .element "details" #[("class", "td_source")] <| .seq #[
        .element "summary" #[("title", "The code of this figure and its theorem")] (.text "Source"),
        line]
    else line
  | .seq parts => .seq (parts.map fold)
  | html => html

/-- `impls` with the figures' source lines folded in the pages. -/
def withFoldedSources (impls : ExtensionImpls) : ExtensionImpls :=
  let figure := PILeanVerso.Block.figure.descr
  impls.insertBlock ``PILeanVerso.Block.figure { figure with
    toHtml := figure.toHtml.map fun render goI goB id data contents =>
      fold <$> render goI goB id data contents }

end TDCSGBlueprint.FigureSource
