/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Fable 5.2, OpenAI GPT-6.3 Astra, Claude Opus 5.5
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSGFigures

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

set_option verso.code.warnLineLength 100

#doc (Manual) "Figures and their theorems" =>

%%%
tag := "figure-theorems"
number := false
%%%

Every figure of this site is the value of a Lean declaration of the library `TDCSGFigures`, drawn by
PILean from exact data. Under each figure a source line names that declaration
and, when the figure has one, the theorem stated here. The theorem named `_spec` writes out the
figure's items as the figure's code builds them, so a change to the figure that the theorem does not
repeat breaks the build. The theorem named `_full` states the whole value of the figure, the values
of the definitions it is built from and the statement of the `_spec` theorem. The proofs use `rfl`
and `decide +kernel`. A Boolean test in a statement gives its
specified result. Its geometric interpretation needs a separate argument. What a theorem
does not state is said at the end of its doc string: how the builders draw, the layout, the
lettering, the color values and the pixels. PILean attaches each `_full` theorem to its figure with
`figure_links`, which accepts only a theorem that determines the whole figure and which depends on
no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Two figures, {figref "extension-jump"}[] and {figref "disjoint-disks"}[], are animations. Each is drawn
from exact key frames, which its stills show; between two key frames the browser turns or slides the
drawn items about the stated centers or along the stated vectors, and that motion is not part of any
statement. The last key frame is the figure that the linked theorem states. What the other key frames
show, that the animation is made of exactly those key frames, declared moves and captions, and that
each declared turn or slide carries one key frame onto the next exactly, is stated here as a plain
theorem (`TDCSGFigures.extensionJump_keys`, `TDCSGFigures.disjointDisks_keys`). The test driver
requires that PILean's engine finds no error in any animation.

The films, which have a play button and steps, are illustrations, and no theorem on this page is about
them. Their pictures are drawn from exact numbers; where a point needs a square root that the number
field of the film does not hold, the film's module says how near the drawn point is. The facts that the
films show are checked in the data of the films (`TDCSGFigures/Data/Films/`) and in
`TDCSGTests.Films`.

The theorems are not statements of the proof, and they are not nodes of the dependency graph.

# The figures of the front page

%%%
tag := "theorems-front"
file := "Theorems-front"
%%%

{figref "radius-line-infinite"}[]: the figure `TDCSGFigures.radiusLineInfinite`
and its theorem `TDCSGFigures.radiusLineInfinite_spec`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures

/-- The proposition proved by the supplied theorem. This includes its exact statement in a
conjunction without repeating its source text. -/
abbrev specificationOf {claim : Prop} (_ : claim) : Prop := claim

open PILean PILean.Plane PILean.Exact TDCSGFigures.Early

/-- What `radiusLineInfinite` draws: the radius line, item for item, with the critical radius
`R = √(3 + φ)` on it exactly. The data are `R` (`axisR`, the square root of `3 + φ = 7/2 + √5/2`),
the rows of the two halves at heights `3/4` and `1/4`, and the axis ticks (`axisTick x`, a tick
across the axis at `x`). The items are written out in drawing order, each with its color, width,
title and link: the axis, the finite half `r < R` drawn from the open ring at `R` towards the
negative radii, the infinite half `r ≥ R` from the filled dot at `R` onwards, the ticks and their
labels `0`, `1`, `R`, `3`, and the two names. The facts hold exactly in `ℚ(√5)`:
`4 < 3 + φ < 9`, so `2 < R < 3` and the ticks are in the order drawn. Not stated: how the builders
and modifiers draw, the layout, the lettering, the style's color values and the pixels. The
infinite half is drawn thick. -/
theorem radiusLineInfinite_spec :
    axisR = .root ⟨⟨7 / 2, 1 / 2⟩⟩ ∧ finiteRow = 3 / 4 ∧ infiniteRow = 1 / 4 ∧
    radiusLineInfinite.items = #[
      Plane.Exact.segment (axisAt (.rat (-1 / 2)) 0) (axisAt (.rat (33 / 10)) 0) |>.withArrow
        |>.named "the axis of the radius r",
      Plane.Exact.segment (axisAt axisR finiteRow) (axisAt (.rat (-1 / 2)) finiteRow) |>.withArrow
        |>.role finiteRole |>.width 2.5
        |>.named "the radii r < R, at which GG₅(r) is finite"
        |>.declRef `TDCSG.CriticalRadius.finite_GG_five_iff,
      Plane.Exact.segment (axisAt axisR infiniteRow) (axisAt (.rat (33 / 10)) infiniteRow)
        |>.withArrow |>.role infiniteRole |>.width 6
        |>.named "the radii r ≥ R, at which GG₅(r) is infinite"
        |>.declRef `TDCSG.Five.infinite_GG,
      Plane.Exact.point (axisAt axisR finiteRow) |>.marker .ring |>.role finiteRole
        |>.named "R, not a radius of the finite half",
      Plane.Exact.point (axisAt axisR infiniteRow) |>.role infiniteRole
        |>.named "R, a radius of the infinite half",
      axisTick (.rat 0), axisTick (.rat 1), axisTick axisR, axisTick (.rat 3),
      Plane.Exact.label "0" (axisAt (.rat 0) 0) .below,
      Plane.Exact.label "1" (axisAt (.rat 1) 0) .below,
      Plane.Exact.label "R" (axisAt axisR 0) .below
        |>.declRef `TDCSG.CriticalRadius.criticalRadius_five,
      Plane.Exact.label "3" (axisAt (.rat 3) 0) .below,
      Plane.Exact.label "r" (axisAt (.rat (33 / 10)) 0) .right,
      Plane.Exact.label "GG₅(r) finite for r < R" (axisAt (.rat (4 / 5)) finiteRow) .above
        |>.role finiteRole,
      Plane.Exact.label "GG₅(r) infinite for r ≥ R" (axisAt (.rat (11 / 4)) infiniteRow) .above
        (some 12)
        |>.role infiniteRole] ∧
    QSqrt.lt (rat 4) threePlusPhi = true ∧ QSqrt.lt threePlusPhi (rat 9) = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `radiusLineInfinite`, the definitions it uses and the statement of
`radiusLineInfinite_spec`. -/
theorem radiusLineInfinite_full :
    radiusLineInfinite = {
      width := figureWidth
      narrowWidth := some narrowWidth
      padding := 16
      style := radiusStyle
      checks := .fail
      items := radiusLineItems true
      info := { title := "Infinite from the critical radius on" } } ∧
    (figure_pins% radiusLineInfinite) ∧ specificationOf radiusLineInfinite_spec :=
  ⟨rfl, by figure_pins, radiusLineInfinite_spec⟩

figure_links radiusLineInfinite radiusLineInfinite_full

end TDCSGFigures
```

# The figures of The chord that never repeats

%%%
tag := "theorems-chord"
file := "Theorems-chord"
%%%

{figref "critical-chord"}[]: the figure `TDCSGFigures.criticalChord`
and its theorem `TDCSGFigures.criticalChord_spec`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures

open PILean PILean.Plane PILean.Exact TDCSGFigures.Front

/-- What `criticalChord` draws, item for item, and why its records are right. The data are
`E = ζ - ζ²`, the crossing point `ζ - ζ⁴`, the centers `-1` and `1`, the radius
`R = √(3 + φ)` (`3 + φ = 7/2 + √5/2`), `φ⁻¹ = ζ + ζ⁴`, the cuts `-φ⁻¹ E = (1 - φ) E` and
`-φ⁻³ E = (3 - 2φ) E` of the chord, and the point `spokeEnd = -1 + (E + 1) ζ²` that ends the
drawn radius. The items are written out in drawing order, each with its color (a role or the
ink), its title, its width and dashes, its link to a Lean declaration and the incidences it
records. The records hold exactly in `ℚ(√5)`: `|E + 1|² = 3 + φ` and `|E - 1|² < 3 + φ` (`E` is on
the left circle and inside the right disk, so on the lens's boundary), the same for `-E` with the
sides exchanged, `|±(ζ - ζ⁴) ∓ 1|² = 3 + φ` for both crossing points and both circles,
`|spokeEnd + 1|² = 3 + φ`; `φ⁻¹` is real and between 0 and 1, so the cuts lie between `-E` and
`0` in this order and the third piece passes through `0`. Not stated: how the builders and
modifiers draw, the layout, the lettering, the style's color values and the pixels. -/
theorem criticalChord_spec :
    chordEnd = Zeta5.pow 1 - Zeta5.pow 2 ∧ crossing = Zeta5.pow 1 - Zeta5.pow 4 ∧
    leftCentre = Zeta5.ofInt (-1) ∧ rightCentre = Zeta5.ofInt 1 ∧ origin = Zeta5.zero ∧
    critical = ⟨⟨7 / 2, 1 / 2⟩⟩ ∧ phiInv = Zeta5.pow 1 + Zeta5.pow 4 ∧
    firstCut = -(phiInv * chordEnd) ∧ secondCut = -(phiInv * phiInv * phiInv * chordEnd) ∧
    spokeEnd = leftCentre + (chordEnd - leftCentre) * Zeta5.pow 2 ∧
    criticalChord.items = #[
      Plane.Exact.disk leftCentre critical |>.noFill |>.role "left" |>.named "the left circle"
        |>.describedBy "the closed disk of radius R = √(3 + φ) about −1",
      Plane.Exact.disk rightCentre critical |>.noFill |>.role "right"
        |>.named "the right circle" |>.describedBy "the closed disk of radius R = √(3 + φ) about 1",
      Plane.Exact.lens leftCentre rightCentre critical critical |>.role "lens" |>.noOutline
        |>.fillOpacity 0.12 |>.named "the lens",
      Plane.Exact.segment leftCentre spokeEnd |>.role "left" |>.width 1.5 |>.dashed
        |>.named "a radius R of the left disk"
        |>.declRef `TDCSG.CriticalRadius.criticalRadius_five,
      Plane.Exact.labelBeside "R = √(3 + φ)" leftCentre spokeEnd |>.role "left",
      Plane.Exact.segment (-chordEnd) firstCut |>.role "piece1" |>.width 5
        |>.named "the piece of word 1" |>.declRef `TDCSG.Five.word₁,
      Plane.Exact.labelBeside "1" (-chordEnd) firstCut |>.role "piece1",
      Plane.Exact.segment firstCut secondCut |>.role "piece2" |>.width 5
        |>.named "the piece of word 2" |>.declRef `TDCSG.Five.word₂,
      Plane.Exact.labelBeside "2" firstCut secondCut |>.role "piece2",
      Plane.Exact.segment secondCut chordEnd |>.role "piece3" |>.width 5
        |>.named "the piece of word 3" |>.declRef `TDCSG.Five.word₃,
      Plane.Exact.labelBeside "3" secondCut chordEnd |>.role "piece3",
      Plane.Exact.point leftCentre |>.role "left" |>.named "the center −1",
      Plane.Exact.point rightCentre |>.role "right" |>.named "the center 1",
      Plane.Exact.point origin |>.named "0" |>.incident .on "the piece of word 3",
      Plane.Exact.point chordEnd |>.role "left" |>.named "E" |>.incident .on "the left circle"
        |>.incident .on "the lens" |>.declRef `TDCSG.Five.norm_embed_pointE_add_one_sq,
      Plane.Exact.point (-chordEnd) |>.role "right" |>.named "−E"
        |>.incident .on "the right circle" |>.incident .on "the lens",
      Plane.Exact.point crossing |>.named "ζ − ζ⁴" |>.incident .on "the left circle"
        |>.incident .on "the right circle" |>.incident .on "the lens",
      Plane.Exact.point (-crossing) |>.named "ζ⁴ − ζ" |>.incident .on "the left circle"
        |>.incident .on "the right circle" |>.incident .on "the lens",
      Plane.Exact.label "−1" leftCentre .auto |>.role "left",
      Plane.Exact.label "+1" rightCentre .auto |>.role "right",
      Plane.Exact.label "0" origin .auto,
      Plane.Exact.label "E" chordEnd .auto |>.role "left" |>.italic,
      Plane.Exact.label "−E" (-chordEnd) .auto |>.role "right",
      Plane.Exact.label "ζ − ζ⁴" crossing .auto,
      Plane.Exact.label "ζ⁴ − ζ" (-crossing) .auto,
      Plane.Exact.label "left disk" ((-2 : Rat), (-9 / 10 : Rat)) |>.role "left",
      Plane.Exact.label "right disk" ((2 : Rat), (9 / 10 : Rat)) |>.role "right",
      Plane.Exact.label "lens" ((0 : Rat), (-11 / 10 : Rat)) |>.role "lens"] ∧
    (chordEnd - leftCentre).normSq = critical.radicand ∧
    QSqrt.lt (chordEnd - rightCentre).normSq critical.radicand = true ∧
    (-chordEnd - rightCentre).normSq = critical.radicand ∧
    QSqrt.lt (-chordEnd - leftCentre).normSq critical.radicand = true ∧
    (crossing - leftCentre).normSq = critical.radicand ∧
    (crossing - rightCentre).normSq = critical.radicand ∧
    (-crossing - leftCentre).normSq = critical.radicand ∧
    (-crossing - rightCentre).normSq = critical.radicand ∧
    (spokeEnd - leftCentre).normSq = critical.radicand ∧
    (phiInv.conj == phiInv) = true ∧ QSqrt.lt ⟨0, 0⟩ phiInv.realPart = true ∧
    QSqrt.lt phiInv.realPart ⟨1, 0⟩ = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `criticalChord`, the definitions it uses and the statement of
`criticalChord_spec`. -/
theorem criticalChord_full :
    criticalChord = {
      width := figureWidth
      narrowWidth := some narrowWidth
      padding := 16
      style := houseStyle
      checks := .fail
      items := Front.items
      info := { title := "The critical chord between two closed disks" } } ∧
    (figure_pins% criticalChord) ∧ specificationOf criticalChord_spec :=
  ⟨rfl, by figure_pins, criticalChord_spec⟩

figure_links criticalChord criticalChord_full

end TDCSGFigures
```

# The figures of Following the centers

%%%
tag := "theorems-lift"
file := "Theorems-lift"
%%%

{figref "unit-steps"}[]: the figure `TDCSGFigures.Lift.unitSteps`
and its theorem `TDCSGFigures.Lift.unitSteps_spec`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures.Lift

open PILean PILean.Plane PILean.Exact TDCSGFigures

/-- What `unitSteps` draws, item for item, and why its records are right. The data are the window
center `x = 1/2`, its radius `r/2 = 39/40`, the point `rimPoint = x + (39/40)(3/5, -4/5)` of its
circle that ends the drawn radius, and the unit steps `ζʲ = P(eⱼ)`. The items are written out in
drawing order, the steps and their ends by the builders `activeStep`, `inactiveStep`,
`activeEnd`, `inactiveEnd` and `endLabel`, whose definitions are stated: a step ending in the
window is solid in the color of right centers, one ending outside is dashed and faint. The steps
drawn as ending in the window are exactly those whose labels `eⱼ` pass the exact window test
`|ζʲ - 1/2|² ≤ (39/40)²` (`activeSteps = [0, 1, 4]`); `ζ` and `ζ⁴` pass it with a margin
`(39/40)² - |ζ - 1/2|²` between `0` and `0.01`, and `ζ²` (like `ζ³`) fails it. The radius ends on
the window's circle and `0` lies inside it. Not stated: how the builders and modifiers
draw, the layout, the lettering, the style's color values and the pixels. -/
theorem unitSteps_spec :
    centrePoint = (1 / 2, 0) ∧ halfRadius = 39 / 40 ∧
    rimPoint = (1 / 2 + 39 / 40 * (3 / 5), -(39 / 40 * (4 / 5))) ∧
    (∀ j, activeStep j = (Plane.Exact.segment origin (zeta j) |>.role "right" |>.width 2.5
      |>.named s!"the step from 0 to {zetaName j} = P({basisName j}), ending in the window"
      |>.declRef `TDCSG.Five.Label.proj_basis)) ∧
    (∀ j, inactiveStep j = (Plane.Exact.segment origin (zeta j) |>.faint |>.dashed
      |>.named s!"the step from 0 to {zetaName j} = P({basisName j}), ending outside the window"
      |>.declRef `TDCSG.Five.Label.proj_basis)) ∧
    (∀ j, activeEnd j = (Plane.Exact.point (zeta j) |>.role "right" |>.size 5
      |>.named s!"P({basisName j}) = {zetaName j}, label {basisName j}, weight 1"
      |>.incident .inside "the window")) ∧
    (∀ j, inactiveEnd j = (Plane.Exact.point (zeta j) |>.faint |>.marker .ring |>.size 5
      |>.named s!"P({basisName j}) = {zetaName j}, label {basisName j}, weight 1"
      |>.incident .outside "the window")) ∧
    (∀ j, endLabel j true =
      (Plane.Exact.label s!"{basisName j} ↦ {zetaName j}" (zeta j) .auto |>.role "right")) ∧
    (∀ j, endLabel j false =
      (Plane.Exact.label s!"{basisName j} ↦ {zetaName j}" (zeta j) .auto |>.faint)) ∧
    unitSteps.items = #[
      Plane.Exact.disk centrePoint halfRadius |>.role "window" |>.fillOpacity 0.07
        |>.named "the window" |>.describedBy "the closed disk |w − x| ≤ r/2, x = 1/2, r = 1.95"
        |>.declRef `TDCSG.Five.InWindow,
      Plane.Exact.segment centrePoint rimPoint |>.role "window" |>.width 1.5 |>.dashed
        |>.named "a radius r/2 = 0.975 of the window",
      Plane.Exact.labelBeside "r/2 = 0.975" centrePoint rimPoint |>.role "window",
      activeStep 0, activeStep 1, inactiveStep 2, inactiveStep 3, activeStep 4,
      activeEnd 0, activeEnd 1, inactiveEnd 2, inactiveEnd 3, activeEnd 4,
      Plane.Exact.point origin |>.role "left" |>.size 5
        |>.named "the current left center P(0) = 0, label 0, weight 0"
        |>.incident .inside "the window",
      Plane.Exact.point centrePoint |>.role "window" |>.marker .cross
        |>.named "the window center x = 1/2" |>.incident .inside "the window"
        |>.incident .on "the step from 0 to 1 = P(e₀), ending in the window",
      endLabel 0 true, endLabel 1 true, endLabel 2 false, endLabel 3 false, endLabel 4 true,
      Plane.Exact.label "0" origin .auto |>.role "left",
      Plane.Exact.label "x = 1/2" centrePoint .auto |>.role "window",
      Plane.Exact.label "window |w − x| ≤ r/2" ((6 / 5 : Rat), (-11 / 10 : Rat))
        |>.role "window"] ∧
    activeSteps = [0, 1, 4] ∧
    (39 / 40 * (3 / 5) : Rat) ^ 2 + (39 / 40 * (4 / 5)) ^ 2 = (39 / 40) ^ 2 ∧
    windowDistSq (zeta 1) = windowDistSq (zeta 4) ∧
    QSqrt.lt (windowDistSq (zeta 1)) halfRadiusSq = true ∧
    QSqrt.lt (halfRadiusSq - windowDistSq (zeta 1)) (rat (1 / 100)) = true ∧
    QSqrt.lt halfRadiusSq (windowDistSq (zeta 2)) = true ∧
    inWindow radiusSq centreX zeroLabel = true := by
  refine ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `unitSteps`, the definitions it uses and the statement of
`unitSteps_spec`. -/
theorem unitSteps_full :
    unitSteps = {
      width := figureWidth
      narrowWidth := some narrowWidth
      padding := 16
      style := partTwoStyle
      checks := .fail
      items := #[
        window,
        Plane.Exact.segment centrePoint rimPoint |>.role windowRole |>.width 1.5 |>.dashed
          |>.named "a radius r/2 = 0.975 of the window",
        Plane.Exact.labelBeside "r/2 = 0.975" centrePoint rimPoint |>.role windowRole,
        activeStep 0, activeStep 1, inactiveStep 2, inactiveStep 3, activeStep 4,
        activeEnd 0, activeEnd 1, inactiveEnd 2, inactiveEnd 3, activeEnd 4,
        Plane.Exact.point origin |>.role leftRole |>.size 5
          |>.named "the current left center P(0) = 0, label 0, weight 0"
          |>.incident .inside "the window",
        Plane.Exact.point centrePoint |>.role windowRole |>.marker .cross
          |>.named "the window center x = 1/2" |>.incident .inside "the window"
          |>.incident .on "the step from 0 to 1 = P(e₀), ending in the window",
        endLabel 0 true, endLabel 1 true, endLabel 2 false, endLabel 3 false, endLabel 4 true,
        Plane.Exact.label "0" origin .auto |>.role leftRole,
        Plane.Exact.label "x = 1/2" centrePoint .auto |>.role windowRole,
        Plane.Exact.label "window |w − x| ≤ r/2" ((6 / 5 : Rat), (-11 / 10 : Rat))
          |>.role windowRole]
      info := {
        title := "The five unit steps from the left center 0 and the window at x = 1/2" } } ∧
    (figure_pins% unitSteps) ∧ specificationOf unitSteps_spec :=
  ⟨rfl, by figure_pins, unitSteps_spec⟩

figure_links unitSteps unitSteps_full

end TDCSGFigures.Lift
```

# The figures of Walls: the floors

%%%
tag := "theorems-levels"
file := "Theorems-levels"
%%%

{figref "level-phases"}[]: the figure `TDCSGFigures.Levels.levelPhases`
and its theorem `TDCSGFigures.Levels.levelPhases_spec`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures.Levels

open PILean PILean.Plane PILean.Exact TDCSGFigures

/-- What `levelPhases` plots, and why. Its one panel holds two series of markers, in this order:
the levels of `-13, …, 9` that are not good, in grey, and the good ones, in green; each marker is
at `(m, phaseAt m)`, the rational ball center at precision `64` of the exact reduced phase
`t - ⌊t + 1/2⌋`, `t = phase/L` in `ℚ(√5)`, decided for every level drawn. The good levels among
them are exactly `-10`, `-2`, `3`, by the exact test `isGoodLevel` (`TDCSG.Five.IsGoodLevel`);
`-10` is the only good level from `-13` to `-3` and `3` the only one from `3` to `9`, so they are
the candidates for `lo` and `hi` in the range drawn, and `-2` lies in the gap between the search
ranges `m ≤ -3` and `m ≥ 3`. Not stated: the bands, lines and texts (`notes`), the axes, the
layout and the pixels. -/
theorem levelPhases_spec :
    levelPhases.panels.map (·.series) = #[#[
      .scatterOfSamples "not a wall" (notGood.map sample) (some notGoodGrey) (radius := some 3),
      .scatterOfSamples "wall" ((levels.filter good).map sample) (some goodGreen)
        (radius := some 6)]] ∧
    levels = (List.range 23).map (fun (i : Nat) => (i : Int) - 13) ∧
    sample = (fun (m : Int) => ((m : Rat), phaseAt m)) ∧
    levels.filter good = [-10, -2, 3] ∧
    notGood = [-13, -12, -11, -9, -8, -7, -6, -5, -4, -3, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9] ∧
    goodInGap = [-2] ∧ walls = [-10, 3] ∧
    (levels.filter fun m => good m && m ≤ -3) = [-10] ∧
    (levels.filter fun m => good m && 3 ≤ m) = [3] ∧
    levels.all (fun m => (reducedPhase m).isSome) = true := by
  refine ⟨by simp [levelPhases], rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `levelPhases`, the definitions it uses and the statement of
`levelPhases_spec`. -/
theorem levelPhases_full :
    levelPhases = {
      width := figureWidth
      height := 400
      title := "Phases of the floors of counter n₀ at r = 1.8, x = 0.87"
      style := houseStyle
      checks := .fail
      panels := #[{
        x := { label := "floor m of the counter n₀", domain := some (-13.5, 9.5) }
        y := { label := "phase of m modulo L, in units of L", domain := some (-0.5, 0.5) }
        series := #[
          .scatterOfSamples "not a wall" (notGood.map sample) (some notGoodGrey) (radius := some 3),
          .scatterOfSamples "wall" ((levels.filter good).map sample) (some goodGreen)
            (radius := some 6)]
        notes := #[
          .hband bandEdge 0.5 "walls",
          .hband (-0.5) (-bandEdge) "walls",
          .vband (-2.5) 2.5,
          .text ⟨-1.1, -0.2⟩ "|m| ≤ 2",
          .hline 0.5 "L/2",
          .hline (-0.5) "−L/2",
          .vline (-10),
          .vline 3,
          .text ⟨-9.8, 0.02⟩ "lo = −10",
          .text ⟨3.2, 0.02⟩ "hi = 3",
          .text ⟨-13.2, -0.2⟩ "lo is sought in m ≤ −3",
          .text ⟨3.4, -0.3⟩ "hi is sought in m ≥ 3"] }] } ∧
    (figure_pins% levelPhases) ∧ specificationOf levelPhases_spec :=
  ⟨rfl, by figure_pins, levelPhases_spec⟩

figure_links levelPhases levelPhases_full

end TDCSGFigures.Levels
```

# The figures of Boxed in

%%%
tag := "theorems-confinement"
file := "Theorems-confinement"
%%%

{figref "radius-line-finite"}[]: the figure `TDCSGFigures.radiusLineFinite`
and its theorem `TDCSGFigures.radiusLineFinite_spec`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures

open PILean PILean.Plane PILean.Exact TDCSGFigures.Early

/-- What `radiusLineFinite` draws: the radius line, item for item, with the critical radius
`R = √(3 + φ)` on it exactly. The data are `R` (`axisR`, the square root of `3 + φ = 7/2 + √5/2`),
the rows of the two halves at heights `3/4` and `1/4`, and the axis ticks (`axisTick x`, a tick
across the axis at `x`). The items are written out in drawing order, each with its color, width,
title and link: the axis, the finite half `r < R` drawn from the open ring at `R` towards the
negative radii, the infinite half `r ≥ R` from the filled dot at `R` onwards, the ticks and their
labels `0`, `1`, `R`, `3`, and the two names. The facts hold exactly in `ℚ(√5)`:
`4 < 3 + φ < 9`, so `2 < R < 3` and the ticks are in the order drawn. Not stated: how the builders
and modifiers draw, the layout, the lettering, the style's color values and the pixels. The
finite half is drawn thick. -/
theorem radiusLineFinite_spec :
    axisR = .root ⟨⟨7 / 2, 1 / 2⟩⟩ ∧ finiteRow = 3 / 4 ∧ infiniteRow = 1 / 4 ∧
    radiusLineFinite.items = #[
      Plane.Exact.segment (axisAt (.rat (-1 / 2)) 0) (axisAt (.rat (33 / 10)) 0) |>.withArrow
        |>.named "the axis of the radius r",
      Plane.Exact.segment (axisAt axisR finiteRow) (axisAt (.rat (-1 / 2)) finiteRow) |>.withArrow
        |>.role finiteRole |>.width 6
        |>.named "the radii r < R, at which GG₅(r) is finite"
        |>.declRef `TDCSG.Five.finite_GG_of_lt,
      Plane.Exact.segment (axisAt axisR infiniteRow) (axisAt (.rat (33 / 10)) infiniteRow)
        |>.withArrow |>.role infiniteRole |>.width 2.5
        |>.named "the radii r ≥ R, at which GG₅(r) is infinite"
        |>.declRef `TDCSG.CriticalRadius.infinite_GG_five,
      Plane.Exact.point (axisAt axisR finiteRow) |>.marker .ring |>.role finiteRole
        |>.named "R, not a radius of the finite half",
      Plane.Exact.point (axisAt axisR infiniteRow) |>.role infiniteRole
        |>.named "R, a radius of the infinite half",
      axisTick (.rat 0), axisTick (.rat 1), axisTick axisR, axisTick (.rat 3),
      Plane.Exact.label "0" (axisAt (.rat 0) 0) .below,
      Plane.Exact.label "1" (axisAt (.rat 1) 0) .below,
      Plane.Exact.label "R" (axisAt axisR 0) .below
        |>.declRef `TDCSG.CriticalRadius.criticalRadius_five,
      Plane.Exact.label "3" (axisAt (.rat 3) 0) .below,
      Plane.Exact.label "r" (axisAt (.rat (33 / 10)) 0) .right,
      Plane.Exact.label "GG₅(r) finite for r < R" (axisAt (.rat (4 / 5)) finiteRow) .above
        |>.role finiteRole,
      Plane.Exact.label "GG₅(r) infinite for r ≥ R" (axisAt (.rat (11 / 4)) infiniteRow) .above
        (some 12)
        |>.role infiniteRole] ∧
    QSqrt.lt (rat 4) threePlusPhi = true ∧ QSqrt.lt threePlusPhi (rat 9) = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `radiusLineFinite`, the definitions it uses and the statement of
`radiusLineFinite_spec`. -/
theorem radiusLineFinite_full :
    radiusLineFinite = {
      width := figureWidth
      narrowWidth := some narrowWidth
      padding := 16
      style := radiusStyle
      checks := .fail
      items := radiusLineItems false
      info := { title := "Finite below the critical radius" } } ∧
    (figure_pins% radiusLineFinite) ∧ specificationOf radiusLineFinite_spec :=
  ⟨rfl, by figure_pins, radiusLineFinite_spec⟩

figure_links radiusLineFinite radiusLineFinite_full

end TDCSGFigures
```

{figref "threshold-classification"}[]: the figure `TDCSGFigures.radiusThreshold` and its theorem
`TDCSGFigures.radiusThreshold_spec`, which joins the two halves at the exact critical radius.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures

open PILean PILean.Plane PILean.Exact TDCSGFigures.Early

/-- Both rays meet at the same abscissa, excluded on the finite row and included on the
infinite row. -/
theorem radiusThreshold_spec :
    axisR = .root ⟨⟨7 / 2, 1 / 2⟩⟩ ∧
    radiusThreshold.items = radiusLineItems true true ∧
    radiusThreshold.items[3]! = (Plane.Exact.point (axisAt axisR finiteRow) |>.marker .ring
      |>.role finiteRole |>.named "R, not a radius of the finite half") ∧
    radiusThreshold.items[4]! = (Plane.Exact.point (axisAt axisR infiniteRow)
      |>.role infiniteRole |>.named "R, a radius of the infinite half") := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The full value of `radiusThreshold`, the definitions it uses and the statement of
`radiusThreshold_spec`. -/
theorem radiusThreshold_full :
    radiusThreshold = { radiusLineInfinite with
      items := radiusLineItems true true
      info := { title := "Finite below R and infinite from R onward" } } ∧
    (figure_pins% radiusThreshold) ∧ specificationOf radiusThreshold_spec :=
  ⟨rfl, by figure_pins, radiusThreshold_spec⟩

figure_links radiusThreshold radiusThreshold_full

end TDCSGFigures
```

# The figures of Infinite orbits for eighths, tenths and twelfths

%%%
tag := "theorems-other-orders"
file := "Theorems-other-orders"
%%%

{figref "order-eight"}[]: the figure `TDCSGFigures.orderEight`
and its theorem `TDCSGFigures.orderEight_spec`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures

open PILean PILean.Plane PILean.Exact TDCSGFigures.Early

/-- What `orderEight` draws, item for item, and why its records are right. The data are
`p* = 1 - 2ζ + ζ² - ζ³`, `q₀ = 1 + 2ζ - 3ζ² + 3ζ³` and `q₁ = 1 - 10ζ + 13ζ² - 9ζ³` in `ℤ[ζ₈]`, drawn
at their coordinates in `ℚ(√2)` (`ζ₈ = (√2/2, √2/2)`), the centers `∓1` and the radius
`r₈ = √(10 - 5√2)`. The items are written out in drawing order; `sides8` records where a point
stands relative to the two disks and the lens, decided by `sideQ`. The facts hold exactly in
`ℚ(√2)`: `p* = (1 - √2/2, 1 - 3√2/2)` with `|p* + 1|² = 10 - 5√2` (on the left circle) and
`|p* - 1|² = 6 - 3√2 < 10 - 5√2` (inside the right disk); `q₀ = p* + 4(√2 - 1) i` and
`q₁ = p* + 4(√2 - 1)² i`, on the vertical chord through `p*`, inside both disks; every recorded
incidence is the one `sideQ` decides. That `q₀` is the image of `p*` under the seed word
`b b a b`, every disk test holding, is replayed by the orbit engine in `TDCSGFigures.Data.Early`.
Not stated: how the builders and modifiers draw, the layout, the lettering, the style's color
values and the pixels. -/
theorem orderEight_spec :
    pStar8 = ⟨#[1, -2, 1, -1]⟩ ∧ q8₀ = ⟨#[1, 2, -3, 3]⟩ ∧ q8₁ = ⟨#[1, -10, 13, -9]⟩ ∧
    radiusEight = ⟨⟨10, -5⟩⟩ ∧ (∀ k : Int, centre8 k = ⟨#[k, 0, 0, 0]⟩) ∧
    orderEight.items = #[
      Plane.Exact.disk (centre8 (-1)) radiusEight |>.noFill |>.role leftRole
        |>.named "the left circle"
        |>.describedBy "the closed disk of radius r₈ = √(10 − 5√2) about −1"
        |>.declRef `TDCSG.CriticalRadius.criticalRadius_eight_le,
      Plane.Exact.disk (centre8 1) radiusEight |>.noFill |>.role rightRole
        |>.named "the right circle"
        |>.describedBy "the closed disk of radius r₈ = √(10 − 5√2) about 1"
        |>.declRef `TDCSG.CriticalRadius.criticalRadius_eight_le,
      Plane.Exact.lens (centre8 (-1)) (centre8 1) radiusEight radiusEight |>.role lensRole
        |>.noOutline |>.fillOpacity 0.12 |>.named "the lens",
      Plane.Exact.segment (centre8 (-1)) pStar8 |>.role leftRole |>.width 1.5 |>.dashed
        |>.named "a radius r₈ of the left disk",
      Plane.Exact.labelBeside "r₈" (centre8 (-1)) pStar8 |>.role leftRole,
      Plane.Exact.line pStar8 q8₀ |>.faint |>.dashed
        |>.named "the chord p* + it, vertical through p*",
      Plane.Exact.point (centre8 (-1)) |>.role leftRole |>.named "the center −1",
      Plane.Exact.point (centre8 1) |>.role rightRole |>.named "the center 1",
      sides8 pStar8 (Plane.Exact.point pStar8 |>.role leftRole |>.named "p* = 1 − 2ζ + ζ² − ζ³"
        |>.incident .on "the chord p* + it, vertical through p*"
        |>.declRef `TDCSG.CriticalRadius.pStar_eight_mem_sphere),
      sides8 q8₀ (Plane.Exact.point q8₀ |>.named "q₀ = p* + 4(√2 − 1)i"
        |>.incident .on "the chord p* + it, vertical through p*"
        |>.declRef `TDCSG.CriticalRadius.infinite_orbit_pStar_eight),
      sides8 q8₁ (Plane.Exact.point q8₁ |>.named "q₁ = p* + 4(√2 − 1)²i"
        |>.incident .on "the chord p* + it, vertical through p*"
        |>.declRef `TDCSG.CriticalRadius.infinite_orbit_pStar_eight),
      Plane.Exact.label "−1" (centre8 (-1)) .auto |>.role leftRole,
      Plane.Exact.label "+1" (centre8 1) .auto |>.role rightRole,
      Plane.Exact.label "p*" pStar8 .right (some 10) |>.role leftRole,
      Plane.Exact.label "q₀" q8₀ .auto,
      Plane.Exact.label "q₁" q8₁ .auto,
      Plane.label "chord" ⟨(PlanePoint.toPoint pStar8).x, -37 / 20⟩ .left,
      Plane.Exact.label "left disk" ((-19 / 10 : Rat), (3 / 5 : Rat)) |>.role leftRole,
      Plane.Exact.label "right disk" ((19 / 10 : Rat), (3 / 5 : Rat)) |>.role rightRole] ∧
    (pStar8.coords8 == (⟨1, -1 / 2⟩, ⟨1, -3 / 2⟩)) = true ∧
    (q8₀.coords8 == (⟨1, -1 / 2⟩, ⟨-3, 5 / 2⟩)) = true ∧
    (q8₁.coords8 == (⟨1, -1 / 2⟩, ⟨13, -19 / 2⟩)) = true ∧
    ((centre8 (-1)).coords8 == (⟨-1, 0⟩, ⟨0, 0⟩)) = true ∧
    ((centre8 1).coords8 == (⟨1, 0⟩, ⟨0, 0⟩)) = true ∧
    (distSq pStar8.coords8 (centre8 (-1)).coords8 == ⟨10, -5⟩) = true ∧
    (distSq pStar8.coords8 (centre8 1).coords8 == ⟨6, -3⟩) = true ∧
    (sideQ (centre8 (-1)).coords8 pStar8.coords8 radiusEight.radicand == .on) = true ∧
    (sideQ (centre8 1).coords8 pStar8.coords8 radiusEight.radicand == .inside) = true ∧
    (sideQ (centre8 (-1)).coords8 q8₀.coords8 radiusEight.radicand == .inside) = true ∧
    (sideQ (centre8 1).coords8 q8₀.coords8 radiusEight.radicand == .inside) = true ∧
    (sideQ (centre8 (-1)).coords8 q8₁.coords8 radiusEight.radicand == .inside) = true ∧
    (sideQ (centre8 1).coords8 q8₁.coords8 radiusEight.radicand == .inside) = true := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `orderEight`, the definitions it uses and the statement of
`orderEight_spec`. -/
theorem orderEight_full :
    orderEight = {
      width := figureWidth
      narrowWidth := some narrowWidth
      padding := 16
      style := houseStyle
      checks := .fail
      items := orderEightItems
      info := { title := "Order 8: the critical point and its orbit on the chord" } } ∧
    (figure_pins% orderEight) ∧ specificationOf orderEight_spec :=
  ⟨rfl, by figure_pins, orderEight_spec⟩

figure_links orderEight orderEight_full

end TDCSGFigures
```

{figref "order-twelve"}[]: the figure `TDCSGFigures.orderTwelve`
and its theorem `TDCSGFigures.orderTwelve_spec`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures

open PILean PILean.Plane PILean.Exact TDCSGFigures.Early

/-- What `orderTwelve` draws, item for item, and why its records are right. The data are
`p* = -2ζ + 4ζ² - 3ζ³`, its mirror image `p̄* = 4 - 2ζ - 4ζ² + 5ζ³`, `q₀ = 2 - 4ζ² + 3ζ³` and the
direction `V = -1 - ζ + ζ³ = ζ⁵ + ζ⁶` in `ℤ[ζ₁₂]`, drawn at their coordinates in `ℚ(√3)`
(`ζ₁₂ = (√3/2, 1/2)`), the centers `∓1` and the radius `r₁₂ = √(40 - 22√3)`. The items are written
out in drawing order; `sides12` records where a point stands relative to the two disks and the
lens, decided by `sideQ`. The facts hold exactly in `ℚ(√3)`: `p* = (2 - √3, -4 + 2√3)` with
`|p* + 1|² = 40 - 22√3` (on the left circle) and `|p* - 1|² = 32 - 18√3 < 40 - 22√3` (inside the
right disk); `p̄*` is on the left circle too; `V = (-(1 + √3/2), 1/2)` and
`q₀ - p* = (14 - 8√3) V`, so `q₀` is on the chord; `q₀` is inside both disks. That `q₀` is the
image of `p*` under the seed word `b a b b a a`, every disk test holding, is replayed by the orbit
engine in `TDCSGFigures.Data.Early`. Not stated: how the builders and modifiers draw, the layout,
the lettering, the style's color values and the pixels. -/
theorem orderTwelve_spec :
    pStar12 = ⟨#[0, -2, 4, -3]⟩ ∧ pStar12Conj = ⟨#[4, -2, -4, 5]⟩ ∧ orbit12 = ⟨#[2, 0, -4, 3]⟩ ∧
    chordDir12 = #[-1, -1, 0, 1] ∧ radiusTwelve = ⟨⟨40, -22⟩⟩ ∧
    (∀ k : Int, centre12 k = ⟨#[k, 0, 0, 0]⟩) ∧
    orderTwelve.items = #[
      Plane.Exact.disk (centre12 (-1)) radiusTwelve |>.noFill |>.role leftRole
        |>.named "the left circle"
        |>.describedBy "the closed disk of radius r₁₂ = √(40 − 22√3) about −1"
        |>.declRef `TDCSG.CriticalRadius.criticalRadius_twelve_le,
      Plane.Exact.disk (centre12 1) radiusTwelve |>.noFill |>.role rightRole
        |>.named "the right circle"
        |>.describedBy "the closed disk of radius r₁₂ = √(40 − 22√3) about 1"
        |>.declRef `TDCSG.CriticalRadius.criticalRadius_twelve_le,
      Plane.Exact.lens (centre12 (-1)) (centre12 1) radiusTwelve radiusTwelve |>.role lensRole
        |>.noOutline |>.fillOpacity 0.12 |>.named "the lens",
      Plane.Exact.segment (centre12 (-1)) pStar12Conj |>.role leftRole |>.width 1.5 |>.dashed
        |>.named "a radius r₁₂ of the left disk",
      Plane.Exact.labelBeside "r₁₂" (centre12 (-1)) pStar12Conj |>.role leftRole,
      Plane.Exact.line pStar12 orbit12 |>.faint |>.dashed
        |>.named "the chord p* + uV, in the direction V = ζ⁵ + ζ⁶",
      Plane.Exact.point (centre12 (-1)) |>.role leftRole |>.named "the center −1",
      Plane.Exact.point (centre12 1) |>.role rightRole |>.named "the center 1",
      sides12 pStar12 (Plane.Exact.point pStar12 |>.role leftRole |>.size 3
        |>.named "p* = −2ζ + 4ζ² − 3ζ³"
        |>.incident .on "the chord p* + uV, in the direction V = ζ⁵ + ζ⁶"
        |>.declRef `TDCSG.CriticalRadius.pStar_twelve_mem_sphere),
      sides12 orbit12 (Plane.Exact.point orbit12 |>.size 3 |>.named "q₀ = p* + (14 − 8√3)V"
        |>.incident .on "the chord p* + uV, in the direction V = ζ⁵ + ζ⁶"
        |>.declRef `TDCSG.CriticalRadius.infinite_orbit_pStar_twelve),
      Plane.Exact.label "−1" (centre12 (-1)) .auto |>.role leftRole,
      Plane.Exact.label "+1" (centre12 1) .auto |>.role rightRole,
      Plane.Exact.label "p*" pStar12 .auto |>.role leftRole,
      Plane.Exact.label "q₀" orbit12 .auto,
      Plane.label "chord" ((PlanePoint.toPoint pStar12).lerp (PlanePoint.toPoint orbit12) (-3.5))
      .below (some 12),
      Plane.Exact.label "left disk" ((-8 / 5 : Rat), (-3 / 10 : Rat)) |>.role leftRole,
      Plane.Exact.label "right disk" ((8 / 5 : Rat), (3 / 10 : Rat)) |>.role rightRole] ∧
    (pStar12.coords12 == (⟨2, -1⟩, ⟨-4, 2⟩)) = true ∧
    (pStar12Conj.coords12 == (⟨2, -1⟩, ⟨4, -2⟩)) = true ∧
    ((CycPt.coords12 ⟨chordDir12⟩) == (⟨-1, -1 / 2⟩, ⟨1 / 2, 0⟩)) = true ∧
    ((orbit12.coords12.1 - pStar12.coords12.1) ==
      (⟨14, -8⟩ : QSqrt 3) * (CycPt.coords12 ⟨chordDir12⟩).1) = true ∧
    ((orbit12.coords12.2 - pStar12.coords12.2) ==
      (⟨14, -8⟩ : QSqrt 3) * (CycPt.coords12 ⟨chordDir12⟩).2) = true ∧
    (distSq pStar12.coords12 (centre12 (-1)).coords12 == ⟨40, -22⟩) = true ∧
    (distSq pStar12.coords12 (centre12 1).coords12 == ⟨32, -18⟩) = true ∧
    (distSq pStar12Conj.coords12 (centre12 (-1)).coords12 == ⟨40, -22⟩) = true ∧
    (sideQ (centre12 (-1)).coords12 pStar12.coords12 radiusTwelve.radicand == .on) = true ∧
    (sideQ (centre12 1).coords12 pStar12.coords12 radiusTwelve.radicand == .inside) = true ∧
    (sideQ (centre12 (-1)).coords12 orbit12.coords12 radiusTwelve.radicand == .inside) = true ∧
    (sideQ (centre12 1).coords12 orbit12.coords12 radiusTwelve.radicand == .inside) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `orderTwelve`, the definitions it uses and the statement of
`orderTwelve_spec`. -/
theorem orderTwelve_full :
    orderTwelve = {
      width := figureWidth
      narrowWidth := some narrowWidth
      padding := 16
      style := houseStyle
      checks := .fail
      items := orderTwelveItems
      info := { title := "Order 12: the critical point and its orbit on the chord" } } ∧
    (figure_pins% orderTwelve) ∧ specificationOf orderTwelve_spec :=
  ⟨rfl, by figure_pins, orderTwelve_spec⟩

figure_links orderTwelve orderTwelve_full

end TDCSGFigures
```

{figref "order-ten"}[]: the figure `TDCSGFigures.orderTen`
and its theorem `TDCSGFigures.orderTen_spec`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures

open PILean PILean.Plane PILean.Exact TDCSGFigures.Early

/-- What `orderTen` draws, item for item, and why its records are right. The data are the points
`W`, `-W`, the cuts `-φ⁻¹u` and `u` and `0` in `ℤ[ζ₁₀]`, drawn as the elements of `ℤ[ζ₅]` they are
(`ζ₁₀ = -ζ₅³`), the centers `∓1`, the radius `r₁₀ = √(4 - φ)` and the three words. The items are
written out in drawing order; `sides10` records where a point stands relative to the two disks and
the lens, decided by `exactSide`. The facts hold exactly in `ℚ(√5)`: the drawn points are
`W = √5 u = (1 + 2φ⁻¹) u` (`u = ζ₅²`, `|W|² = 5`), `-W`, `-φ⁻¹u`, `u` and `0`;
`|W + 1|² = |-W - 1|² = 4 - φ` (on the left and the right circle) and `|W - 1|² > 4 - φ`; the cut
`-φ⁻¹u` lies on the left circle as well (`|-φ⁻¹u + 1|² = 4 - φ`); `0` lies between the cuts; the
words are those of `TDCSG.Ten.word₁`, `word₂`, `word₃`. That each word carries its piece onto the
chord, every disk test holding, is replayed by the orbit engine in `TDCSGFigures.Data.Early`. Not
stated: how the builders and modifiers draw, the layout, the lettering, the style's color values
and the pixels. -/
theorem orderTen_spec :
    w10 = ⟨#[-1, -1, 1, 1]⟩ ∧ negW10 = ⟨#[1, 1, -1, -1]⟩ ∧ cut10₁ = ⟨#[0, 1, -1, 0]⟩ ∧
    cut10₂ = ⟨#[-1, 1, -1, 1]⟩ ∧ zero10 = ⟨#[0, 0, 0, 0]⟩ ∧ radiusTen = ⟨⟨7 / 2, -1 / 2⟩⟩ ∧
    (∀ k : Int, centre10 k = ⟨#[k, 0, 0, 0]⟩) ∧
    wordsTen = [[.b, .b, .aInv, .bInv], [.a, .b, .aInv, .aInv], [.a, .a, .a, .bInv, .bInv, .bInv]] ∧
    orderTenItems = #[
      Plane.Exact.disk (centre10 (-1)) radiusTen |>.noFill |>.role leftRole
        |>.named "the left circle"
        |>.describedBy "the closed disk of radius r₁₀ = √(4 − φ) about −1"
        |>.declRef `TDCSG.CriticalRadius.criticalRadius_ten_le,
      Plane.Exact.disk (centre10 1) radiusTen |>.noFill |>.role rightRole
        |>.named "the right circle"
        |>.describedBy "the closed disk of radius r₁₀ = √(4 − φ) about 1"
        |>.declRef `TDCSG.CriticalRadius.criticalRadius_ten_le,
      Plane.Exact.lens (centre10 (-1)) (centre10 1) radiusTen radiusTen |>.role lensRole
        |>.noOutline |>.fillOpacity 0.12 |>.named "the lens",
      Plane.Exact.segment negW10 cut10₁ |>.role (pieceRole 1) |>.width 5
        |>.named "the piece [−W, −φ⁻¹u] of word 1",
      Plane.Exact.labelBeside "1" negW10 cut10₁ |>.role (pieceRole 1),
      Plane.Exact.segment cut10₁ cut10₂ |>.role (pieceRole 2) |>.width 5
        |>.named "the piece [−φ⁻¹u, u] of word 2",
      Plane.Exact.labelBeside "2" cut10₁ cut10₂ |>.role (pieceRole 2),
      Plane.Exact.segment cut10₂ w10 |>.role (pieceRole 3) |>.width 5
        |>.named "the piece [u, W] of word 3",
      Plane.Exact.labelBeside "3" cut10₂ w10 |>.role (pieceRole 3),
      Plane.Exact.point (centre10 (-1)) |>.role leftRole |>.named "the center −1",
      Plane.Exact.point (centre10 1) |>.role rightRole |>.named "the center 1",
      sides10 w10 (Plane.Exact.point w10 |>.role leftRole
        |>.named "W = √5 u"),
      sides10 negW10 (Plane.Exact.point negW10 |>.role rightRole
        |>.named "−W"),
      sides10 zero10 (Plane.Exact.point zero10 |>.named "0"
        |>.incident .on "the piece [−φ⁻¹u, u] of word 2"
        |>.declRef `TDCSG.CriticalRadius.infinite_orbit_zero_ten),
      sides10 cut10₁ (Plane.Exact.point cut10₁ |>.named "−φ⁻¹u"),
      sides10 cut10₂ (Plane.Exact.point cut10₂ |>.named "u = ζ²"),
      Plane.Exact.label "−1" (centre10 (-1)) .auto |>.role leftRole,
      Plane.Exact.label "+1" (centre10 1) .auto |>.role rightRole,
      Plane.Exact.label "W" w10 .auto |>.role leftRole,
      Plane.Exact.label "−W" negW10 .auto |>.role rightRole,
      Plane.Exact.label "0" zero10 .auto,
      Plane.Exact.label "−φ⁻¹u" cut10₁ .auto,
      Plane.Exact.label "u" cut10₂ .auto,
      Plane.Exact.label "left disk" ((-8 / 5 : Rat), (-3 / 5 : Rat)) |>.role leftRole,
      Plane.Exact.label "right disk" ((8 / 5 : Rat), (3 / 5 : Rat)) |>.role rightRole,
      Plane.Exact.label s!"word 1: {wordTextTen 1}" ((0 : Rat), (-19 / 10 : Rat))
        |>.role (pieceRole 1),
      Plane.Exact.label s!"word 2: {wordTextTen 2}" ((0 : Rat), (-11 / 5 : Rat))
        |>.role (pieceRole 2),
      Plane.Exact.label s!"word 3: {wordTextTen 3}" ((0 : Rat), (-5 / 2 : Rat))
        |>.role (pieceRole 3)] ∧
    orderTen.items = orderTenItems ∧
    (w10.toZeta5 == (Zeta5.ofInt 1 + phiInv + phiInv) * Zeta5.pow 2) = true ∧
    ((w10.toZeta5 * w10.toZeta5.conj) == Zeta5.ofInt 5) = true ∧
    (negW10.toZeta5 == -w10.toZeta5) = true ∧
    (cut10₁.toZeta5 == -(phiInv * Zeta5.pow 2)) = true ∧ (cut10₂.toZeta5 == Zeta5.pow 2) = true ∧
    (zero10.toZeta5 == Zeta5.zero) = true ∧ ((centre10 (-1)).toZeta5 == leftCentre) = true ∧
    ((centre10 1).toZeta5 == rightCentre) = true ∧
    ((w10.toZeta5 - leftCentre).normSq == fourMinusPhi) = true ∧
    QSqrt.lt fourMinusPhi (w10.toZeta5 - rightCentre).normSq = true ∧
    ((negW10.toZeta5 - rightCentre).normSq == fourMinusPhi) = true ∧
    ((cut10₁.toZeta5 - leftCentre).normSq == fourMinusPhi) = true ∧
    ((exactSide leftCentre fourMinusPhi zero10.toZeta5 == .inside) &&
      (exactSide rightCentre fourMinusPhi zero10.toZeta5 == .inside) &&
      (exactSide rightCentre fourMinusPhi cut10₁.toZeta5 == .inside) &&
      (exactSide leftCentre fourMinusPhi cut10₂.toZeta5 == .inside) &&
      (exactSide rightCentre fourMinusPhi cut10₂.toZeta5 == .outside) &&
      (exactSide leftCentre fourMinusPhi negW10.toZeta5 == .outside)) = true ∧
    wordTextTen 1 = "b b a⁻¹ b⁻¹" ∧ wordTextTen 2 = "a b a⁻¹ a⁻¹" ∧
    wordTextTen 3 = "a a a b⁻¹ b⁻¹ b⁻¹" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `orderTen`, the definitions it uses and the statement of
`orderTen_spec`. -/
theorem orderTen_full :
    orderTen = {
      width := figureWidth
      narrowWidth := some narrowWidth
      padding := 16
      style := houseStyle
      checks := .fail
      items := orderTenItems
      info := { title := "Order 10: the chord through 0 and its three words" } } ∧
    (figure_pins% orderTen) ∧ specificationOf orderTen_spec :=
  ⟨rfl, by figure_pins, orderTen_spec⟩

figure_links orderTen orderTen_full

end TDCSGFigures
```

# The figures of the appendix on compound symmetry

%%%
tag := "theorems-compound"
file := "Theorems-compound"
%%%

{figref "extension-jump"}[]: the animation `TDCSGFigures.extensionJump`, whose last key frame is the
figure of the jump, with its theorem `TDCSGFigures.extensionJump_spec`; the other key frames and
the moves are stated in `TDCSGFigures.extensionJump_keys`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures

open PILean PILean.Plane PILean.Exact TDCSGFigures.Early

/-- The animation `extensionJump` and the figure of the jump, its last key frame. The animation has
one panel whose keys are `jumpKey 0`, `jumpKey 1` and `extensionJumpFinal`, and whose steps are
made from the declared moves `jumpMoves`; its poster, the still shown under reduced motion and in
print, is the last key. The figure of the jump, `extensionJumpFinal`, draws the disk `B` of radius
`10` about `c = 0`, the points `p = 9` and `q = 11`, the image `ĥ(p) = 9ζ⁴` of `p` under the turn
through `72°` clockwise (multiplication by `ζ⁴ = e^{-2πi/5}`), and the end `10ζ²` of the drawn
radius. Its items are written out in drawing order, each with its color, title, width, dashes,
link, recorded incidences and, for those the animation fades in, its id. The facts hold exactly in
`ℚ(√5)`: `|p|² = 81 < 100 < 121 = |q|²` (`p` inside `B`, `q` outside, so the extension turns `p`
and fixes `q`), `|ĥ(p)|² = 81`, `|p - q|² = 4`, `|ĥ(p) - ĥ(q)|² = |9ζ⁴ - 11|² = 301 - 99φ > 100`,
and `|10ζ²|² = 100`. Not stated: how the builders and modifiers draw, the layout, the lettering,
the style's color values and the pixels. -/
theorem extensionJump_spec :
    extensionJump.panels = #[{ motion :=
      { keys := #[jumpKey 0, jumpKey 1, extensionJumpFinal],
        steps := ((List.range 2).map (exactStep ∘ jumpMoves)).toArray } }] ∧
    extensionJump.poster = 2 ∧
    ballRadius = 10 ∧ nearInside = Zeta5.ofInt 9 ∧ nearOutside = Zeta5.ofInt 11 ∧
    nearInsideImage = nearInside * Zeta5.pow 4 ∧ ballSpoke = Zeta5.ofInt 10 * Zeta5.pow 2 ∧
    origin = Zeta5.zero ∧
    extensionJumpFinal.items = #[
      Plane.Exact.disk origin ballRadius |>.noFill |>.role leftRole |>.named "the disk B"
        |>.describedBy "the closed disk of radius 10 about c = 0" |>.declRef `TDCSG.ballPerm,
      Plane.Exact.arc origin (9 : Rat) 0 (-deg 72) |>.withArrow |>.role leftRole |>.width 1.5
        |>.named "the turn of p through 72° clockwise about c"
        |>.declRef `TDCSG.ballPerm_apply_of_mem |>.withId "arc",
      Plane.Exact.segment origin ballSpoke |>.role leftRole |>.width 1.5 |>.dashed
        |>.named "a radius of B, length 10",
      Plane.Exact.labelBeside "radius 10" origin ballSpoke |>.role leftRole,
      Plane.Exact.angleMark origin 0 (-deg 72) (some 30) |>.role leftRole
        |>.named "the angle of the turn, 72° clockwise" |>.withId "angle",
      Plane.Exact.segment nearInside nearOutside |>.faint |>.dashed |>.named "p to q, length 2"
        |>.withId "gap",
      Plane.Exact.segment nearInsideImage nearOutside |>.faint |>.dashed
        |>.named "ĥ(p) to ĥ(q), length about 11.9" |>.withId "image-gap",
      Plane.label "2" ⟨21 / 2, 0⟩ .above |>.withId "gap-label",
      Plane.label "≈ 11.9" ((PlanePoint.toPoint nearInsideImage).lerp
        (PlanePoint.toPoint nearOutside) 0.62) (.toward (deg 136)) (some 4)
        |>.withId "image-gap-label",
      Plane.Exact.point origin |>.role leftRole |>.named "the center c",
      Plane.Exact.point nearInside |>.role leftRole |>.named "p" |>.incident .inside "the disk B"
        |>.declRef `TDCSG.ballPerm_apply_of_mem |>.withId "p",
      Plane.Exact.point nearOutside |>.named "q = ĥ(q)" |>.incident .outside "the disk B"
        |>.declRef `TDCSG.ballPerm_apply_of_notMem |>.withId "q",
      Plane.Exact.point nearInsideImage |>.role leftRole |>.named "ĥ(p)"
        |>.incident .inside "the disk B" |>.withId "image",
      Plane.Exact.label "c" origin .auto |>.role leftRole,
      Plane.Exact.label "p" nearInside .above |>.role leftRole |>.withId "p-label",
      Plane.Exact.label "q, fixed" nearOutside .belowRight |>.withId "q-label",
      Plane.Exact.label "image of p" nearInsideImage .auto |>.role leftRole
        |>.withId "image-label",
      Plane.Exact.label "72°" origin (.toward (-deg 36)) (some 42) |>.role leftRole
        |>.withId "angle-label",
      Plane.Exact.label "disk B" ((-6 : Rat), (-5 : Rat)) |>.role leftRole] ∧
    QSqrt.lt nearInside.normSq (rat 100) = true ∧ QSqrt.lt (rat 100) nearOutside.normSq = true ∧
    (nearInsideImage.normSq == rat 81) = true ∧
    ((nearInside - nearOutside).normSq == rat 4) = true ∧
    ((nearInsideImage - nearOutside).normSq == rat 301 - phi * rat 99) = true ∧
    QSqrt.lt (rat 100) (nearInsideImage - nearOutside).normSq = true ∧
    (ballSpoke.normSq == rat 100) = true := by
  refine ⟨by unfold extensionJump; with_reducible rfl, by unfold extensionJump; with_reducible rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `extensionJump`, the definitions it uses and the statement of
`extensionJump_spec`. -/
theorem extensionJump_full :
    extensionJump = {
      panels := #[{ motion := { keys := #[jumpKey 0, jumpKey 1, extensionJumpFinal],
                                steps := ((List.range 2).map (exactStep ∘ jumpMoves)).toArray } }]
      captions := jumpCaptions
      pacing := motionPacing
      timing := ((List.range 2).map fun k => moveTiming (jumpMoves k)).toArray
      info := { title := "A turn of one disk, extended by the identity, is not continuous"
                description := "A closed disk B of radius 10 about c = 0 and a bar from 8 to 12 \
              across its boundary circle, with p = 9 inside B and q = 11 outside, 2 apart. The \
              turn of B through 72° clockwise, extended by the identity, carries the part of the \
              bar in B about c and leaves the part outside where it is: the bar is torn at the \
              circle. Then p and its image ĥ(p) = 9ζ⁴ are shown with q = ĥ(q), about 11.9 from \
              ĥ(p)." }
      checks := .fail
      poster := 2
      width := figureWidth
      narrowWidth := some narrowWidth } ∧
    (figure_pins% extensionJump) ∧ specificationOf extensionJump_spec :=
  ⟨rfl, by figure_pins, extensionJump_spec⟩

figure_links extensionJump extensionJump_full

/-- The key frames of `extensionJump` before the last and its moves, written out. Key `k ≤ 1`
draws, in the frame of the figure of the jump, the disk, its radius, the bar from `8` to `12`
across the boundary circle in two parts and the center: the part in `B`, from `8` to `10` with
`p = 9` (`jumpInner`), turned by `ζ⁴` about `0` at key `1`, and the part outside, from `10` to `12`
with `q = 11` (`jumpOuter`); at key `0` also the segment from `p` to `q`, its length and the label
of `p`. Each part is drawn at its anchors (`jumpInnerAnchors`, `jumpOuterAnchors`), and the exact
actors of the keys (`jumpActors`) are those anchors: the arrival check reads the points the keys
draw, and every actor that moves has anchors. Step `0` turns the part in `B` by `jumpTurn`, a
fifth of a turn clockwise about `0`, while the segment from `p` to `q` and the labels fade; step
`1` fades the bar out and the marks of the figure of the jump in. Each declared move, applied
exactly in `ℚ(ζ₅)` to the anchors of the actors of one key, gives those of the next
(`jumpArrives`). The ends of the parts lie as stated: `|8|² < 100`, `|10|² = 100` (on the
boundary circle, so in the closed disk, and turned), `|12|² > 100`, and the turn carries `p` to
`ĥ(p)`. The captions are written out. Not stated: how the builders draw, the timing and the frames
the browser draws between the key frames. -/
theorem extensionJump_keys :
    extensionJump.captions = jumpCaptions ∧
    (jumpCaptions = (
#[
  "A closed disk B of radius 10 about c = 0, to be turned through 72° clockwise and extended by \
    the identity. A bar from 8 to 12 crosses the boundary circle at 10: p = 9 lies inside B, \
    q = 11 outside, 2 apart.",
  "The extension turns the part of the bar in B, its point 10 on the circle included, about c and \
    fixes the part outside: the bar is torn at the circle. p went to its image 9ζ⁴, q stayed.",
  "p and q were 2 apart; their images, 9ζ⁴ and q itself, are about 11.9 apart. However close to \
    the circle p and q are taken, the jump stays, so the extension is not continuous and is no \
    isometry of the plane."]
    : Array String)) ∧
    (∀ (k : Nat), jumpKey k = (
  { extensionJumpFinal with items := jumpKeyItems k, info := { title := jumpCaptions.getD k "" } }
    : Plane.Figure)) ∧
    (∀ (k : Nat), jumpKeyItems k = (
  #[jumpDisk] ++ jumpRadius ++ (if k == 0 then #[jumpGap, jumpGapLabel] else #[]) ++
    #[jumpCentre, jumpInner (if k == 0 then Zeta5.ofInt 1 else zeta 4), jumpOuter,
      jumpCentreLabel] ++ (if k == 0 then #[jumpPLabel] else #[]) ++ #[jumpName]
    : Array Item)) ∧
    (∀ (τ : Zeta5), jumpInnerAnchors τ = (
  [barInner * τ, barCut * τ, nearInside * τ].map ZetaFrac.ofZeta
    : List ZetaFrac)) ∧
    (∀ (τ : Zeta5), jumpInner τ = (
  let a := fun (i : Nat) => (jumpInnerAnchors τ).getD i (ZetaFrac.ofZeta origin)
  (group #[Plane.Exact.segment (a 0) (a 1) |>.role leftRole |>.width 4
        |>.named "the part of the bar in B, from 8 to 10",
      Plane.Exact.point (a 2) |>.role leftRole |>.incident .inside "the disk B"
        |>.incident .on "the part of the bar in B, from 8 to 10"])
    |>.named "the part of the bar in B and the point p, turned by ĥ" |>.withId "inner"
    : Item)) ∧
    (jumpOuterAnchors = (
  [barCut, barOuter, nearOutside, nearOutside].map ZetaFrac.ofZeta
    : List ZetaFrac)) ∧
    (jumpOuter = (
  let a := fun (i : Nat) => jumpOuterAnchors.getD i (ZetaFrac.ofZeta origin)
  (group #[Plane.Exact.segment (a 0) (a 1) |>.width 4
        |>.named "the part of the bar outside B, from 10 to 12",
      Plane.Exact.point (a 2) |>.incident .outside "the disk B"
        |>.incident .on "the part of the bar outside B, from 10 to 12",
      Plane.Exact.label "q, fixed" (a 3) .belowRight])
    |>.named "the part of the bar outside B and the point q, fixed by ĥ" |>.withId "outer"
    : Item)) ∧
    (barInner = (
Zeta5.ofInt 8
    : Zeta5)) ∧
    (barCut = (
Zeta5.ofInt 10
    : Zeta5)) ∧
    (barOuter = (
Zeta5.ofInt 12
    : Zeta5)) ∧
    (jumpTurn = (
⟨ZetaFrac.ofZeta origin, -1 / 5⟩
    : ExactTurn)) ∧
    (∀ (k : Nat), jumpActors k = (
  let z := ZetaFrac.ofZeta
  let τ := if k == 0 then Zeta5.ofInt 1 else zeta 4
  if k ≤ 1 then
    [⟨"inner", jumpInnerAnchors τ⟩, ⟨"outer", jumpOuterAnchors⟩] ++
    (if k == 0 then [⟨"gap", [z nearInside, z nearOutside]⟩, ⟨"gap-label", []⟩,
      ⟨"p-label", [z nearInside]⟩] else [])
  else
    [⟨"arc", [z nearInside, z nearInsideImage]⟩, ⟨"angle", [z origin]⟩,
      ⟨"gap", [z nearInside, z nearOutside]⟩, ⟨"image-gap", [z nearInsideImage, z nearOutside]⟩,
      ⟨"gap-label", []⟩, ⟨"image-gap-label", []⟩, ⟨"p", [z nearInside]⟩, ⟨"q", [z nearOutside]⟩,
      ⟨"image", [z nearInsideImage]⟩, ⟨"p-label", [z nearInside]⟩,
      ⟨"q-label", [z nearOutside]⟩, ⟨"image-label", [z nearInsideImage]⟩,
      ⟨"angle-label", [z origin]⟩]
    : List (ExactActor ZetaFrac))) ∧
    jumpMoves 0 = [("inner", .turn jumpTurn), ("gap", .vanish), ("gap-label", .vanish),
      ("p-label", .vanish)] ∧
    moveKinds (jumpMoves 1) = [("inner", "vanish"), ("outer", "vanish"), ("arc", "appear"),
      ("angle", "appear"), ("gap", "appear"), ("image-gap", "appear"), ("gap-label", "appear"),
      ("image-gap-label", "appear"), ("p", "appear"), ("q", "appear"), ("image", "appear"),
      ("p-label", "appear"), ("q-label", "appear"), ("image-label", "appear"),
      ("angle-label", "appear")] ∧
    (jumpInnerAnchors (Zeta5.ofInt 1)).length = 3 ∧ (jumpInnerAnchors (zeta 4)).length = 3 ∧
    jumpOuterAnchors.length = 4 ∧
    declaredTurns 2 jumpMoves = [-1 / 5] ∧ turnsAreFifths = true ∧
    jumpArrives = true ∧
    QSqrt.lt barInner.normSq (rat 100) = true ∧ (barCut.normSq == rat 100) = true ∧
    QSqrt.lt (rat 100) barOuter.normSq = true ∧
    ((jumpTurn.apply (ZetaFrac.ofZeta nearInside)).any
      (ZetaFrac.same · (ZetaFrac.ofZeta nearInsideImage))) = true := by
  repeat' apply And.intro
  all_goals first
    | (intros; unfold extensionJump; with_reducible rfl)
    | (intros; unfold jumpCaptions; with_reducible rfl)
    | (intros; unfold jumpKey; with_reducible rfl)
    | (intros; unfold jumpKeyItems; with_reducible rfl)
    | (intros; unfold jumpInnerAnchors; with_reducible rfl)
    | (intros; unfold jumpInner; with_reducible rfl)
    | (intros; unfold jumpOuterAnchors; with_reducible rfl)
    | (intros; unfold jumpOuter; with_reducible rfl)
    | (intros; unfold barInner; with_reducible rfl)
    | (intros; unfold barCut; with_reducible rfl)
    | (intros; unfold barOuter; with_reducible rfl)
    | (intros; unfold jumpTurn; with_reducible rfl)
    | (intros; unfold jumpActors; with_reducible rfl)
    | decide +kernel
    | (simp only [generatorMoves]; done)
    | (simp only [stepMoves]; done)
    | (simp only [jumpMoves]; done)
    | (simp only [disjointMoves]; done)

end TDCSGFigures
```

{figref "disjoint-disks"}[]: the animation `TDCSGFigures.disjointDisks`, whose last key frame is
the figure of the two turns, with its theorem `TDCSGFigures.disjointDisks_spec`;
the other key frames and the moves are stated in `TDCSGFigures.disjointDisks_keys`.

```Verso.Genre.Manual.InlineLean.lean
namespace TDCSGFigures

open PILean PILean.Plane PILean.Exact TDCSGFigures.Early

/-- The animation `disjointDisks` and the figure of the two turns, its last key frame. The animation
has one panel whose keys are `disjointKeys`, three keys with the two orders side by side and then
`disjointDisksFinal` at full size, and whose steps are made from the declared moves `disjointMoves`;
its poster, the still shown under reduced motion and in print, is the last key. The figure of the
two turns draws the radii `r₁ = 4/5` and `r₂ = 7/10` of the disks `B₁` about `-1` and `B₂` about
`1`, the points `x = -1 + φ⁻¹ ζ²` and `y = 1 + φ⁻¹ ζ²` (`φ⁻¹ = ζ + ζ⁴`), and their images
`a(x) = -1 + φ⁻¹ ζ` and `b(y) = 1 + φ⁻¹ ζ`; its items are written out in drawing order, each with
its id, since the animation fades all of them in. The facts hold exactly: `r₁ + r₂ < 2`, so the
disks are disjoint and the gap runs from `-1 + r₁ = -1/5` to `1 - r₂ = 3/10`;
`|x + 1|² = |y - 1|² = φ⁻²` with `φ⁻² < r₂² < r₁²`; `x` lies outside `B₂` and `y` outside `B₁`; `a`
turns `x` to `a(x)` and fixes `y`, `b` turns `y` to `b(y)` and fixes `x`; `a(x)` lies in `B₁` and
`b(y)` in `B₂`. Not stated: how the builders and modifiers draw, the layout, the lettering, the
style's color values and the pixels. -/
theorem disjointDisks_spec :
    disjointDisks.panels = #[{ motion :=
      { keys := disjointKeys,
        steps := ((List.range 3).map (exactStep ∘ disjointMoves)).toArray } }] ∧
    disjointKeys = #[disjointKey 0, disjointKey 1, disjointKey 2, disjointDisksFinal] ∧
    disjointDisks.poster = 3 ∧
    disjointLeft = 4 / 5 ∧ disjointRight = 7 / 10 ∧
    leftSample = leftCentre + phiInv * Zeta5.pow 2 ∧
    rightSample = rightCentre + phiInv * Zeta5.pow 2 ∧ phiInvReal = ⟨-1 / 2, 1 / 2⟩ ∧
    disjointDisksFinal.items = #[
      Plane.Exact.disk leftCentre disjointLeft |>.noFill |>.role leftRole |>.named "the disk B₁"
        |>.describedBy "the closed disk of radius 4/5 about −1" |>.withId "B1",
      Plane.Exact.disk rightCentre disjointRight |>.noFill |>.role rightRole |>.named "the disk B₂"
        |>.describedBy "the closed disk of radius 7/10 about 1" |>.withId "B2",
      Plane.Exact.segment ((-1 / 5 : Rat), (0 : Rat)) ((3 / 10 : Rat), (0 : Rat)) |>.faint |>.dashed
        |>.named "the gap between B₁ and B₂, of length 1/2"
        |>.declRef `TDCSG.leftDisk_disjoint_rightDisk |>.withId "gap",
      Plane.label "gap" ⟨1 / 20, 0⟩ .below |>.withId "gap-label",
      Plane.Exact.arc leftCentre phiInvReal (deg 144) (deg 72) |>.withArrow |>.role leftRole
        |>.width 1.5 |>.named "the turn a of B₁, 72° clockwise about −1" |>.declRef `TDCSG.genA
        |>.withId "arc-a",
      Plane.Exact.arc rightCentre phiInvReal (deg 144) (deg 72) |>.withArrow |>.role rightRole
        |>.width 1.5 |>.named "the turn b of B₂, 72° clockwise about 1" |>.declRef `TDCSG.genB
        |>.withId "arc-b",
      Plane.Exact.point leftCentre |>.role leftRole |>.named "the center −1"
        |>.withId "centre-left",
      Plane.Exact.point rightCentre |>.role rightRole |>.named "the center 1"
        |>.withId "centre-right",
      Plane.Exact.point leftSample |>.role leftRole |>.named "x" |>.incident .inside "the disk B₁"
        |>.incident .outside "the disk B₂" |>.withId "x",
      Plane.Exact.point (leftCentre + phiInv * zeta 1) |>.role leftRole |>.named "a(x)"
        |>.incident .inside "the disk B₁" |>.withId "ax",
      Plane.Exact.point rightSample |>.role rightRole |>.named "y" |>.incident .inside "the disk B₂"
        |>.incident .outside "the disk B₁" |>.withId "y",
      Plane.Exact.point (rightCentre + phiInv * zeta 1) |>.role rightRole |>.named "b(y)"
        |>.incident .inside "the disk B₂" |>.withId "by",
      Plane.Exact.label "−1" leftCentre .below |>.role leftRole |>.withId "centre-label-left",
      Plane.Exact.label "+1" rightCentre .below |>.role rightRole |>.withId "centre-label-right",
      Plane.Exact.label "x" leftSample .auto |>.role leftRole |>.withId "x-label",
      Plane.Exact.label "a(x)" (leftCentre + phiInv * zeta 1) .auto |>.role leftRole
        |>.withId "ax-label",
      Plane.Exact.label "y" rightSample .auto |>.role rightRole |>.withId "y-label",
      Plane.Exact.label "b(y)" (rightCentre + phiInv * zeta 1) .auto |>.role rightRole
        |>.withId "by-label",
      Plane.Exact.label "B₁, radius 4/5" ((-1 : Rat), (-1 : Rat)) |>.role leftRole
        |>.declRef `TDCSG.nonempty_mulEquiv_of_add_lt_two |>.withId "name-B1",
      Plane.Exact.label "B₂, radius 7/10" ((1 : Rat), (-1 : Rat)) |>.role rightRole
        |>.declRef `TDCSG.nonempty_mulEquiv_of_add_lt_two |>.withId "name-B2"] ∧
    decide (disjointLeft + disjointRight < 2) = true ∧
    decide ((-1 : Rat) + disjointLeft = -1 / 5 ∧ (1 : Rat) - disjointRight = 3 / 10) = true ∧
    ((leftSample - leftCentre).normSq == phiInvReal * phiInvReal) = true ∧
    ((rightSample - rightCentre).normSq == phiInvReal * phiInvReal) = true ∧
    QSqrt.lt (phiInvReal * phiInvReal) (rat (disjointRight * disjointRight)) = true ∧
    QSqrt.lt (rat (disjointRight * disjointRight)) (leftSample - rightCentre).normSq = true ∧
    QSqrt.lt (rat (disjointLeft * disjointLeft)) (rightSample - leftCentre).normSq = true ∧
    (Letter.a.act (rat (disjointLeft * disjointLeft)) leftSample ==
      leftCentre + phiInv * Zeta5.pow 1) = true ∧
    (Letter.a.act (rat (disjointLeft * disjointLeft)) rightSample == rightSample) = true ∧
    (Letter.b.act (rat (disjointRight * disjointRight)) rightSample ==
      rightCentre + phiInv * Zeta5.pow 1) = true ∧
    (Letter.b.act (rat (disjointRight * disjointRight)) leftSample == leftSample) = true ∧
    QSqrt.lt ((leftCentre + phiInv * Zeta5.pow 1) - leftCentre).normSq
      (rat (disjointLeft * disjointLeft)) = true ∧
    QSqrt.lt ((rightCentre + phiInv * Zeta5.pow 1) - rightCentre).normSq
      (rat (disjointRight * disjointRight)) = true := by
  refine ⟨by unfold disjointDisks; with_reducible rfl, by unfold disjointKeys; with_reducible rfl,
    by unfold disjointDisks; with_reducible rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-- The full value of `disjointDisks`, the definitions it uses and the statement of
`disjointDisks_spec`. -/
theorem disjointDisks_full :
    disjointDisks = {
      panels := #[{ motion := { keys := disjointKeys,
                                steps := ((List.range 3).map
                                  (exactStep ∘ disjointMoves)).toArray } }]
      captions := disjointCaptions
      pacing := motionPacing
      timing := ((List.range 3).map fun k => moveTiming (disjointMoves k)).toArray
      info := { title := "Two disjoint disks, each turned by its own generator"
                description := "The disjoint closed disks B₁ of radius 4/5 about −1 and B₂ of \
              radius 7/10 about 1, with a point x in B₁ and a point y in B₂, drawn twice at two \
              fifths of the size. \
              On the left a turns x a fifth of a turn clockwise about −1, then b turns y about \
              +1; on the right b first, then a. Both copies end in the same picture, which gives \
              way to the figure of the two turns at full size." }
      checks := .fail
      poster := 3
      width := figureWidth
      narrowWidth := some narrowWidth } ∧
    (figure_pins% disjointDisks) ∧ specificationOf disjointDisks_spec :=
  ⟨rfl, by figure_pins, disjointDisks_spec⟩

figure_links disjointDisks disjointDisks_full

/-- The key frames of `disjointDisks` before the last and its moves, written out. Key `k ≤ 2`
draws, in the frame of the figure of the two turns, two copies of the disks at two fifths of the
size (`disjointScene`, the point `p` drawn at `disjointHalf`, `2p/5` moved left or right), titled
by their order, `a`, then `b` on the left and `b`, then `a` on the right, each with its two points
that move and their labels (`disjointMover`): `x` turned by `a` from key `1` on in the copy of `a`,
then `b` and from key `2` on in the other, `y` turned by `b` from key `2` on in the first and from
key `1` on in the other (`disjointX`, `disjointY`). Every item is drawn at its anchors
(`disjointSceneAnchors`, `disjointMoverAnchors`), and the exact actors of the keys
(`disjointActors`) are those anchors. Step `0` turns `x` by `a` (a fifth of a turn clockwise about
the copy of `-1`) in the first copy and `y` by `b` (about the copy of `1`) in the other; step `1`
the other point of each; step `2` fades the copies out and the figure of the two turns in, at full
size. Each declared move, applied exactly in `ℚ(ζ₅)` to the anchors of the actors of one key, gives
those of the next (`disjointArrives`); at key `2` both copies show `x` at `a(x)` and `y` at
`b(y)`, the points of the figure of the two turns, so both orders end in the same picture. The
captions are written out. Not stated: how the builders draw, the timing and the frames the browser
draws between the key frames. -/
theorem disjointDisks_keys :
    disjointDisks.captions = disjointCaptions ∧
    (disjointCaptions = (
#[
  "Two disjoint closed disks, B₁ of radius 4/5 about −1 and B₂ of radius 7/10 about 1, with a \
    point x in B₁ and a point y in B₂, drawn twice at two fifths of the size: on the left a, \
    then b; on the right b, then a.",
  "Left: a turns B₁ a fifth of a turn clockwise about −1, carrying x, and fixes y. Right: b turns \
    B₂ a fifth of a turn clockwise about +1, carrying y, and fixes x.",
  "Left: b turns y; right: a turns x. Both orders end in the same picture: the two turns move \
    disjoint sets of points, so they commute.",
  "Both orders give this: the turn a of B₁ and the turn b of B₂, each through 72° clockwise; a \
    moves x to a(x) and fixes y, b moves y to b(y) and fixes x."]
    : Array String)) ∧
    (∀ (k : Nat), disjointKey k = (
  { disjointDisksFinal with
    items := disjointKeyItems k
    info := { title := disjointCaptions.getD k "" } }
    : Plane.Figure)) ∧
    (∀ (k : Nat), disjointKeyItems k = (
  #[true, false].flatMap fun b =>
    #[disjointScene b, disjointTitle b, disjointMover b true k, disjointMover b false k]
    : Array Item)) ∧
    (∀ (aFirst : Bool), disjointShift aFirst = (
if aFirst then -19 else 19
    : Int)) ∧
    (∀ (aFirst : Bool) (p : Zeta5), disjointHalf aFirst p = (
  ⟨Zeta5.ofInt 8 * p + Zeta5.ofInt (disjointShift aFirst), 20⟩
    : ZetaFrac)) ∧
    (∀ (aFirst : Bool), disjointTag aFirst = (
if aFirst then "ab" else "ba"
    : String)) ∧
    (∀ (aFirst : Bool), disjointSceneAnchors aFirst = (
  [leftCentre, rightCentre, leftCentre, rightCentre].map (disjointHalf aFirst)
    : List ZetaFrac)) ∧
    (∀ (aFirst : Bool), disjointScene aFirst = (
  let a := fun (i : Nat) => (disjointSceneAnchors aFirst).getD i (ZetaFrac.ofZeta origin)
  let t := disjointTag aFirst
  (group #[Plane.Exact.disk (a 0) (8 / 25 : Rat) |>.noFill |>.role leftRole
        |>.named s!"the disk B₁, order {t}",
      Plane.Exact.disk (a 1) (7 / 25 : Rat) |>.noFill |>.role rightRole
        |>.named s!"the disk B₂, order {t}",
      Plane.Exact.point (a 2) |>.role leftRole, Plane.Exact.point (a 3) |>.role rightRole])
    |>.named s!"the two disks, {if aFirst then "a, then b" else "b, then a"}"
    |>.withId s!"scene-{t}"
    : Item)) ∧
    (∀ (aFirst : Bool), disjointTitle aFirst = (
  Plane.Exact.label (if aFirst then "a, then b" else "b, then a")
    (((if aFirst then -97 / 100 else 93 / 100 : Rat)), (1 / 2 : Rat))
    |>.withId s!"title-{disjointTag aFirst}"
    : Item)) ∧
    (∀ (aFirst : Bool) (k : Nat), disjointXTurned aFirst k = (
if aFirst then 1 ≤ k else 2 ≤ k
    : Bool)) ∧
    (∀ (aFirst : Bool) (k : Nat), disjointYTurned aFirst k = (
if aFirst then 2 ≤ k else 1 ≤ k
    : Bool)) ∧
    (∀ (aFirst : Bool) (k : Nat), disjointX aFirst k = (
  if disjointXTurned aFirst k then Letter.a.rotate leftSample else leftSample
    : Zeta5)) ∧
    (∀ (aFirst : Bool) (k : Nat), disjointY aFirst k = (
  if disjointYTurned aFirst k then Letter.b.rotate rightSample else rightSample
    : Zeta5)) ∧
    (∀ (aFirst isX : Bool) (k : Nat), disjointMoverAnchors aFirst isX k = (
  let p := disjointHalf aFirst (if isX then disjointX aFirst k else disjointY aFirst k)
  [p, p]
    : List ZetaFrac)) ∧
    (∀ (aFirst isX : Bool) (k : Nat), disjointMover aFirst isX k = (
  let a := fun (i : Nat) => (disjointMoverAnchors aFirst isX k).getD i (ZetaFrac.ofZeta origin)
  let t := disjointTag aFirst
  let role := if isX then leftRole else rightRole
  (group #[Plane.Exact.point (a 0) |>.role role
        |>.incident .inside s!"the disk {if isX then "B₁" else "B₂"}, order {t}",
      Plane.Exact.label (if isX then "x" else "y") (a 1) (.toward (-deg 72)) |>.role role])
    |>.named s!"the point {if isX then "x" else "y"}, order {t}"
    |>.withId s!"{t}-{if isX then "x" else "y"}"
    : Item)) ∧
    (∀ (aFirst : Bool), disjointTurnA aFirst = (
⟨disjointHalf aFirst leftCentre, Letter.a.turns⟩
    : ExactTurn)) ∧
    (∀ (aFirst : Bool), disjointTurnB aFirst = (
  ⟨disjointHalf aFirst rightCentre, Letter.b.turns⟩
    : ExactTurn)) ∧
    (disjointFinalIds = (
  ["B1", "B2", "gap", "gap-label", "arc-a", "arc-b", "centre-left", "centre-right", "x", "ax",
    "y", "by", "centre-label-left", "centre-label-right", "x-label", "ax-label", "y-label",
    "by-label", "name-B1", "name-B2"]
    : List String)) ∧
    (∀ (k : Nat), disjointActors k = (
  if k ≤ 2 then
    [true, false].flatMap fun b =>
      let t := disjointTag b
      [⟨s!"scene-{t}", disjointSceneAnchors b⟩, ⟨s!"title-{t}", []⟩,
        ⟨s!"{t}-x", disjointMoverAnchors b true k⟩, ⟨s!"{t}-y", disjointMoverAnchors b false k⟩]
  else disjointFinalIds.map fun id => ⟨id, []⟩
    : List (ExactActor ZetaFrac))) ∧
    disjointMoves 0 =
      [("ab-x", .turn (disjointTurnA true)), ("ba-y", .turn (disjointTurnB false))] ∧
    disjointMoves 1 =
      [("ab-y", .turn (disjointTurnB true)), ("ba-x", .turn (disjointTurnA false))] ∧
    moveKinds (disjointMoves 2) = (["scene-ab", "title-ab", "ab-x", "ab-y", "scene-ba", "title-ba",
      "ba-x", "ba-y"].map (·, "vanish")) ++ disjointFinalIds.map (·, "appear") ∧
    [true, false].all (fun b => (List.range 3).all fun k =>
      (disjointMoverAnchors b true k).length == 2 && (disjointMoverAnchors b false k).length == 2 &&
        (disjointSceneAnchors b).length == 4) = true ∧
    declaredTurns 3 disjointMoves = [-1 / 5, -1 / 5, -1 / 5, -1 / 5] ∧
    Letter.a.turns = -1 / 5 ∧ Letter.b.turns = -1 / 5 ∧ turnsAreFifths = true ∧
    disjointArrives = true ∧
    (disjointX true 2 == disjointX false 2 && disjointY true 2 == disjointY false 2) = true ∧
    (Letter.a.rotate leftSample == leftCentre + phiInv * zeta 1) = true ∧
    (Letter.b.rotate rightSample == rightCentre + phiInv * zeta 1) = true := by
  repeat' apply And.intro
  all_goals first
    | (intros; unfold disjointDisks; with_reducible rfl)
    | (intros; unfold disjointCaptions; with_reducible rfl)
    | (intros; unfold disjointKey; with_reducible rfl)
    | (intros; unfold disjointKeyItems; with_reducible rfl)
    | (intros; unfold disjointShift; with_reducible rfl)
    | (intros; unfold disjointHalf; with_reducible rfl)
    | (intros; unfold disjointTag; with_reducible rfl)
    | (intros; unfold disjointSceneAnchors; with_reducible rfl)
    | (intros; unfold disjointScene; with_reducible rfl)
    | (intros; unfold disjointTitle; with_reducible rfl)
    | (intros; unfold disjointXTurned; with_reducible rfl)
    | (intros; unfold disjointYTurned; with_reducible rfl)
    | (intros; unfold disjointX; with_reducible rfl)
    | (intros; unfold disjointY; with_reducible rfl)
    | (intros; unfold disjointMoverAnchors; with_reducible rfl)
    | (intros; unfold disjointMover; with_reducible rfl)
    | (intros; unfold disjointTurnA; with_reducible rfl)
    | (intros; unfold disjointTurnB; with_reducible rfl)
    | (intros; unfold disjointFinalIds; with_reducible rfl)
    | (intros; unfold disjointActors; with_reducible rfl)
    | decide +kernel
    | (simp only [generatorMoves]; done)
    | (simp only [stepMoves]; done)
    | (simp only [jumpMoves]; done)
    | (simp only [disjointMoves]; done)

end TDCSGFigures
```
