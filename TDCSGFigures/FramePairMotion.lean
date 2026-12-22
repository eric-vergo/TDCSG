/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import TDCSGFigures.FramePair

/-!
# The frame pair as a motion of two panels on one clock

The key figures of the frame pair (`FramePairConfig.keys`) as a `PILean.Plane.MotionPanels`: the
traditional view (left) and the moving frame (right) side by side in one picture, both panels
moving at once (`FramePairConfig.motion`): with the arrows of `arrowMark`, one step per letter
(the turn of a letter that acts, the ring of a letter that does not vanishing) and one key per
state, each key a still; without them, one step per letter that acts and two per letter that does
not. `framePair`, the word `a b⁻¹ a b a⁻¹ b⁻¹ a b a⁻¹ b` at `r = 2.12` with the arrows, is
Figure 4.2 of the site, an illustration (`@[figure illustration]`): its key figures
are stated in `TDCSGFigures.Lift.framePair_keys` on the page of the figures' theorems, and the
browser turns the drawn items between them.

* **Moves.** The moves of each step are those of `FramePairConfig.frameSteps`, in each panel's own
  coordinates: in the left panel the actor `"point"` turns by the step's exact `leftTurn` (about
  the centre of the letter's disk, by `-1/5` for `a` and `b`, `1/5` for their inverses); in the
  right panel the turning actors of the body (the edge, the other centre and its riding disk) turn
  about the active centre by `rightTurn`; the ring of an idle letter appears or vanishes. A panel
  whose step has no move idles while the other moves.
* **Timing.** Every step gets its duration explicitly (`MotionPanels.timing`, `stepTimings`): a
  letter that acts turns in `turnTime` (with the arrows) or `Pacing.turn` (without), eased with
  `Pacing.easing`; a ring appears or vanishes in `Pacing.fade`, not eased. With the arrows, every
  key rests as long as it says (`keyOptions`, `restOf`) and the marks fade during the rests
  (`restFades`), each in `markFade`: in the rest after a turn its arrows fade out first, then the
  mark of the next letter fades in, and the key is shown still for `Pacing.hold` (`0.9` s), or
  for `ringHold` when that mark is a ring, so that the reader sees the result of each letter
  together with the arrows of the next turn, and no two arrows are shown at once. The first key
  shows the start for `startShown` before its arrows fade in; the last rests for
  `Pacing.lastHold`, its arrows fading out first. Without the arrows, every key rests for
  `Pacing.hold`.
* **Views.** No key sets a view of its own: the engine lays each panel out in one view for all its
  keys and for what its turns sweep (`Motion.sweptItems`), at one unit length in both panels
  (`PanelScale.common`). The panels' shares of the width are the page widths of the keys. The
  narrow rendition stacks the panels at `FramePairConfig.narrowWidth`.

**The checks and the exact pins.** `TDCSGTests.FramePair` proves, by `decide +kernel`, that each
declared turn of `frameSteps`, applied exactly in `ℤ[ζ₅]` to the anchors of the actors that the key
figures draw (`FramePairConfig.allArrive`), gives the anchors of the next key: a statement about
the exact data, before any drawing. The motion's own checks (`MotionPanels.report`) are about the
drawing, in floating point on the page: each turn, applied to the drawn actor, lands on the next
key within `0.01` px (arrival); the rest of every key shows that key's still (rest check); the
written SVG shows what the baker draws (writer); and nothing leaves its panel while it turns
(bounds). Both read the same moves (`frameSteps`) and the same actors (`actorsAt`).
-/

namespace TDCSGFigures.Lift

open PILean PILean.Plane PILean.Anim

/-- The step of one panel: the actors of `turning` turned by `turn`, those of `appear` faded in,
those of `vanish` faded out; an idle step when nothing moves. -/
def panelStep (turn : Option ExactTurn) (turning appear vanish : List String) : MotionStep :=
  let turns : Array (String × Move) := match turn with
    | some t => turning.toArray.map fun id => (id, Plane.Exact.turnAbout t.centre t.turns)
    | none => #[]
  let moves := turns ++ appear.toArray.map (·, Move.appear) ++
    vanish.toArray.map (·, Move.vanish)
  if moves.isEmpty then MotionStep.idle else { moves }

namespace FramePairConfig

variable (cfg : FramePairConfig)

/-- The word in letters `a`, `b`, `a⁻¹`, `b⁻¹`, separated by spaces. -/
def wordText : String := " ".intercalate (cfg.word.map Early.Letter.text)

/-- The time a letter that acts takes to turn, with `arrowMark`, in seconds: shorter than
`Pacing.turn`, so that the rest after each turn holds the marks' fades and a still part without
lengthening the loop. -/
def turnTime : Rat := 6 / 5

/-- The time a mark takes to fade in or out during a rest, with `arrowMark`, in seconds. -/
def markFade : Rat := 3 / 10

/-- How long a key whose mark is a ring is shown still, with `arrowMark`, in seconds. -/
def ringHold : Rat := 3 / 2

/-- How long the first key shows the start before its marks fade in, with `arrowMark`, in
seconds. -/
def startShown : Rat := 4 / 5

/-- The timing of each step under `motionPacing`: a turn of `turnTime` (with `arrowMark`) or
`turn`, with the pacing's easing, for a letter that acts; otherwise `fade`, not eased, for a ring
appearing or vanishing. -/
def stepTimings : Array PanelTiming :=
  cfg.frameSteps.toArray.map fun s =>
    if s.acts then
      { duration := some (if cfg.arrowMark then turnTime else motionPacing.turn),
        easing := some motionPacing.easing }
    else { duration := some motionPacing.fade, easing := some .linear }

/-- Whether an actor is a mark: an arrow, a ring of a letter that does not act, or a ring about a
turn centre. -/
def isMark (id : String) : Bool :=
  id.startsWith "arrow-" || id.startsWith "idle-" || id.startsWith "pivot-"

/-- The marks of panel `p` that vanish and those that appear during the rest on key `k`, with
`arrowMark`: on key `0` the marks it shows appear; on a later key those of the step before it
whose fades run in the rest (`FrameStep.inRest`). -/
def restChanges (p : Panel) (k : Nat) : List String × List String :=
  if !cfg.arrowMark then ([], []) else
  if k == 0 then ([], ((cfg.actorsAt p 0).map (·.id)).filter isMark) else
  let s := cfg.frameStep (k - 1)
  let (appear, vanish) := match p with
    | .left => (s.appearLeft, s.vanishLeft)
    | .right => (s.appearRight, s.vanishRight)
  (vanish.filter s.inRest.contains, appear.filter s.inRest.contains)

/-- Whether something vanishes during the rest on key `k`, in either panel. -/
def restVanishes (k : Nat) : Bool :=
  !(cfg.restChanges .left k).1.isEmpty || !(cfg.restChanges .right k).1.isEmpty

/-- Whether something appears during the rest on key `k`, in either panel. -/
def restAppears (k : Nat) : Bool :=
  !(cfg.restChanges .left k).2.isEmpty || !(cfg.restChanges .right k).2.isEmpty

/-- The window of the appearances during the rest on key `k`: after `startShown` on key `0`,
after the disappearances when there are any, otherwise at once; `markFade` long. -/
def appearWindow (k : Nat) : Window :=
  let a := if k == 0 then startShown else if cfg.restVanishes k then markFade else 0
  .seconds a (a + markFade)

/-- The fades of panel `p` during the rest on key `k` (`restChanges`): the marks that vanish in
its first `markFade`, then those that appear (`appearWindow`). -/
def restFades (p : Panel) (k : Nat) : Array (String × Fade × Window) :=
  let (vanish, appear) := cfg.restChanges p k
  (vanish.map fun id => (id, Fade.vanish, Window.first markFade)).toArray ++
    (appear.map fun id => (id, Fade.appear, cfg.appearWindow k)).toArray

/-- The rest on key `k`, with `arrowMark`, in seconds: `firstHold` on the first key and `lastHold`
on the last; on any other, its fades (`markFade` each for the disappearances and for the
appearances) and then `ringHold` when it shows a ring, `hold` otherwise. -/
def restOf (k : Nat) : Rat :=
  if k == 0 then motionPacing.firstHold
  else if k + 1 == cfg.keyCount then motionPacing.lastHold
  else
    (if cfg.restVanishes k then markFade else 0) + (if cfg.restAppears k then markFade else 0) +
      (if (cfg.keyRef k).mark then ringHold else motionPacing.hold)

/-- What each key of the picture says of itself, with `arrowMark`: its rest (`restOf`), every key
a still. Without it, nothing: every key rests as `motionPacing` says. -/
def keyOptions : Array MotionKey :=
  if cfg.arrowMark then
    ((List.range cfg.keyCount).map fun k => ({ rest := some (cfg.restOf k) } : MotionKey)).toArray
  else #[]

/-- What each key of panel `p` says of itself: its fades (`restFades`), with `arrowMark`. -/
def panelKeyOptions (p : Panel) : Array MotionKey :=
  if cfg.arrowMark then
    ((List.range cfg.keyCount).map fun k => ({ fades := cfg.restFades p k } : MotionKey)).toArray
  else #[]

/-- The keys of the left panel: the left key figures (`keys`), each without a view of its own. -/
def leftKeys : Array Figure := cfg.keys.map fun p => { p.1 with view := none }

/-- The keys of the right panel: the right key figures (`keys`), each without a view of its own. -/
def rightKeys : Array Figure := cfg.keys.map fun p => { p.2 with view := none }

/-- The steps of the left panel: the declared moves of `frameSteps`, without the fades that run in
a rest (`FrameStep.inStep`). -/
def leftSteps : Array MotionStep :=
  cfg.frameSteps.toArray.map fun s =>
    panelStep s.leftTurn s.leftTurning (s.inStep s.appearLeft) (s.inStep s.vanishLeft)

/-- The steps of the right panel: the declared moves of `frameSteps`, without the fades that run in
a rest (`FrameStep.inStep`). -/
def rightSteps : Array MotionStep :=
  cfg.frameSteps.toArray.map fun s =>
    panelStep s.rightTurn s.rightTurning (s.inStep s.appearRight) (s.inStep s.vanishRight)

/-- The frame pair as two panels on one clock (see the module docstring). -/
def motion : MotionPanels :=
  let ks := cfg.keys
  let (lw, rw) := match ks[0]? with
    | some (l, r) => (l.width, r.width)
    | none => (cfg.width, cfg.width)
  let gap : Float := 24
  { panels := #[
      { title := "Traditional view"
        motion := { keys := cfg.leftKeys, steps := cfg.leftSteps,
                    keyOptions := cfg.panelKeyOptions .left } },
      { title := "Moving frame"
        motion := { keys := cfg.rightKeys, steps := cfg.rightSteps,
                    keyOptions := cfg.panelKeyOptions .right } }]
    captions := ((List.range cfg.keyCount).map cfg.keyCaption).toArray
    pacing := motionPacing
    timing := cfg.stepTimings
    keyOptions := cfg.keyOptions
    info := { title := s!"The frame pair for the word {cfg.wordText}"
              description := s!"The word {cfg.wordText} applied to z = 0, letter by letter, " ++
                "in two frames on one clock. Left: the disks halved, about 0 and 1, stay, and " ++
                "the point (y + 1)/2 turns a fifth of a turn about the center of the disk of " ++
                "each letter that acts, clockwise for a and b and counterclockwise for their " ++
                "inverses. Right: the window about x = 1/2 and the point at x stay, and the " ++
                "pair of centers with the halved disks riding on them turns a fifth of a turn " ++
                "the other way about the active center." ++
                (if cfg.arrowMark then " An arrow about the active center in each panel shows " ++
                  "the sense of each turn while the picture rests before it and while it " ++
                  "turns." else "") ++
                " A letter that does not act is marked by a ring about its center while " ++
                "nothing moves." }
    checks := .fail
    gap
    scale := .common
    width := lw + gap + rw
    narrowWidth := some cfg.narrowWidth
    shares := #[lw, rw] }

end FramePairConfig

/-- The frame pair: the word `a b⁻¹ a b a⁻¹ b⁻¹ a b a⁻¹ b` applied to `z = 0` at
`r = 2.12`, in the traditional view (the disks halved, the point turning) beside the moving frame
of the proof that words become walks (the window and the point fixed, the pair of centers turning
about the active center), on one clock, each turn shown by an arrow about its centre; the letters 3
and 8 do not act and are marked by a ring. The word was chosen so that the centre of the turns
alternates between the two centres at every turn except across a letter that does not act, where the
same centre turns twice (`FramePairConfig.pivotsAlternate`). -/
@[figure illustration]
def framePair : MotionPanels := ({} : FramePairConfig).motion

end TDCSGFigures.Lift
