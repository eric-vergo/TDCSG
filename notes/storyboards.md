# Storyboards for the blueprint

Authors: Eric Vergo, Claude Opus 5.6

This note says what each chapter of the blueprint asks, which film answers it, and what every other
figure does. Chapter 4 is written out in full, with its captions in order.

## Conventions

**Reader.** A puzzle reader who knows no group theory. A term is used only after the object it names
has been on screen. Experts find the complete argument in the folded proof under each statement.

**Status marks.** Every claim carries one of these.

- **[Lean: `name`]**: proved in Lean, under that name. Names without a prefix live in `TDCSG`,
  `TDCSG.Five` or `TDCSG.CriticalRadius`.
- **[data: `name`]**: a computation about one example, stated in
  `TDCSGFigures/Data/RunningExamples.lean` (namespace `TDCSGFigures.Examples`) or beside an existing
  figure. It concerns the exact definitions that the figures draw from. That these agree with the
  definitions of the proof is not itself a theorem.
- **[paper]**: a written proof, not in Lean.
- **[numerical]**: floating point only.
- **[known]**: known earlier, with its source.

**Exact and illustration.** In a film, a *key* is a moment at which everything drawn is an exact
value. Turns by fifths, slides, scalings, fades and recolorings are exact all the way under exact
timing. Morphs, formula writing, partly drawn circles and spline timing are illustration between keys.

**Words for the actions.** Films are described with the scene vocabulary of PILean: `create`, `turnAbout`,
`slide`, `morph`, `matchTo`, `indicate`, `flash`, `cameraTo`, `follow`, inset, `pause`. "Held" means still
on screen from the step before.

**Recurring cast.** Colors and marks mean the same thing everywhere.

| Object | Drawn as |
|---|---|
| left disk, its center, labels of left centers | blue; labels are dots |
| right disk, its center, labels of right centers | rust; labels are squares |
| the lens, where the two disks overlap | violet |
| the window | dark slate circle |
| walls | bluish green |
| the traveling point, or the walker | a filled point with a halo, and a fading trail |

**One point through the whole finite half.** Chapters 1, 3 and 4 follow the same point, `z = 0.86`, at the
same radius, `r = 2.13`, under the same word `b b a a a a a b b b`. The Chapter 1 film
adds one letter that does nothing, a `b` tried while the point is outside the right disk, so it shows eleven letters, ten of which act. Chapter 3 drops that letter and tells the reader so; there the word
is a walk through six centers; in Chapter 4 the long pause in the middle is a dead end at a wall.
Chapter 5 keeps the radius and changes the point to `z = -0.6`, whose walk has 131 labels.

**Playback.** Only the film in view plays. Every step ends in a named pause, so a reader can step
through. The poster of a film is its most informative key, not its first.

---

## Front page

**Title.** On the Critical radii of two disk compound symmetry groups

**Opening question.** Two overlapping disks can each be turned by a fifth of a full turn. Follow one
point. Can it visit infinitely many places?

**What the page must say in plain words.** A *move* turns everything inside one disk and leaves the rest of
the plane alone. All the rearrangements of the plane that can be made with such moves form the *compound
symmetry group* of the two disks. For small disks there are finitely many of them. The *critical radius*
is where that ends. The outline of the two halves appears here and nowhere else.

### Central film: "One more place"

**Claim it makes visible.** The number of places a point can reach stays finite as the disks grow, and
stops being finite at one exact radius, `√(3 + φ) ≈ 2.149`.

**Cast.** The two circles, the point `0`, its orbit (all places it can reach), a counter, a radius line.

| # | On screen | Caption |
|---|---|---|
| 1 | Two circles at `r = 1.5`. `create` both, then the point `0`. | Two disks overlap. A point sits where both can reach it. |
| 2 | `turnAbout` the left center by a fifth, then the right. The point leaves a mark at each place. | Each disk can be turned by a fifth of a turn. A turn carries only what is inside the disk. |
| 3 | The remaining places appear. The counter shows 9. | At this radius the point can reach 9 places and no more. |
| 4 | Radius grows through the keys 1.95, 2.05, 2.1. Old points are held, new ones fade in. Counter: 71, 151, 801. | Larger disks give the point more places: 71, then 151, then 801. |
| 5 | Radius reaches `R`. Points keep arriving in the order they are found. The counter becomes "no last one". | At radius 2.149 the list never ends. |
| 6 | Everything dims except the horizontal radius line, with finite on the left and infinite from `R` on. | Below this radius every point has finitely many places. From it on, some point has infinitely many. |

**Exact.** The orbit at each key and its count (existing `#guard` checks of `orbitRadius`); the infinite orbit of
`0` at `R` [Lean: `infinite_orbit_zero_five`]; the statement of step 6 [Lean: `finite_GG_five_iff`].
**Illustration.** The circles between keys; the finitely many points drawn at `R`.
**Data.** `orbit` at squared radii `1.5²`, `1.95²`, `2.05²`, `2.1²` and `3 + φ`, as in `TDCSGFigures/OrbitLoop.lean`.
**Text under the film.** "The exact radius is √(3 + φ), where φ = (1 + √5)/2 ≈ 1.618 is the golden ratio." This is the first use of `φ`.
**Care.** The film shows the orbit of one point. "Finite group" speaks of all points at once; the text under the film says so.

**Existing figures.**

- `criticalChord`: **stays still**, moved to Chapter 2. It is a labeled map of one configuration, used for reference.
- `orbitRadius`: **becomes this film.**

---

## Chapter 1. Two disks

**Opening question.** You may turn either disk as often as you like. How much can you scramble?

### Central film: "Building a move, one turn at a time"

**Claim.** A list of turns acts on a point one letter at a time, and a turn does nothing to a point outside its disk.

**Cast.** The two disks at `r = 2.13`; the point `z = 0.86`; the word, written as a row of letters below.

| # | On screen | Caption |
|---|---|---|
| 1 | Both disks. The point appears in the lens. | This point lies in both disks. |
| 2 | The right disk with a light pattern of spokes turns clockwise by a fifth, carrying the point. Letter `b` is written. | Turn the right disk by a fifth. Call this turn b. |
| 3 | Again. Second `b`. | Turn it again. The point is still in both disks. |
| 4 | The left disk turns. Letter `a`. The point swings far to the left, out of the right disk. | Turn the left disk. Call this turn a. The point has left the right disk. |
| 5 | The right disk turns while the point stays. The letter `b` appears faint; `wiggle` on the point. | Now b does nothing to the point: it is outside the right disk. |
| 6 | Four more `a`. The point comes round to where the first `a` picked it up. | Four more turns of the left disk bring it back. |
| 7 | `b b b`. The point arrives at its start; the trail closes. | Three more turns of the right disk, and the point is home. |
| 8 | The whole word is held under the closed trail. | A list of turns is a word. This word brings this point home. It may still move others. |

The word performed in the film is `b b a b a a a a b b b`, with the idle `b` of step 5 as its fourth letter.

**Exact.** Every position [data: `short_idle`, `short_stepAgrees`]. **Illustration.** Nothing, if the turns use exact timing.
**Data.** `shortWordIdle`, `frames`, `pointOf`.

**Other figures.**

- *Finite and infinite groups* (new, still): two orbits side by side, 25 points against a chord filling up.
- `generatorStep`: **merges** into steps 1 to 4 of the film.
- `wordSteps`: **merges** into the film; its word is replaced by the running word.
- *Order matters* (new, small film): `a` then `b` against `b` then `a` on the same point, in two panels. Two ends, two places. Exact.

**Statements.** The group and its orbits [Lean: `GG`, `orbit`]; a finite bound on all orbits makes the group finite
[Lean: `finite_of_encard_orbit_le`]; disks that do not overlap [Lean: `nonempty_mulEquiv_of_add_lt_two`]; the critical radius [Lean:
`criticalRadius`].

---

## Chapter 2. The chord that never repeats

**Opening question.** How can turning by fifths, which always comes back after five, never come back?

### Central film: "Cut, slide, repeat"

**Claim.** Three words slide three pieces of one chord. Together they act like a turn of a circle by an
irrational amount, so the point `0` never returns.

**Cast.** The chord from `-E` to `E` through `0` at `r = R`; its pieces 1, 2, 3; the point `0`; a second copy of the chord below, as a ruler.

| # | On screen | Caption |
|---|---|---|
| 1 | The two disks at the critical radius. The chord is drawn from rim to rim. | At the critical radius, this chord just fits inside both disks. |
| 2 | Two cuts mark the three pieces. | Cut it into three pieces. |
| 3 | Word 1 is played on piece 1 as a chain of `turnAbout`, with the piece as a rigid segment. It lands on the chord, shifted. | A few turns carry piece 1 back onto the chord, shifted along it. |
| 4 | Words 2 and 3, at double speed. Piece 2 lands beside piece 1, at the end `E`; piece 3 fills the gap at the end `-E`. | Two other words do the same for pieces 2 and 3. Piece 3 goes back to the other end. |
| 5 | Camera moves in on the chord. The three pieces lift, change places and settle. The disks fade. | Together the three pieces fill the chord again, in a new order. |
| 6 | The chord bends into a circle (`morph`). The exchange becomes one turn of the circle. | Join the ends of the chord. The exchange is a single turn of a circle. |
| 7 | The point `0` jumps on the circle and leaves a mark each time. Marks from the start are held. | Each turn is the same irrational part of the circle. No mark is ever hit twice. |
| 8 | Back to the chord with its marks, then to the two disks. | So the point 0 has infinitely many places. |

**Exact.** The three words on their pieces [Lean: `applyWord_word₁`, `applyWord_word₂`, `applyWord_word₃`], the shifts, the
marks of step 7, the infinite orbit [Lean: `infinite_orbit_zero`]. **Illustration.** The bend into a circle.
**Data.** `chordEnd`, `firstCut`, `secondCut`, `wordPath` and the orbit already used by `chordOrbit`.
**Credit.** The upper bound `r_c(5) ≤ √(3+φ)` and this kind of argument are known [known: Hearn, Kretschmer, Rokicki, Streeter, Vergo, arXiv 2302.12950]. The exact threshold is the contribution of the finite half.

**Other figures.**

- `criticalChord`: **stays still** as the map of the chapter (nothing in it moves; its use is looking up labels).
- `chordPieces`: **merges** into steps 2 and 5.
- `wordLoop1`, `wordLoop2`, `wordLoop3`: **redone** as one stepper with three tabs, for readers who want each turn. Same data.
- `chordOrbit`: **becomes** step 7.
- `exchangedIntervals`: **becomes** step 5 and 6.
- `radiusLineInfinite`: **merges** into the front page's radius line.
- *Why it needs this radius* (new, small film): the chord with `r` slightly below `R`; the ends stick out of the disks. Which letter of which word then fails first is to be computed before the caption is written.

---

## Chapter 3. Following the centers

**Opening question.** The point jumps about in a tangle. Is there a calmer way to watch it?

### Central film: "Hold the point, move the disks"

**Claim.** Instead of moving the point, hold it still and move the picture. Then the disk centers that do the turning
form a walk: each step goes from one center to the other, always of length 1, and every center used lies in one fixed circle.

**Text before it.** "This is the word of Chapter 1 without the one letter that did nothing: ten turns, and each of them moves the point."

**Cast.** Left panel: the disks and the point `z = 0.86` at `r = 2.13`. Right panel: the held point `x`, the *window* (radius `r/2` about `x`), the two centers.
The right panel is drawn at half scale, so the two centers are at distance 1.

| # | On screen | Caption |
|---|---|---|
| 1 | Left: the disks and the point. Right: the same, at half scale. | The same picture twice. |
| 2 | Letter `b`. Left: the point turns about the right center. Right: the point is held, and the left center turns the other way about the right center. | On the left the point turns. On the right we turn the picture back, so the point stays and the left center moves. |
| 3 | On the right, `create` a circle of radius `r/2` about the held point. | A disk can turn the point only when its center lies within this circle around the point. Call the circle the window. |
| 4 | Letter `b` again; the old left center stays as a dot, joined to the right center. | Keep every center we meet. |
| 5 | Five `a`. Right: the right center swings round the left one; four of its five places are outside the window and flash as open rings. | Now the left center is the pivot. Four of the five places for the right center are outside the window. |
| 6 | Three `b`. The remaining dots appear. The right panel is a star of six centers. | Ten turns of the puzzle have become a walk through six centers. |
| 7 | Left panel fades. A legend of five arrows of length 1 appears, named `ζ⁰` to `ζ⁴`. Each edge gets its arrow, pointing from the left center (dot) to the right center (square). | Every step has length 1 and follows one of five arrows, forward or backward. |
| 8 | Each center gets its label by counting: a row of five counters, `n₀` to `n₄`, updates along the walk, up on a forward step and down on a backward one. | Count a forward step as +1 and a backward step as −1. The five counts name the center. |

**Text after it.** "We call the five arrows ζ⁰, ζ¹, ζ², ζ³, ζ⁴: ζ⁰ points to the right, and each next one is turned by a fifth of a turn. The counters are numbered the same way, from 0 to 4, so the third counter is n₂. A step from a
left center goes forward along an arrow; a step from a right center goes backward along one. The steps alternate between the two, so the five counters add up to 0 at every left center and to 1 at every right center."

**Exact.** All keys and all turns [data: `short_frames`, `short_stepAgrees`, `short_component`]; the passage from words to
walks in general [Lean: `framed_of_mem_orbit`, `exists_centerReach_of_mem_orbit`]. **Data.** `frames`, `pivot`, `pointOf`, `shortWord`.

### Closing film: "Near is not enough"

**Claim.** The window is small, yet labels with huge counts can sit in it. So the window alone proves nothing.

| # | On screen | Caption |
|---|---|---|
| 1 | The label `(0,1,-1,-1,1)` as four unit steps from the start, alternately forward and backward, ending `2.236` away. | Five counts, one place. |
| 2 | `(2,-1,0,0,-1)`, then `(-2,2,-1,-1,2)`, `(4,-3,1,1,-3)`, …: the end point slides toward the start while the counts are rewritten. | Larger counts, nearer places. Each place is 0.618 times as far as the one before. |
| 3 | `(10,-8,3,3,-8)` is held at `0.20`. | A small circle has room for labels with counts as large as you like. |

**Exact** [data: `near_labels`]. That this goes on for every `k` follows from the recurrence `n_{k+2} = n_k - n_{k+1}` in one line [paper].
This film hands over to Chapter 4: something other than room must stop the counts.

**Other figures.**

- `unitSteps`: **stays still**, relabeled with the five arrows `ζ⁰` to `ζ⁴`. It is a legend: the reader compares five arrows at once.
- `framePair`: **redone** as the central film, with the shorter word.
- `radiusLineFinite`: **merges** into the front page's radius line.

---

## Chapter 4. Walls

This chapter is written out in full. Text in quotation marks is the wording for the page or the caption.

### The idea, from scratch

- **Counter.** The label of a center has five counters, `n₀` to `n₄`, one per arrow. A step changes exactly one counter, by one: up from a left center, down from a right one.
  So the counters add up to 0 at a left center and to 1 at a right one.
- **Level** (say *floor* first). Watch one counter only. Its value is a floor of a building. A step in that
  direction is a stair to the next floor; every other step stays on the floor.
- **Which stairs exist.** On a given floor the stairs can stand only at certain places across the window, evenly spaced, like the teeth of
  a comb. The spacing is `L = √5/2 ≈ 1.118`. On the next floor the comb has slid by `0.618` of a spacing.
- **Good places and bad places.** A stair in the middle of the window is an ordinary stair. A stair near the side leads to a
  landing with no other way out. A stair farther out does not fit in the window at all.
- **Wall.** A floor is a *wall* when its comb has no tooth in the middle. The only stairs up from it, if any, touch a dead end. (In Lean and in the
  proofs this is a *good level*.)
- **Why walls exist.** The middle strip has width `L - 2η`, a little less than one spacing, so sometimes the teeth straddle it. The number `η = (3 + φ - r²)/16` is
  positive below the critical radius.
- **Why walls keep coming.** The comb slides by an irrational part of a spacing, so it comes near every position again and again.
- **Why they vanish at the critical radius.** At `r = √(3+φ)`, `η = 0`. The strip is exactly one spacing wide and no comb can straddle it.

### Order of the chapter

1. Opening question and film 4.1
2. "Floors and stairs", with figure 4.2
3. "Where the stairs stand", with film 4.3
4. "Dead ends", with film 4.4 (the lens)
5. "Walls", with film 4.5 (the walk meets the wall)
6. "Walls keep coming", with film 4.6
7. "At the critical radius", closing with film 4.7
8. Side remarks

### 4.0 Opening text

> **Can a counter run away?**
>
> "In the last chapter a point's journey became a walk through centers, and each center got five counters. The walk never leaves a small
> window. The counters might: we saw labels with large counts sitting close to the start.
>
> If all five counters stay bounded, there are finitely many centers, and the point has finitely many places. So the finite half of the theorem comes
> down to one question. Below the critical radius, what stops a counter?"

### 4.1 Film: "A dead end"

**Claim.** The walk of Chapter 3 goes into a center with a single way in and out.
**Cast.** The window at `r = 2.13`, `x = 0.93`; the six centers; the walker.
**Place.** Under the opening text. Short; no formulas.

| # | Moves | Camera | Held | Caption |
|---|---|---|---|---|
| 1 | The six centers fade in; walker at `0`. | whole window | window | "The walk of the last chapter, in its window." |
| 2 | Walker `0 → e₀`. | | centers | "One step to the center in the middle." |
| 3 | Walker `e₀ → e₀ - e₂`. | moves in a little on `e₀ - e₂` | | "Another step, to the rim." |
| 4 | Four dashed spokes grow from `e₀ - e₂` and end in open rings outside the window; each ring flashes. | widens so that all rings are in view | walker | "Every other step from here leaves the window." |
| 5 | Walker returns `→ e₀`. | whole window | spokes, faint | "The only way on is back. Why here?" |

**Exact** [data: `short_component`, `short_neighbours`, `short_windowMargin`]. The leaf is at `1.0574` from the window's center, the rim at `1.065`; the four other places are at
`1.178`, `1.242`, `1.944` and `1.969`. The gap at the rim is `0.0076`, about two pixels at page width: the walker's marker must be small, or the film uses an inset at step 3.

### 4.2 Figure: "Floors and stairs" (small film)

**Text before it.** "Watch one counter and forget the others. Its value tells which *floor* the walk is on. A step in that direction climbs or descends one floor. The other steps stay on the floor."

| # | Moves | Caption |
|---|---|---|
| 1 | The star of six centers. Beside each, the value of `n₂` is written. | "The third counter, n₂, at each center. (We number them from 0.)" |
| 2 | Each center slides sideways out of the window onto one of two shelves, floor `0` (five centers) and floor `-1` (one center). Edges are carried along. | "Sort the centers by this counter. Five are on floor 0, one is on floor −1." |
| 3 | The one edge between the shelves is recolored. | "One edge joins the two floors. It is the stair between them." |

**Text after it.** "In the proofs a floor is called a *level* of the counter. To go from floor 0 to floor −5, a walk must use a stair at every floor in between. So one floor without a usable stair would stop it."

**Exact** at the first and last key. The slide is a rearrangement, not geometry; the caption of step 2 says "sort".

### 4.3 Film: "Where the stairs stand"

**Claim.** On each floor the stairs can stand only on an evenly spaced comb, and the next floor's comb has slid by 0.618 of a spacing.
**Text before it.** "Turn the window so that the direction we watch points to the right. A stair is then a horizontal step of length 1. Mark its midpoint. We only ask how far left or right of the window's center the midpoint is."
**Cast.** The window turned by `ζ⁻²`; one stair with its midpoint; a horizontal line through the window's center; the teeth.

| # | Moves | Held | Caption |
|---|---|---|---|
| 1 | The window of film 4.1 turns until direction 2 points right. | six centers | "Turn the picture so that the third direction points right." |
| 2 | The stair is highlighted; its midpoint drops onto the horizontal line. | window | "The midpoint of this stair is 0.557 to the left of the center." |
| 3 | The window empties. Teeth appear at the two possible places near the center, then the others. | line | "Every stair up from floor −1 has its midpoint on one of these lines. They are 1.118 apart." |
| 4 | Floor `-1 → 0`: the comb slides right by `0.618` of a spacing. Repeat for floors `1, 2, 3`. A small floor number changes with it. | line | "One floor up, the lines have slid by 0.618 of the spacing." |
| 5 | Five combs stacked as rows, floor `-1` at the bottom. | | "Each floor has its own comb." |

**Reason in plain words (under the film).** "Fix the counter we watch. A stair goes up from a left center, and there the five counters add up to zero. Along the direction we watch, a step moves the center by 1.
Steps along the two neighboring arrows both move it by 0.309 to the right, and steps along the two far arrows both by 0.809 to the left. So only two sums matter: that of the two neighboring counters and that of the two far ones. Since all five add up to zero, the first sum
fixes the second. One whole number k is left, the sum of the two neighboring counters. Raising it by one lowers the far sum by one and moves the stair by 0.309 + 0.809 = 1.118. This is L."

**Statement 4.3.** *Watch counter `j`. Let `x` be the window's center and let `c` be its horizontal part after the picture is turned so that arrow `ζʲ` points right, that is `c = Re(x ζ⁻ʲ)`. For a left center on floor `m`, the midpoint of its stair lies at
`(1 + φ/2) m + 1/2 - c + L k`, measured from the window's center. Here `φ = (1 + √5)/2`, `L = φ - 1/2 = √5/2`, and `k` is the whole number `n_{j+1} + n_{j-1}`, with the numbering of the counters going round from 4 to 0.* [Lean: `re_proj_mul_conj_dir`]

**Exact.** Teeth at every key. For `r = 2.13`, `x = 0.93`, direction 2, the tooth nearest the center is at

| floor | −3 | −2 | −1 | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|---|---|---|
| offset | 0.298 | −0.130 | **−0.557** | 0.134 | −0.293 | 0.398 | −0.029 | −0.456 |

**Data.** `nearestPlace shortX 2 m`; the slide is `1 + φ/2 = φ L`, which is `0.618 L` beyond one whole spacing. The comb therefore looks the same after sliding by `1.618 L` or by `0.618 L`; the film shows the shorter slide.

### 4.4 Film: "The tip and the line" (the lens)

**Claim.** From a right center far enough to the right, every step except the straight one leaves the window; "far enough" is a line, and this holds exactly until `r = R`. For left centers the same is true on the left.
**Text before it.** "Put a right center, a square, far to the right in the window. From a right center the walk goes backward along the arrows, so its five steps are the five arrows reversed. One goes straight back to the left, by 1. Two go farther to the right, by 0.809: they
leave the window at once. The last two pull back a little, by 0.309, and swing up or down. These two decide whether the center is a dead end. A left center in the same place has the unreversed arrows, and it need not be a dead end: its side is the left."

**Cast.** The window, radius `r/2`; the same circle moved by the reverse of one of the two slanted steps; the *lens* they share: the places from which this slanted step stays in the window; the lens's right-hand tip; the green line at `κ - η`, where `κ = (2φ + 1)/4 ≈ 1.059`. The center is a square throughout.
**Radius.** Steps 1 to 5 are drawn at `r = 2.13`: the window's edge is at `1.0650`, the line at `1.0539`, the tip at `1.0488`. The line is 0.005 from the tip, under two pixels at page width, so steps 4 and 5 use an inset at 18 times, which holds the tip and a right center beyond the line together.

| # | Moves | Camera | Held | Caption |
|---|---|---|---|---|
| 1 | A right center on the right; its five steps grow, dashed when they leave. | window | | "Five steps from a right center, on the right side." |
| 2 | The two forward steps fade. One slanted step stays; the center wanders, and the step is solid or dashed as its end is in or out. | | window | "Where can this center stand, so that the slanted step stays in the window?" |
| 3 | A second circle slides out of the window against the step (`slide`, exact). The overlap fills. | | center | "The step ends in the window exactly when it starts in the window moved back by the step. So: in this lens." |
| 4 | The rightmost corner is marked. | moves toward the tip; inset opens | lens | "The lens ends at a tip. Farther right, the slanted step always fails." |
| 5 | The green line appears at `κ - η`, right of the tip. The mirror image of the lens shows for a while: same tip position. Then a right center beyond the line, with its two slanted steps failing. | inset | tip | "Beyond this line, a right center is always a dead end. The other slanted step gives the same line." |
| 6 | The radius goes back to 1.8. An inset around the tip keeps constant size and shows its magnification. | follows the tip | | "In small disks the line lies outside the window." |
| 7 | The radius grows through 2 to 2.083, where the line meets the window's edge at its rightmost point. | follows the tip | | "At about 2.083 the line enters the window." |
| 8 | The radius grows through 2.1 to 2.13. Tip and line close in on each other. | follows the tip | | "Larger disks push the tip toward the line." |
| 9 | At `r = R` they meet at `κ ≈ 1.059`. | inset | | "At the critical radius the tip touches the line. There is no room left." |

**Statement 4.4 (lens estimate).** *Let `0 ≤ r < √(3+φ)`, `κ = (2φ + 1)/4` and `η = (3 + φ - r²)/16`. If a right center in the window stands at least `κ - η` to the right of the window's center, or a left center at least that far to the left, every step except the straight one leaves the window.* [Lean:
`div_two_lt_norm_sub_of_le_re`; the position of the tip: `re_le_of_mem_lens`] The left case is the right one after a half turn, which exchanges forward and backward steps. The type matters: at `r = 2.13` a left center `1.06` to the right has two more steps that stay in the window, both ending at `0.639` from its center.
For `r` below `4 - √(15 - 7φ) ≈ 2.083` the line lies outside the window and the statement speaks of no center at all; the page says so.

**Exact.** Circles, tip and line at each key. The tip has a coordinate in a square-root extension; the existing `lensRadius` keys handle it. Radius growth between keys is a morph. Values for checking the pictures [numerical]:

| r | tip | line | line − tip | window's edge |
|---|---|---|---|---|
| 1.8 | 0.8662 | 0.9729 | 0.1067 | 0.9000 |
| 2 | 0.9781 | 1.0204 | 0.0422 | 1.0000 |
| 2.1 | 1.0326 | 1.0460 | 0.0134 | 1.0500 |
| 2.13 | 1.0488 | 1.0539 | 0.0051 | 1.0650 |
| R | 1.0590 | 1.0590 | 0 | 1.0745 |

**Why κ.** A dead-end line for centers at `κ - η` is a line for midpoints at `κ - η - 1/2 = L/2 - η`. This one-line sum joins films 4.3 and 4.4 and must be on the page, next to the film, not only in the proof.

### 4.5 Film: "The walk meets a wall" (central film)

**Claim.** On one floor the comb misses the middle strip; the stair that is there touches a dead end.
**Text before it.** "Now put the two pictures together. Shade the middle of the window: the strip where a stair's midpoint must lie for both of its ends to be ordinary centers. By the last section it reaches `L/2 - η` to each side.
Its width is `L - 2η`, just less than the spacing of the comb. So nearly every comb has a line in the strip. Not every comb."

**Definition.** "A floor is a *wall* if none of its lines lies in the strip. (The proofs call it a *good level*.)" [Lean: `IsGoodLevel`]

**Cast.** Upper panel: the turned window with the strip and the comb of the current floor. Lower panel: a stack of floors as shelves, with the walker. Inset: the strip's left edge.

| # | Moves | Camera | Held | Caption |
|---|---|---|---|---|
| 1 | The strip fills in the window. | window | | "The strip where ordinary stairs stand." |
| 2 | The combs of floors 2, 1, 0 pass, one after another, each with one line in the strip, which is highlighted. | | strip | "The lines are where the midpoint of a stair can be. On these floors one falls in the strip." |
| 3 | The comb of floor −1 slides in. No line in the strip: one just left of it, one just right. | | strip | "On floor −1 the lines miss it on both sides." |
| 4 | The inset opens at the left edge of the strip: edge at `-0.5540`, line at `-0.5566`, outer limit at `-0.5650`. | inset | comb | "The line is outside the strip by less than 0.003. A stair still fits, but only as a dead end." |
| 5 | Shelf `-1` turns green in the lower panel. | both panels | | "Floor −1 is a wall." |
| 6 | The walker starts at `0`, goes to `e₀` (floor 0), then takes the stair to `e₀ - e₂` (floor −1). Both panels move together. | follows the walker | wall | "The walk may take the stair." |
| 7 | Four spokes fail, as in film 4.1. | | walker | "It arrives at a dead end." |
| 8 | The walker returns to `e₀`. | whole picture | | "It has to come back by the same stair. It never gets to floor −2." |
| 9 | Lower panel only: walker's trail stays above floor −1 except for the one visit. | | | "If the first step does not already cross it, a walk can touch a wall but never pass it." |

**Statement 4.5 (crossings at a wall).** *Let `r < √(3+φ)`, let floor `m` of counter `j` be a wall, and let a stair join a center on floor `m` to one on floor `m+1`. Then one of its two ends has no other neighbor.* [Lean: `IsGoodLevel.leaf`]
**Plain reason.** "The midpoint is outside the strip. If it is to the right, the right end is beyond the line of the last section. That end is a right center, so it is a dead end. If it is to the left, the same holds for the left end, which is a left center."
**Why the first step matters.** A walk that starts at the dead end itself passes the wall at once: from `e₀ - e₂` on floor −1 it steps to `e₀` on floor 0 and goes on. The walk of the film starts at `0`, whose only step stays on floor 0.

**Exact** [data: `short_goodCrossings`, `short_goodMargin`, `short_levels`, `short_windowMargin`]. Values: `η = √5/32 - 10369/160000 ≈ 0.00507`; strip edge `0.55395`; line `-207/400 - 7√5/400 ≈ -0.55663`; difference `72431/160000 - 161√5/800 ≈ 0.00268`; outer limit
`r/2 - 1/2 = 0.565`.
**Honesty.** The four outer centers other than `e₀ - e₂` are dead ends as well. The wall explains `e₀ - e₂`, and its mirror image explains `e₀ - e₃`. For the other three nothing in this chapter forces it. The page says this in a side remark; the film shows only the one dead end.
**Data.** `shortLabels`, `goodCrossings`, `nearestPlace`, `goodMargin`.

**For the three visual designs.** Films 4.4 and 4.5 are the pair to build. In 4.5 the essential difficulty is scale: the wall's margin is
about 1/800 of the window's width, under one pixel when the window is 700 pixels wide. Two honest ways to show it: the inset of step 4, at 40 times, or a first run at `r = 1.8` for the same point. There floor −1 is a wall too, with its lines still at `-0.557` and `0.561` while the strip ends at `±0.473`, and the difference is plain. At `r = 1.8` no stair fits at a wall at all, so that run cannot
show the dead end. The storyboard uses the inset; film 4.6 uses `r = 1.8`.

### 4.6 Film: "Walls keep coming"

**Claim.** Every counter meets walls again and again, above and below, for every point.
**Text before it.** "One wall stops one counter in one direction, for one point. The proof needs walls above and below, for all five counters, wherever the point is."
**Cast.** A circle of circumference `L` (a comb is one point on it); an arc at the top for "misses the strip"; the row of floors. `r = 1.8`, `x = 0.87`, counter 0.

| # | Moves | Caption |
|---|---|---|
| 1 | A comb rolls up onto a circle: all its lines become one point. | "Roll the comb up. All its lines become one point on a circle." |
| 2 | The strip rolls up with it and covers all but a short green arc of length `2η`. | "The strip covers the whole circle except this arc." |
| 3 | Floors `-13` to `9`: the point turns by 0.618 of the circle each time and leaves a mark. Marks at `-10`, `-2`, `3` fall in the arc and light up on the row of floors. | "Each floor turns the point by the same amount. When it lands in the arc, the floor is a wall." |
| 4 | More floors, faster; marks fill the circle evenly. | "The amount is irrational, so the point comes back to the arc again and again." |
| 5 | The starting position is turned; the same row of floors shows walls at new places, never far apart. | "Start anywhere: the wait for the next wall has the same upper bound." |

**Statement 4.6 (walls recur).** *Let `0 ≤ r < √(3+φ)`. There is a number `K` such that for every point, every counter and every floor `z`, one of the floors `z - K, …, z + K` is a wall.* [Lean: `exists_isGoodLevel`]
**Plain reason.** "Finitely many marks already come within `η` of every place on the circle. Take that many floors."
**Exact.** Walls among the drawn floors (`levelPhases_spec`). **Illustration.** Step 1's rolling up (`morph`); positions on the circle are floating point.
**Fraction of walls** (a remark, not needed): `2η/L`, about one floor in 6.5 at `r = 1.8` and one in 110 at `r = 2.13`. [paper: equidistribution of an irrational rotation, known]

### 4.7 Film: "No walls left"

**Claim.** The walls disappear exactly at the critical radius.
**Cast.** Counter 2 at `x = 0.93`; the row of floors `-13, …, 13`; above it the circle with the green arc.

| # | Moves | Caption |
|---|---|---|
| 1 | `r = 1.8`: walls at `-9, -1, 7, 12`. | "Four walls among these floors." |
| 2 | `r = 1.9`: `-1, 7, 12`. `r = 1.95`: `-1, 12`. `r = 2`: `-1`. The arc shrinks each time. | "Larger disks, a shorter arc, fewer walls." |
| 3 | `r = 2.13`: only `-1`. The arc is a sliver. | "The wall that stopped our walk is the last one here." |
| 4 | `r = 2.141`: none among these floors. The row zooms out to show that walls are still there, farther away. | "Now the nearest walls are farther off. There are still infinitely many." |
| 5 | `r = R`: the arc closes to a point. | "At the critical radius the strip is as wide as the spacing. No floor is a wall." |

**Exact** [data: `short_levels_of_radius`] for steps 1 to 4. In step 4, positions of the farther walls are to be computed when the film is built. Step 5: with `η = 0` a wall would need every line of its comb to be farther than `L/2` from the window's center, but lines spaced `L` apart always leave one within `L/2` [paper, one line].

**Closing text.** "Below the critical radius, then, every counter has walls above and below. The next chapter uses them to close a box around the walk. At the critical radius this argument has nothing to hold on to, and Chapter 2 shows that it could not: there the point 0 does have infinitely many places."

### 4.8 Side remarks (end of chapter)

1. "Walls without stairs. For `r` below `4 - √(15 - 7φ) ≈ 2.083`, no stair at all fits at a wall. Between that radius and the critical one, stairs with a dead end can occur, as in our example." [paper; the criterion is in the text of the current chapter on levels]
2. "The other dead ends of the example." (See **Honesty** in 4.5.)
3. "A wall is a floor, not a line in the window. The same place in the window can be passed on one floor and be a dead end on another."
4. The names in Lean: floor = level `m` of coordinate `j`; wall = `IsGoodLevel`; dead end = leaf.

### Folded proofs and their place

| Statement | Folded proof from |
|---|---|
| 4.3 position of stairs | `Levels.lean` (phase of a crossing) |
| 4.4 lens estimate | `Lens.lean`, in full |
| 4.5 crossings at a wall | `Levels.lean`, `IsGoodLevel.leaf` |
| 4.6 walls recur | `Levels.lean`, both recurrence lemmas |

### Existing figures of these chapters

- `lensEstimate`: **merges** into film 4.4 as its poster.
- `lensRadius`: **becomes** film 4.4, steps 6 and 7.
- `terminalCrossing`: **redone** as film 4.5 with the running example.
- `terminalZoom`: **merges** into film 4.5 as the inset.
- `levelPhases`: **stays still**, beside film 4.6, for readers who want all floors at once. Motion would show nothing more: it is a table in picture form.
- `levelWinding`: **becomes** film 4.6, with the comb rolled up first.

---

## Chapter 5. Boxed in

**Opening question.** One wall stopped a walk of two steps. Can walls stop every walk?

### Central film: "Running out of room"

**Claim.** A long walk explores 131 centers, meets a wall after 14 steps, and has nowhere left to go.
**Cast.** The window at `r = 2.13`, `x = 1/5`; the walker; five counters as five vertical rows with their walls.

| # | On screen | Caption |
|---|---|---|
| 1 | Window left, five empty rows right. Walker at `0`. | The same radius, another point. |
| 2 | The walker takes the 14 steps. Each step moves a marker in exactly one row. `follow` the walker, slow at first, then faster. | Each step moves one counter by one. |
| 3 | The third counter goes `0, -1, -2, -3, -4`. The wall at `-5` lights up. | The third counter comes to a wall. |
| 4 | Last step, to `(0,3,-5,4,-2)` at the rim. Four spokes fail. Walker returns. | It touches the wall and has to turn back. |
| 5 | The whole component grows from `0`, layer by layer, 23 layers. Rows fill with the values taken. | Now follow every possible walk. New centers appear for 23 steps, |
| 6 | Layer 24 is empty. Counter: 131. | and then there are no more. There are 131 centers. |
| 7 | Each row shows the range it used: `[-6,1]`, `[-3,6]`, `[-5,4]`, `[-5,4]`, `[-3,6]`, and the nearest wall on each side of it: `-87` and `2`; `-16` and `128`; `-5` and `139`; `-5` and `139`; `-16` and `128`. | Every counter stays within its walls. |

**Exact** [data: `long_path`, `long_layers`, `long_component`, `long_extent`, `long_goodCrossings`, `long_walls`].
**Honesty.** For this point only two stairs, mirror images of each other, stand at a wall: floor `-5` of the third and of the fourth counter. The first counter also has a wall close by, floor `2`, just above its range, but no walk gets to that floor. All other walls are far off, for example `-87` for the first counter; the walk
stops long before them, because the window happens to have no more connected places. Step 7 must not say that the walls caused all of the limits. The walls matter because they give a bound that works for every point at once.
**Walls in the data and in step 7.** `long_walls` lists the walls outside floors −2 to 2, which the proof can use whichever way the walk starts; for the first counter these are `-87` and `57`. The floor `2` of step 7 is [numerical]: its line is at `-0.55410`, outside the strip's edge `0.55395` by `0.00016`. It needs an exact check beside the film's data.

### Second film: "The box"

**Claim.** Five pairs of walls leave finitely many labels, with the same bound for every point.

| # | On screen | Caption |
|---|---|---|
| 1 | One counter as a vertical line; a wall below, a wall above; the walker between. | Take a wall below and a wall above. |
| 2 | The walker goes to the lower wall, touches, returns; the same above. | A walk that starts well between them, its first step included, can touch each but pass neither. |
| 3 | Five such lines side by side. | Do this for all five counters. |
| 4 | One value is picked in each line; the label is read off. | Each center is one choice in every row. There are finitely many choices. |

**Text under it.** "The walk starts on floor 0 or 1. We take the lower wall at floor −3 or below and the upper wall at floor 3 or above, so the first step cannot cross either."

**Exact** [Lean: `mem_or_exists_adj_of_leaf`, `exists_abs_le_of_centerReach`, `finite_GG_of_lt`]. One counter of `componentOfZero` serves as data.

**Other figures.**

- `componentOfZero`: **redone** as data of "The box"; its 18 labels are a readable size.
- `walkToLeaf`: **becomes** steps 1 to 4 of the central film.
- `coordinateBox`: **becomes** steps 3 and 4 of "The box".
- `radiusThreshold`: **stays still**, at the end of the chapter: it states the finished theorem on one line, and nothing changes in it.
- *Labels and places* (new, still): the 131 centers give 511 places of the point `z = -0.6`. Each label accounts for five places and each edge glues two: `5·131 - 144 = 511`. The count of 511 is [numerical]; for the short walk, `5·6 - 5 = 25` is [data: `short_orbit`]. The general formula is an idea in `notes/later.md`.

**End of the chapter.** The main theorem, both halves joined [Lean: `finite_GG_five_iff`, `criticalRadius_five`].

---

## Chapter 6. Infinite orbits (8, 10, 12)

**Opening question.** Was five special?

### Central film: "Three more chords"

**Claim.** For turns by an eighth, a tenth and a twelfth there is again a critical radius with a chord whose pieces are exchanged by an irrational turn.

**Film.** `TDCSGFigures/Films/OtherChords/ThreeMoreChords.lean`, page `three-more-chords`, still: step 9.

**Cast.** Eight short marks on each rim, which turn with the disk, so that one sees which disk moves. Pieces 1 and 2 of every chord move forward, in the green and the ochre of Chapter 2; all others move back, in the purple of its piece 3. Every piece has its number and a short bar at each end.

| # | On screen | Caption |
|---|---|---|
| 1 | The two disks of order 5 with the chord in three pieces, and the chord rolled up beside them. The circle makes its turn. | For fifths, we cut a chord into three pieces, and they moved like a circle that turns. |
| 2 | Three panels to one scale: orders 8, 10, 12, each with its chord and its radius: `1.711`, `1.543`, `1.377`. | Eighths, tenths and twelfths have such a chord too, each at its own radius. |
| 3 | The panel of order 8 is enlarged. The five pieces get their numbers. | Take eighths. We cut the chord into five pieces. |
| 4 | Piece 4 goes through its word `a b a b⁻¹ a⁻¹ b a⁻¹ b⁻¹ b⁻¹ a⁻¹ b a`, one letter at a time, with a bar under the letter. It lands on the chord and stays there for a moment, while the other pieces are pale. Then it is put down beside it, in the column "after". | Twelve turns carry piece 4 back onto the chord, lower down. We put it beside the chord. |
| 5 | The words of pieces 3 and 5, fast, each written in one line. A power, such as `b²`, is one turn. | Pieces 3 and 5 have words of their own, and move down by the same amount. |
| 6 | The words of pieces 1 and 2, fast. | Pieces 1 and 2 move up. Now the five fill the chord again, in a new order. |
| 7 | The disks go. The two chords, before and after, roll up into two circles. | Join the ends of each chord, the old one and the new one: two circles. |
| 8 | The numbers of the circle "before" go, it turns by `2 - √2` and gets its numbers back: it is the same as the circle "after". | The five words together are one turn, by 2 − √2 of the circle. |
| 9 | The three panels again, each with its rolled-up chord below, in 5, 3 and 4 pieces. Each circle makes its turn: `2 - √2`, `(φ-1)/√5`, `√3/3`. | Tenths take three words and twelfths four. Each time they turn the rolled-up chord once, by the part shown. |
| 10 | A point jumps around each circle, six times slowly, and each place gets its mark when the point has left it; for order 10 it starts at the middle of the chord. Then the marks up to the 48th, three at a time. | Each of these parts is irrational. A point that jumps on and on never meets one of its marks again. |

**Why it differs from the first plan.** Pieces that land on the chord would cover pieces that have not moved yet, so they are put down in a column beside it. Rolling up both chords, before and after, makes the claim of step 8 visible: one circle, turned, is the other. The marks need the three circles without their pieces, so step 5 of the first plan is two steps. Numbers stay upright, so on a turning circle each would go along an arc of its own, which the writer of the page can follow only by hundreds of drawings. They are therefore away while a circle turns; colors and bars show the pieces.

**Exact.** Radii [Lean: `criticalRadius_eight`, `criticalRadius_ten`, `criticalRadius_twelve`]; the exchange for 8 and 12 [Lean: `Suspension.Partial.eight_rotation`, `twelve_rotation`, `eight_irrational`, `twelve_irrational`]; the
words and the infinite orbit for 10 [Lean: `Ten.applyWord_word₁` to `₃`, `infinite_orbit_zero_ten`]. That no mark repeats in orders 8 and 12 follows from the irrational turn [paper]. The short words, the pieces and the first 60 marks [data: `eight_exchange`, `eight_turn`, `ten_exchange`, `ten_turn`, `twelve_exchange`, `twelve_turn`]. All ends of turns of order 8 are exact. The points of the other orders, the radii and the places on the circles are rounded to less than `2⁻²⁰`. **Illustration.** The way of a chord into a circle in step 7.
**Data.** Table of chord data and words in `paper/critical-radii/critical-radii.tex`. The Lean versions of the words for 8 and 12 are longer (before cancelling); the film uses the short ones.
**Credit.** Closed forms for 5 and 10 and conjectural ones for 8 and 12 were found earlier by others. The wording of this credit is Eric's to settle (names and sources are in the paper).

### Second film: "Smaller and smaller copies" (order 8)

**Claim.** The points `q_k = p* + 4i(√2-1)^(k+1)` are all places of `p*`, and their picture around `p*` stays the same when it is enlarged by `√2 + 1`. [Lean: `mem_orbit_pStar_eight_pow`]

**Film.** `TDCSGFigures/Films/OtherChords/SmallerCopies.lean`, page `smaller-copies`, still: step 4.

| # | On screen | Caption |
|---|---|---|
| 1 | The two disks; the point `p*` goes through `b b a b` and leaves its way behind. It stops straight above `p*`. | Eighths again. Four turns carry the point p* on the rim straight up, to q₀. |
| 2 | The word of 24 letters of piece 1, fast. | A word of 24 turns carries it to q₁, only 0.414 times as far from p*. |
| 3 | The next points appear. The view makes room for a tall box that shows the neighborhood of `p*` enlarged `2.4×`, with the rim of the left disk and its marks. Open rings mark the heights of the points. | Other words reach q₂, q₃ and so on, each 0.414 times as far as the one before. The box enlarges them. |
| 4 | The box enlarges by `√2 + 1`; the small frame in the disks shrinks. Every point slides into the next ring. | Enlarge by √2 + 1 more: q₁ is now where q₀ was, and q₂ where q₁ was. |
| 5 | Three more times, up to `82×`. The rim looks straight. | Enlarge again and again: the picture of these points stays the same. |
| 6 | Twice more, up to `478×`. | There is no last point. So p* has infinitely many places, and they crowd together at p* itself. |

**Why it differs from the first plan.** A view that enlarges everything loses the disks and makes lines and names larger too. The box keeps them in sight, and lines, points and names keep their size. The rings that stay in place show that the pictures are the same.

**Exact.** The points, the two words [data: `copies_scale`, `copies_marks`, `eight_exchange`], and the enlargement at every time: all heights grow by one factor, on a straight line from `(√2+1)^n` to `(√2+1)^(n+1)`. The radius is rounded to less than `2⁻²³`.

**Existing figures.** `orderEight`, `orderTen`, `orderTwelve`: **become** the three panels of step 2; as stills they remain the posters of the panels.

---

## Chapter 7. Walls again (8, 10, 12)

**Opening question.** Do walls also explain where the other three stop being finite?

### Central film: "One wall per direction"

**Claim.** Almost the same wall works, once the walk's counter is corrected near the top and bottom of the window.
**Cast.** The window for order 8; the vertical position `x` of the walker; the steps by height: 0, `A = 0.707`, `B = 1`; a cap at the top and its copy one step of height 1 lower, with their mirror images at the bottom; the counter `h` of `A`-steps.
**Scale.** At `r = 1.70` the cap is about 0.002 deep and 0.1 wide in a window 1.70 across: one pixel deep at page width. An inset that shows its whole width would still show a sliver, so the film draws the caps deeper than they are, as the paper's figure does, and the caption says so.

| # | On screen | Caption |
|---|---|---|
| 1 | The window, eight steps, colored by height gained. | Now watch only how high each step climbs. |
| 2 | Two counters: steps of height 0.707, steps of height 1. | Two kinds of climbing, two counters. |
| 3 | The combs of Chapter 4 return, now horizontal lines. | As before, a stair on a given floor has its midpoint on evenly spaced lines. |
| 4 | A walker enters the small cap at the top, drawn deeper than it is. A stair there would lie outside the strip and yet is no dead end. | In this small cap the old argument fails: the walk can go in one way and out another. (The cap is drawn deeper than it is.) |
| 5 | The cap and its lower copy are marked; the step of height 1 joins them. A step of height 0.707 into a marked place changes both counter and mark; the corrected counter `h - mark` does not move. | Mark the cap, and count a visit to it as no climb. |
| 6 | The remaining stairs all lie in the strip. A floor whose lines miss the strip has no stair. | All other stairs stand in the strip. A floor whose lines miss it is again a wall. |
| 7 | The picture turns by an eighth and repeats. | Do the same in a second direction. Two directions fix the place. |
| 8 | From the lower copy of the cap, a dotted step climbs by 0.707 and ends just outside the window: the forbidden step. As `r` grows to the critical radius, the rim comes up to its end (inset). The cap does not vanish. | At the critical radius the step that was forbidden just reaches the rim, and the correction stops working. |

**Exact.** Step sizes, cap corners, and the finite half [Lean: `finite_GG_eight_of_lt`, `finite_GG_ten_of_lt`, `finite_GG_twelve_of_lt`, `finite_GG_of_cap_barriers`]. Step 8: the dotted step goes from `(X-1, Y)` to `(X-1+A, Y-U)`, with height first, where `(X, Y) = (0.854, 0.061)` is the corner of the cap at the critical radius; its end is at distance exactly half the critical radius, `0.8557`, from the center, an equality of the paper
(`notes/coordinate-barriers.md`). At `r = 1.70` it is outside the rim by `0.006`; "stops working" is about this argument, not a new claim. **Illustration.** The depth of the caps.
**Running example.** Candidates in halved coordinates: order 8, `r = 1.70`, start `0.849 i`; order 10, `r = 1.54`, start `0.769 i`; order 12, `r = 1.37`, start `0.682 i`. Their walks have 64, 60 and 28 vertices (a vertex is a position together with the center in use) at 64, 30 and 14 different positions. The film uses order 8. Each starts in a cap. All [numerical]; order 8 needs exact data in `ℚ(√2)`.
Order 12 is the smallest, but its two climbing heights are `√3/2` and `1/2` and its horizontal unit step counts twice; order 8 is easier to explain.

**Other figures.** *The three caps* (new, still): orders 8, 10, 12 side by side with corners `(0.854, 0.061)`, `(0.769, 0.059)`, `(0.683, 0.085)`. A comparison at a glance; motion would show nothing.

---

## Chapter 8. What else is known

**Opening question.** Four orders are settled. What about the others, and what happens beyond the critical radius?

A survey: short sections, one picture each, no long proofs. The central film is the map; the others are small.

### Central film: "The map of critical radii"

| # | On screen | Caption |
|---|---|---|
| 1 | An axis of orders `n` and an axis of radii. Exact points at 5, 8, 10, 12. | Four critical radii are known exactly. |
| 2 | At `n = 7` a short interval, magnified by an inset. | For sevenths it lies between 1.621 and 1.62358. |
| 3 | Points for 9 and 11 as open circles. | For ninths and elevenths there are numerical values only. |
| 4 | The curve `g(n) = \|2 - e^{2πi/n}\|` is drawn. All points lie on or above it. | No critical radius lies below this curve. |
| 5 | Large `n`: points and curve merge toward 1. | For large orders the critical radius is squeezed onto it. |

**Statuses.** Exact values [Lean]; `1.621 < r_c(7) ≤ 1.623576155884372` [Lean: `Seven.frontier_lt_criticalRadius`, `RotationCentres.seven_upper`]; `r_c(9) ≈ 1.408482`, `r_c(11) ≈ 1.290582` [numerical, known: arXiv 2302.12950]; lower bound `g(n)` [Lean: `norm_two_sub_exp_le_criticalRadius`]; upper bound `g(n) + 272|1-q|⁴`
for `n ≥ 25` [Lean: `criticalRadius_le_norm_two_sub_exp_add`]; the expansion `1 + θ² - (7/12)θ⁴ + O(θ⁶)` [paper].

### The sections

| Section | Question | Figure |
|---|---|---|
| Infinite order | Is there a single word that never returns to the start, however often it is repeated? | Small film: `ab⁻¹` at `R` for fifths, played again and again on one segment. Yes for order 5 from `R` on [Lean: `infinite_five_iff`, `orderOf_five`]; for every order outside 2, 3, 4, 6 at large radius [Lean: `exists_radius_iff`]. |
| Percolation | Can a walk with only one rule go on for ever? | Small film: points of the window joined when `(z+w)ⁿ = 1`; the cluster of one point grows. An infinite cluster exists exactly when the group is infinite [Lean: `infinite_GG_iff_exists_infinite_switchCluster`]. |
| A second threshold | When is every point's journey infinite? | Still: a radius line with two marks. `T(5) = 2√(4-√5)`, and `T(n) = 2` for `n ≥ 8` [Lean: `superRadius_eq_of_admissible_equal`]. Still, because it compares two numbers. |
| Two different disks | What if the disks turn by different fractions? | Still or text only: `r_c(2,n) = 2 r_c(n)` [Lean: `Tensor.CrossingPower.CutSynthesis.Capacity.first_halfTurn`]. |
| Why walls do not settle 7 | Does the wall of one counter reach the critical radius for 7? | Text: no such one-counter wall works up to the critical radius when `φ(n) ≥ 6` [paper]. Here `φ(n)` counts the numbers up to `n` that share no factor with `n`; the page must use another letter than the golden ratio's. |
| Open problems | | List: an exact value for `r_c(7)`; whether `r_c(n)` is always algebraic, and a formula; whether `r_c(n) > g(n)`; words of infinite order for `n ≥ 7` just above the critical radius; written proofs of finiteness for 7 and 9. |

---

## Chapter 9. Checking the proof

**Opening question.** Why believe this?

### Central film: "From a sentence to its proof"

| # | On screen | Caption |
|---|---|---|
| 1 | The main theorem in words. | The claim, in words. |
| 2 | `matchTo`: words become the formal statement, piece by piece: "every radius", "finite", "if and only if". | The same claim, in a language a computer can check. |
| 3 | From the statement grow the two halves, and from each its lemmas, with the chapter pictures as thumbnails. | It rests on smaller statements. You have seen each of them. |
| 4 | The tree goes on to the library Mathlib and ends at three axioms. | At the bottom are the library Mathlib and three standard axioms. |
| 5 | Everything fades except the statement and the definitions it uses. | To trust the result you need to read only this much. |

**Exact.** The dependency tree from Lean; the statement `FiveDisk.finite_iff`; axioms `propext`, `Quot.sound`, `Classical.choice`. **Illustration.** Matching of words and symbols.
**Text.** What the independent comparison checks, what it does not check, and that the *pictures* are checked separately: the data of a figure is exact, the drawing between keys is not.

---

## Appendices

| Figure | Verdict |
|---|---|
| `extensionJump` | **stays a small film**, redone in the common look: a point crosses the rim, its image jumps. The jump is the content. |
| `disjointDisks` | **redone** as a small film: two disks that do not meet turn independently. A pair of points, one in each disk, has 25 positions, shown as a 5 by 5 table; the 24 turns `aaaa b aaaa b aaaa b aaaa b aaaa` fill it one cell at a time. |
| Lean guide, figures and their theorems | text and tables, no films. |

---

## Figures that stay still, with the reason

| Figure | Reason |
|---|---|
| `criticalChord` | A map for looking up names. Everything on it is there at once. |
| `unitSteps` | A legend of five arrows, compared side by side. |
| `levelPhases` | A table in picture form. The film beside it shows the motion. |
| `radiusThreshold` | One line that states the finished theorem. |
| The three caps (Ch. 7) | A comparison of three shapes. |
| Two thresholds (Ch. 8) | Two numbers on a line. |
| Labels and places (Ch. 5) | A count, with the arithmetic beside it. |

## Films, by strength

1. **4.4 "The tip and the line."** One moving thing, one still line, and the critical radius is the moment they touch.
2. **Chapter 2, "Cut, slide, repeat."** The surprise is real: turns by fifths make an irrational turn.
3. **Chapter 3, "Hold the point, move the disks."** A tangle becomes six dots, with the same ten turns shown both ways.

The weakest is the central film of **Chapter 7**. Marks and a corrected counter are bookkeeping, and the reader must hold the comb, the strip and the cap in mind together. It needs a cold reader early. If it fails, the fallback is a film of steps 1 to 4 and 8 only, with the correction in the text.
