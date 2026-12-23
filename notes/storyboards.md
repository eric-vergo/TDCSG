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

**Cast.** The two circles, the point `0`, its orbit (all places it can reach), the number of places above the
disks, a line of radii with a mark below them. New places are ochre; earlier ones have the color of the text.

| # | On screen | Caption |
|---|---|---|
| 1 `start` | Two circles at `r = 1.5` are drawn. The lens lights up, the point `0` comes. | Two disks overlap. A point sits where both can reach it. |
| 2 `left` | The left disk makes five turns, shown by five spokes and one dark sector in which the point rides. A mark stays at each place. | Each disk can be turned by a fifth of a turn. A turn carries only what is inside that disk. |
| 3 `right` | The right disk does the same. "9 places". The line of radii comes, with the mark at 1.5. | The other disk adds four more places. At radius 1.5 the point can reach 9 places and no more. |
| 4 `grow1` | The disks grow to 1.95 and the mark goes along; then 62 new places come in three parts. | Larger disks give the point more places: 71 at radius 1.95. |
| 5 `grow2` | The places so far take the color of the text, the disks grow to 2.05, 80 new places come. | At radius 2.05 there are 151. |
| 6 `grow3` | The same to 2.1, with 650 new places in six parts. | At radius 2.1 there are 801. |
| 7 `critical` (still) | The disks grow to `R`. Twelve parts come, in the order in which they are found; the number runs to 2375 and gives way to "infinitely many places". | At radius 2.149 the list never ends. However many places are found, there is always one more. |
| 8 `line` | All dims except the line of radii, and the marks of the first nine places become dots like the others: "every point: finite" below `R`, "some point: infinite" from `R` on, drawn thicker. | Below this radius every point has finitely many places. From it on, some point has infinitely many. |

**Why it is so.** A turn of the right disk after one turn of the left one would do nothing at `r = 1.5`, because
the point has left the right disk; so each disk turns five times (`opening`). Every radius a caption names is a
step of its own, so that it can be looked at. While the disks grow no place comes, and the words with the
radius are away: a radius that runs makes the page far slower to write. The number above the disks
counts the places on screen at each moment.

**Exact.** The orbit at each radius and its count [data: `place_counts`, `places_nested`]; the infinite orbit of
`0` at `R` [Lean: `infinite_orbit_zero_five`]; the statement of step 8 [Lean: `finite_GG_five_iff`,
`infinite_orbit_zero_five`]; the turns.
**Illustration.** The finitely many places drawn at `R`, those of the first 35 layers of the center graph
together with the 801 of the step before. The circles of the last steps have a radius less than `10⁻⁹` below `R`.
**Data.** `TDCSGFigures/Data/Films/Front.lean`.
**Text under the film.** "The exact radius is √(3 + φ), where φ = (1 + √5)/2 ≈ 1.618 is the golden ratio." This is the first use of `φ`.
**Care.** The film shows the orbit of one point. "Finite group" speaks of all points at once; the text under the film says so.

**Existing figures.**

- `criticalChord`: **stays still**, moved to Chapter 2. It is a labeled map of one configuration, used for reference.
- `orbitRadius`: **becomes this film.**

---

## Chapter 1. Two disks

**Opening question.** You may turn either disk as often as you like. How much can you scramble?

### Central film: "Building a word, one turn at a time"

**Claim.** A list of turns acts on a point one letter at a time, and a turn does nothing to a point outside its disk.

**Cast.** The two disks at `r = 2.13`; the point `z = 0.86`; the word, written as a row of letters above the disks;
an inset, four times larger, about the right center.

| # | On screen | Caption |
|---|---|---|
| 1 `start` | Both disks, the lens lights up, the point. | Two disks overlap. This point lies in both. |
| 2 `turnB` | The inset, an arrow with the letter `b`, and an open ring with the word "start" at the place of the point come. The right disk with five spokes turns clockwise by a fifth, carrying the point in its dark sector. The letter `b` is written. | Turn the right disk clockwise by a fifth. Call this move b. The point is close to the center, so it moves only a little. |
| 3 `again` | Again. Second `b`. | Turn it again. The point is still in both disks, but only just: the left rim is very near. |
| 4 `turnA` | The left disk turns. Letter `a`. The point leaves the right disk. | Turn the left disk by a fifth. Call this move a. The point swings out of the right disk. |
| 5 `idle` | The right disk turns and the point stays. The letter is written `(b)`, in gray. A dashed line from the right center to the point crosses the rim. | Now b does nothing to the point: it lies outside the right disk. |
| 6 `around` | Four more `a`. | Four more turns of the left disk bring it back to where the first a picked it up. |
| 7 `home` | `b b b`. The trail closes. | Three more turns of the right disk, five in all that carried the point, and it is home. |
| 8 `word` (still) | A brace under the letters: "a word". | Moves in a row, played from left to right, are a word. This word brings the point home. |
| 9 `other` | The inset, the trail and the first ring leave. The word is played, faster, on the point `0`, an open ring. A second row of letters is written, with every `a` in parentheses. "start" and "end" stand at two places. | The same word played on another point. Here every a does nothing, and the point ends somewhere else. |

The word performed in the film is `b b a b a a a a b b b`, with the idle `b` of step 5 as its fourth letter.

**Why it is so.** The turns about the right center move the point on a circle of the radius `0.14`, which its own mark
covers at the size of the film: hence the inset. The place after `b b` is only `0.015` inside the left rim, so the
trail of the five `a` runs along that rim; it is drawn under the circle, and marks stand at the places. Step 9 shows
that a word that brings one point home may move others.

**Exact.** Every position [data: `short_idle`, `short_stepAgrees`, `idleWalk_moves`, `otherWalk_ends`], also during
the turns. **Illustration.** Nothing.
**Data.** `idleWalk`, `shortWordIdle`, `trace`.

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

**Cast.** The two disks at `r = R`; the chord from `-E` to `E` through `0`; its pieces 1, 2, 3, thin where they start and thick where the turns carry them; the point `0`.
The disk that turns is tinted and shows five spokes, which a turn by a fifth takes to each other.

| # | Step | On screen | Caption |
|---|---|---|---|
| 1 | `fits` | The two disks at the critical radius. The chord is drawn from rim to rim, with a point on each rim. | At the critical radius, this chord just fits inside both disks. |
| 2 | `cut` | Two cuts mark the three pieces. Their numbers stand below the chord. | Cut it into three pieces. |
| 3 | `word1` | Word 1 is played on a thick copy of piece 1 as a chain of `turnAbout`. It lands on the chord, shifted, and gets its number above the chord. | A few turns carry piece 1 back onto the chord, shifted along it. |
| 4 | `word2` | Word 2, at nearly double speed. Piece 2 lands beside piece 1, at the end `E`. | Another list of turns carries piece 2 to the place beside it. |
| 5 | `word3` | Word 3. Piece 3 fills the gap at the end `-E`. | A third one carries piece 3 to the other end. |
| 6 | `close` | The picture turns until the chord is level and grows; the disks go. The chord is the upper row, "before". | Now leave out the turns, and look only at what they do to the chord. |
| 7 | `exchange` | The pieces go down to an empty copy of the chord, one after the other: the lower row, "after". | The three pieces fill the chord again, in a new order. |
| 8 | `bend` | Both rows bend until their ends meet: "before" is the inner circle, "after" the outer one. A short line marks the join. | Join the ends of the chord, before and after. |
| 9 | `turn` | The inner circle turns, and a number runs to 0.618. Its pieces stop beside those of the outer circle. **The still.** | The whole exchange is a single turn of the circle. |
| 10 | `jump` | The point `0` makes this turn three times and leaves a mark each time; a counter runs. | Follow the point 0, the middle of the chord. Each jump is the same turn and leaves a mark. |
| 11 | `many` | Thirty more jumps, faster. All marks stay. | The turn is not a fraction of whole numbers, so no mark is ever hit twice. |
| 12 | `open` | The circle opens to the level chord, with its 34 marks. | Cut the circle open again. Every mark is a place of the point on the chord. |
| 13 | `home` | The chord turns back and shrinks into the two disks. | So turns by fifths bring the point 0 to infinitely many places. Here are the first 34. |

**What the pictures changed.** The three words are three steps, so that each landing can be looked at. The
whole picture grows and turns instead of the camera, so lines and words keep their size. The second copy of the chord is the
lower row. There are two circles, because the turn can then be checked by eye: the pieces of one stop beside the same pieces of the other.

**Exact.** The three words on their pieces [Lean: `applyWord_word₁`, `applyWord_word₂`, `applyWord_word₃`], the shifts [data: `words_exchange`], the
marks of steps 10 to 13 [data: `marks_turn`], the infinite orbit [Lean: `infinite_orbit_zero`]. The drawn radius is less than `2⁻²⁰` below `R`, and places on the circle are rounded to `2⁻²⁴`. **Illustration.** The bending of the rows; the circles are not to the scale of the chord.
**Data.** `chordEnd`, `wordPath`, `pieces`, `images`, `mark`.
**Credit.** The upper bound `r_c(5) ≤ √(3+φ)` and this kind of argument are known [known: Hearn, Kretschmer, Rokicki, Streeter, Vergo, arXiv 2302.12950]. The exact threshold is the contribution of the finite half.

### Three small films: "Word 1", "Word 2", "Word 3"

One film for each word (`word-1`, `word-2`, `word-3`), with a step for each letter, for readers who want each turn; on the page they
stand together, one of them open at a time. The word stands under the disks, with a bar under the letter that is played. The caption says which
disk turns and which way. Before a letter that only just reaches the piece, a point marks the end on the rim, and the caption says so.
The still is the last step, with the piece landed. Everything is exact [Lean: `applyWord_word₁`, `applyWord_word₂`, `applyWord_word₃`; data: `tests_dichotomy` for the ends on the rims].

### Small film: "Why it needs this radius"

**Claim.** In smaller disks each of the three words misses a part of its piece, and the returns of the point `0` end.

| # | Step | On screen | Caption |
|---|---|---|---|
| 1 | `fits` | The chord from rim to rim; `r ≈ 2.149`. | At the critical radius the ends of the chord lie exactly on the rims. |
| 2 | `shrink` | The disks shrink to `r = 2.05`; the number runs. | Make the disks smaller, and both ends stick out. |
| 3 | `word3` | Word 3 on piece 3: at the first letter the part inside the left disk goes, the end stays. **The still.** | Word 3 begins with the left disk. The end outside the disk stays behind: the piece is torn. |
| 4 | `word2` | Word 2 on piece 2: torn at the second letter. | Word 2 fails at its second turn: the right disk leaves one end of the piece behind. |
| 5 | `word1` | Word 1 on piece 1: torn at the third letter. | Word 1 fails at its third turn: the right disk leaves one end of the piece behind. |
| 6 | `gaps` | The disks grow to `r = 2.13`. The chord turns level, and the four lost parts are shaded. | Nearer to the critical radius the lost parts are smaller, but they are there. Here they are shaded. |
| 7 | `follow` | The point `0` goes from place to place on half circles; a counter counts the returns. | Follow the point 0. Each arc is one whole word, which returns the point to the chord. |
| 8 | `miss` | After six returns it stops in a shaded part; an inset shows it there. | After six returns it lands in a lost part, and the next word misses it. |

The film tears the pieces at `r = 2.05`, because just below `R` the lost parts are too small to be seen. The same letters fail at every radius from 1.992 to `R`
[data: `failing_below`, `tests_dichotomy`]. The returns at `r = 2.13` are exact [data: `returns_below`]. The places where a rim cuts a piece are rounded; the half circles
are a choice of the drawing. The film shows that these words fail, not that the group is finite, and its caption says so.

**Other figures.**

- `criticalChord`: **stays still** as the map of the chapter (nothing in it moves; its use is looking up labels).
- `chordPieces`: **merges** into steps 2 and 7.
- `wordLoop1`, `wordLoop2`, `wordLoop3`: **become** the films of the three words.
- `chordOrbit`: **becomes** steps 10 and 11.
- `exchangedIntervals`: **becomes** steps 7 to 9.
- `radiusLineInfinite`: **merges** into the front page's radius line.

---

## Chapter 3. Following the centers

**Opening question.** The point jumps about in a tangle. Is there a calmer way to watch it?

### Central film: "Hold the point, move the disks"

**Claim.** Instead of moving the point, hold it still and move the picture. Then the disk centers that do the turning
form a walk: each step goes from one center to the other, always of length 1, and every center used lies in one fixed circle.

**Text before it.** "This is the word of Chapter 1 without the one letter that did nothing: ten turns, and each of them moves the point."

**Cast.** Both pictures are at half scale, so that the two centers are at distance 1, and one stands under the other, so that the point
is at the same place across in both. Above: the disks and the point `z = 0.86` at `r = 2.13`, its trail, and the ten letters in three rows with a bar under the one that is played.
Below: the held point `x`, the *window* (radius `r/2` about `x`), the two centers. A line from the center of a disk to its edge shows how the disk
turns, since the point is so near to the right center that its own turns about it are small.

| # | Step | On screen | Caption |
|---|---|---|---|
| 1 | `twice` | Above and below: the disks, their centers, the point. | Two disks and a point, drawn twice. |
| 2 | `turn` | Letter `b` in both pictures. | The first move, `b`, turns the right disk by a fifth, clockwise. The point goes with it. |
| 3 | `back` | Below, the whole picture turns back about the right center. | Below, turn the whole picture back. The point is where it was. The left center has moved instead. |
| 4 | `window` | Below, `create` the circle of radius `r/2` about the held point; the disks leave. | A disk can turn the point only when its center lies in this circle around the point, which is as large as a disk. We call the circle the window. |
| 5 | `keep` | Letter `b`, both pictures at once. The old left centers stay as dots, joined to the right center. | Now the same move again, in one go. Below, we keep every center that lies in the window. |
| 6 | `swing` | Five `a`. The right center swings round the left one. Four of its five places are outside the window and stay as open rings with dashed lines. | Five moves `a` turn the left disk. Its center stays, and the right center swings once around it. Four of its five places are outside the window. The gold line is the path of the point. |
| 7 | `star` (still) | Three `b`. The remaining dots appear. The picture below is a star of six centers. | Three more moves `b`. The ten turns above are a walk through six centers below. |
| 8 | `arrows` | The picture above leaves. In its place five arrows of length 1 from a left center, named `ζ⁰` to `ζ⁴`. | Every step from a left center to a right one is one of these five arrows, all of length 1. |
| 9 | `match` | A copy of each arrow slides, without turning, to its edge of the star. | Each edge of the star is one of the arrows, and each arrow occurs once. |
| 10 | `count` | Five counters, `n₀` to `n₄`. A ring goes two steps along the star; a bar marks the counter that changes. The names of the three centers met so far. | Give each arrow a counter. A step forward along the arrow adds 1 to it, and a step backward takes 1 away. |
| 11 | `names` | The ring goes through the rest of the walk, and each center gets its name. | The five counts are the name of a center. Back at the start, all of them are 0 again. |

**Why it differs from the first plan.** Side by side the pictures were too small on a phone. The first turn is shown in two stages, as the text tells it: the same turn below, then the whole picture
turned back. The point draws no tangle in this word, but one full circle and a small one; the trail above and the star below are the comparison of the still.
The trail is drawn under the edge of the left disk, which it nearly touches, so that both lines are seen.

**Text after it.** "We call the five arrows ζ⁰, ζ¹, ζ², ζ³, ζ⁴: ζ⁰ points to the right, and each next one is turned by a fifth of a turn. The counters are numbered the same way, from 0 to 4, so the third counter is n₂. A step from a
left center goes forward along an arrow; a step from a right center goes backward along one. The steps alternate between the two, so the five counters add up to 0 at every left center and to 1 at every right center."

**Exact.** All keys and all turns [data: `short_frames`, `short_stepAgrees`, `short_component`]; the passage from words to
walks in general [Lean: `framed_of_mem_orbit`, `exists_centerReach_of_mem_orbit`]. **Data.** `frames`, `pivot`, `pointOf`, `shortWord`.

### Closing film: "Near is not enough"

**Claim.** The window is small, yet labels with huge counts can sit in it. So the window alone proves nothing.

| # | Step | On screen | Caption |
|---|---|---|---|
| 1 | `four` | A walk of four unit steps to `(0,1,-1,-1,1)`, forward and backward in turn, while the five counters and the number of steps run. Its end gets a ring. | Four steps from the start. The five counts say where we are: 2.236 away. |
| 2 | `nearer` | The walk leaves, its end stays as a dot. A walk of four steps to `(2,-1,0,0,-1)`. | Other counts, a nearer place: 0.618 times as far as before. |
| 3 | `eight` | Eight steps to `(-2,2,-1,-1,2)`. | Eight steps, larger counts, and again 0.618 times as far. |
| 4 | `twelve` | Twelve steps to `(4,-3,1,1,-3)`. | Twelve steps. The counts grow, and the place comes nearer. |
| 5 | `twenty` | Twenty steps to `(-6,5,-2,-2,5)`. | Twenty steps, to a place at distance 0.326. |
| 6 | `many` | Thirty-two steps to `(10,-8,3,3,-8)`. | Thirty-two steps. One counter is at 10, and the place is only 0.202 from the start. |
| 7 | `row` (still) | The walks leave. The six places on one line, each with its counts on a stem. | The six places side by side. From right to left the counts grow. |
| 8 | `circle` | A small circle about the start, and the dots of the next three places in it. | This small circle about the start holds one of the six already. The dots still nearer are the places that come next. |
| 9 | `closer` | The neighborhood of the start is enlarged by `φ⁵ ≈ 11`, and with it a circle that is as much smaller, until it is as large as the first one was. The dots are where they were, with the counts of the labels number 5 to 10. | Now a circle about eleven times smaller, enlarged with the picture until it is as large. The picture is the same, with larger counts. |
| 10 | `end` | Enlarged by `φ³` once more, with a third circle; the counts reach 466. | So a small circle has room for counts as large as you like. Nearness alone does not stop them. |

**Exact** [data: `near_labels`, `nearPaths_spec`, `near_distances`; `labelAt_spec` for the labels up to number 18]. That this goes on for every `k` follows from the recurrence `n_{k+2} = n_k - n_{k+1}` in one line [paper].
The picture is enlarged by one factor `φ` at a time: then each place goes exactly to that of the label before it, and the stems stay. Steps 7 to 10 are added to the first plan: with the places side by side the reader sees the rule, and the enlargement shows why no circle is too small.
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
| 1 | The six centers fade in, then the five steps between them; walker at `0`. | the window fills the picture | window | "The walk of the last chapter, in its window." |
| 2 | Walker `0 → e₀`; its way stays as a bold line. | | centers | "One step to the center in the middle." |
| 3 | Walker `e₀ → e₀ - e₂`. A round inset, 16 times, shows the walker just inside the rim. | goes to the side of `e₀ - e₂` | | "Another step, to a center just inside the rim." |
| 4 | The inset goes. Four dashed spokes grow from `e₀ - e₂` and end in open rings outside the window; each ring grows for a moment. | widens so that all rings are in view | walker | "Every other step from here leaves the window." |
| 5 | Walker returns `→ e₀`. | | spokes, faint | "The only way on is back. Why?" |

The still is step 4. The rings grow and do not change color: a filled ring looks like a center. The caption of step 3 says "just inside", because the walk never leaves the window.

**Exact** [data: `short_component`, `short_neighbours`, `short_windowMargin`]. The leaf is at `1.0574` from the window's center, the rim at `1.065`; the four other places are at
`1.178`, `1.242`, `1.944` and `1.969`. The gap at the rim is `0.0076`, about two pixels at page width, so step 3 has the inset.

### 4.2 Figure: "Floors and stairs" (small film)

**Text before it.** "Watch one counter and forget the others. Its value tells which *floor* the walk is on. A step in that direction climbs or descends one floor. The other steps stay on the floor."

| # | Moves | Caption |
|---|---|---|
| 1 | The star of six centers over two empty shelves, floors `0` and `-1`. Beside each center, the value of `n₂` is written. | "The third counter, n₂, at each center. (We number them from 0.)" |
| 2 | A copy of each center slides to its shelf with its number: first the five of floor `0`, then the one of floor `-1`. The steps go along and bend, since the shelf has other centers between their ends. | "Sort the centers by this counter. Five are on floor 0, one is on floor −1." |
| 3 | The one step between the shelves becomes a bold line, then the same step in the window. | "One step joins the two floors. It is the stair between them." |

The still is step 3. The shelves are under the window, as in film 4.5, and not beside it: side by side, the picture is too small on a phone. The star stays in the window, faint, so that the stair is seen in both places.

**Text after it.** "In the proofs a floor is called a *level* of the counter. To go from floor 0 to floor −5, a walk must use a stair at every floor in between. So one floor without a usable stair would stop it."

**Exact** in the window [data: `shortFloors_spec`]. The places on the shelves are an illustration; the caption of step 2 says "sort", and the caption of the film says that only the floor has a meaning.

### 4.3 Film: "Where the stairs stand"

**Claim.** On each floor the stairs can stand only on an evenly spaced comb, and the next floor's comb has slid by 0.618 of a spacing.
**Text before it.** "Turn the window so that the direction we watch points to the right. A stair is then a horizontal step of length 1. Mark its midpoint. We only ask how far left or right of the window's center the midpoint is."
**Cast.** The window turned by `ζ⁻²`; one stair with its midpoint; an axis under the window with its center marked; the lines.

| # | Moves | Held | Caption |
|---|---|---|---|
| 1 | The stair of film 4.1 becomes an arrow, and the window turns until the arrow points right. | six centers | "Turn the picture so that the third direction points right." |
| 2 | The midpoint of the stair is marked and drops onto the axis; its distance from the center is measured. | window | "The midpoint of this stair is 0.557 to the left of the window's center." |
| 3 | The other centers go. Eleven more stairs up from floor −1 appear, then the lines through the midpoints: the two near the center, then the others. | axis | "Every stair up from floor −1 has its midpoint on one of these lines. They are 1.118 apart." |
| 4 | The stairs go. Floor `-1 → 0`: the lines slide right by `0.618` of a spacing. A dashed line stays at the old place, and the way is measured. The floor number changes. | axis | "One floor up, the lines have slid by 0.618 of the spacing." |
| 5 | The same slide to floor `1`. | axis | "On floor 1 they have slid by the same amount again." |
| 6 | The same slide to floor `2`. | axis | "On floor 2, once more." |
| 7 | The same slide to floor `3`. | axis | "And on floor 3." |
| 8 | The window goes. The lines shrink to a row, and the rows of the other floors appear below, floor `-1` at the bottom. | center line | "Each floor has its own comb of lines." |

The still is step 3. The axis is under the window, because the stair is only 0.04 below the window's center: on a line through the center the drop of the midpoint could not be seen. The stairs of step 3 show what the lines are for; they are exact, three on each line, and most of them reach out of the window (`moreStairs`).

**Reason in plain words (under the film).** "Fix the counter we watch. A stair goes up from a left center, and there the five counters add up to zero. Along the direction we watch, a step moves the center by 1.
Steps along the two neighboring arrows both move it by 0.309 to the right, and steps along the two far arrows both by 0.809 to the left. So only two sums matter: that of the two neighboring counters and that of the two far ones. Since all five add up to zero, the first sum
fixes the second. One whole number k is left, the sum of the two neighboring counters. Raising it by one lowers the far sum by one and moves the stair by 0.309 + 0.809 = 1.118. This is L."

**Statement 4.3.** *Watch counter `j`. Let `x` be the window's center and let `c` be its horizontal part after the picture is turned so that arrow `ζʲ` points right, that is `c = Re(x ζ⁻ʲ)`. For a left center on floor `m`, the midpoint of its stair lies at
`(1 + φ/2) m + 1/2 - c + L k`, measured from the window's center. Here `φ = (1 + √5)/2`, `L = φ - 1/2 = √5/2`, and `k` is the whole number `n_{j+1} + n_{j-1}`, with the numbering of the counters going round from 4 to 0.* [Lean: `re_proj_mul_conj_dir`]

**Exact.** Teeth at every key. For `r = 2.13`, `x = 0.93`, direction 2, the tooth nearest the center is at

| floor | −3 | −2 | −1 | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|---|---|---|
| offset | 0.298 | −0.130 | **−0.557** | 0.134 | −0.293 | 0.398 | −0.029 | −0.456 |

**Data.** `nearestPlace shortX 2 m`; the slide is `1 + φ/2 = φ L`, which is `0.618 L` beyond one whole spacing. The comb therefore looks the same after sliding by `1.618 L` or by `0.618 L`; the film shows the shorter slide, and its caption says so.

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
**Cast.** The horizontal line through the center of the window, with the points where a comb crosses it; the circle on which it is
rolled up (circumference `L`, drawn larger); a green arc at the top, "outside the strip"; the floors as a tower of shelves beside the circle, as in film 4.5. `r = 1.8`, `x = 0.87`, counter 0.

| # | Name | Moves | Camera | Caption |
|---|---|---|---|---|
| 1 | `points` | The window with its strip. The lines of floor 0, the horizontal line, the crossing points. | about the window | "The lines of one floor cross the middle of the window. The crossing points are 1.118 apart." |
| 2 | `roll` | Window and lines fade. The horizontal line bends until it goes around once for each spacing: five points, then one. | | "Roll this line up on a circle that is 1.118 around. All its points become one point." |
| 3 | `arc` | The green arc of length `2η` is drawn. | | "The strip is rolled up too. It covers the whole circle except this arc." |
| 4 | `up` | The tower comes. A hand turns the point from floor 0 to 1, 2 and 3, and a second mark climbs the tower. Floor 3 becomes a wall. | moves to circle and tower | "One floor up, the point moves on by 0.618 of the circle. On floor 3 it lands in the arc: floor 3 is a wall." |
| 5 | `floors` | On to floor 13, back to 0, down to −13. Each floor leaves a mark. The still. | | "Thirteen floors up and thirteen down. The walls are the floors −10, −2, 3 and 11." |
| 6 | `many` | The tower is lowered to the floors −60 to 60. The marks of the others come by threes in each direction, their walls with them; a number counts to 121. The point stays at floor 0, with a 0 beside it. | | "The part 0.618… is irrational. The point is never twice in one place, and it comes back to the arc again and again." |
| 7 | `start` | All marks turn together, to `x = 0.5` and then to `x = 0`. The tower gets the walls of the new start. A bracket marks a gap of 8 floors each time, with the seven floors between as faint lines. | | "Start anywhere, and other floors are walls. But at $r = 1.8$, among any 8 floors in a row, one is a wall." |

**Changed from the first storyboard, with the reason.** The floors are a tower beside the circle and not a row, so that up is up as in film 4.5. The film
starts at floor 0 and reaches the wall 3 after three slow turns; from −13 upward the first wall came late. The range is −13 to 13 as in film 4.7, which adds the wall 11.
The marks of the floors beyond ±13 are short lines, because 121 disks hide the arc. Step 7 gives the bound 8 for this radius; the statement for every radius stays in the text.

**Statement 4.6 (walls recur).** *Let `0 ≤ r < √(3+φ)`. There is a number `K` such that for every point, every counter and every floor `z`, one of the floors `z - K, …, z + K` is a wall.* [Lean: `exists_isGoodLevel`]
**Plain reason.** "Finitely many marks already come within `η` of every place on the circle. Take that many floors."
**Exact.** Walls among the drawn floors (`roll_spec`, `start_walls`, and the tests of the film for −13 to 13 and −60 to 60). Places on the circle are drawn within `10⁻⁶`.
**Illustration.** The shapes of the line in step 2; at each of them the lengths along the line are true up to one common factor.
**The bound 8 of step 7** [paper]. Five floors turn the point by `δ = 5(φ - 1) - 3 ≈ 0.090` and eight floors by `-δ'`, `δ' = 5 - 8(φ - 1) ≈ 0.056`. The arc, `0.154` of the
circle, is longer than `δ + δ' = 0.146`. So from each of its points one of the two turns stays in the arc: after a wall there is another at most 8 floors higher. The test
`eightDo` checks the inequality exactly. It fails at `r = 1.9`.
**Fraction of walls** (a remark, not needed): `2η/L`, about one floor in 6.5 at `r = 1.8` and one in 110 at `r = 2.13`. [paper: equidistribution of an irrational rotation, known]

### 4.7 Film: "No walls left"

**Claim.** The walls disappear exactly at the critical radius.
**Cast.** Counter 2 at `x = 0.93`; the circle of film 4.6 with the marks of the floors −13 to 13, which never move; the tower; the radius as a running number; a round
inset inside the circle, which enlarges its top.

| # | Name | Moves | Caption |
|---|---|---|---|
| 1 | `four` | `r = 1.8`: the walls −9, −1, 7, 12 come, on the circle and in the tower. | "The third counter of our walk, in small disks. Four of these floors are walls." |
| 2 | `fewer` | The radius grows and rests at 1.9 (walls −1, 7, 12), 1.95 (−1, 12) and 2 (−1). | "Larger disks leave a shorter arc, and fewer walls." |
| 3 | `last` | `r = 2.13`. The inset opens, 12 times. The still. | "Now the arc is a sliver. One of these walls is left: floor −1, which stopped our walk." |
| 4 | `none` | The inset goes to 40 times, and `r` to 2.141: the end of the arc passes the mark of floor −1. | "The disks grow a little more, and floor −1 is a wall no longer." |
| 5 | `far` | The tower is lowered to the floors −240 to 240. The two walls come in it, and their marks in the inset. | "The nearest walls are now the floors −234 and 143. Below the critical radius there are always more." |
| 6 | `closed` | `r → R`: the arc closes to a point in the inset, and each of the two walls goes when the end of the arc passes its mark. | "At the critical radius the arc closes to a point. No floor is a wall." |
| 7 | `flat` | The circle is unrolled to the line in the window. The lines slide by one and a half spacings and rest with one in the middle. | "Unroll the circle: the strip is exactly as wide as the spacing. However the lines slide, one of them is in the strip." |

**Changed from the first storyboard, with the reason.** The inset is new: at `r = 2.13` the arc is five points long and lies under the mark of floor −1. Losing the
last wall and finding the far ones are two steps, so that each rests. Step 7 is new: it shows the one-line reason, which the closed arc alone does not.

**Exact** [data: `rowWalls_eq`, `farWalls`] for steps 1 to 5; that −234 and 143 are the only walls of the lowered tower is a test of the film. Steps 6 and 7 are drawn at a radius less than `10⁻⁹` below the critical one.
Always more walls [Lean: `exists_isGoodLevel`]. No wall at the critical radius [Lean: `TDCSGExamples.not_isGoodLevel`; paper, one line]: with `η = 0` a wall would need every line of its comb to be farther than `L/2` from the
window's center, but lines spaced `L` apart always leave one within `L/2`. The unrolling is an illustration.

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
The window is turned so that a step that raises the third counter goes straight up, in the window as in its row.
A small arrow under each row shows the direction of its counter.

| # | On screen | Caption |
|---|---|---|
| 1 | Window left, five rows right, the floors `-6` to `6`. Walker at `0`, a dot on floor 0 of each row. | The same radius, another point. Beside the window stand its five counters, all on floor 0. |
| 2 | The arrows appear. The first four steps, slowly; each moves the dot of another row. | Each step moves one counter by one floor. The small arrows say which way in the window is up for each counter. |
| 3 | Nine steps, faster. The third dot is on floor `-4`; the wall at `-5` appears. | Nine steps later the third counter is on floor −4. Below it, floor −5 is a wall. |
| 4 | Last step, to `(0,3,-5,4,-2)` at the rim. Four spokes fail. | The next step touches the wall. No other step stays in the window: a dead end. |
| 5 | The walker returns. | The walk has to turn back. |
| 6 | The whole component grows from `0`, layer by layer, 23 layers. Rows fill with the floors taken; steps and centers are counted. | Now follow every possible walk at once. New centers appear for 23 steps. |
| 7 | The two last centers are marked, and their other steps leave the window. Steps: 24, centers: 131. | The two centers found last are dead ends, so step 24 finds nothing new. There are 131 centers, and no more. |
| 8 | The nearest wall on each side of each range: `-87` and `2`; `-16` and `128`; `-5` and `139`; `-5` and `139`; `-16` and `128`. Far walls are arrows with numbers. This is the still. | Every counter has stayed between its walls. Most walls are far away: the green numbers are their floors. |
| 9 | The two stairs at a wall are drawn in green in the window. | Only two of the 144 steps are stairs at a wall. For this point the window simply has no more centers to reach. |

**No following view.** A step is almost half as long as the window is wide, so a view that shows the walker
and his next center shows nearly the whole window. The view stays, and the rows stay beside it.
**Exact** [data: `long_path`, `long_layers`, `long_component`, `long_extent`, `long_goodCrossings`, `rangeWalls_eq`, `floor_two_isWall`].
**Illustration.** The heights of the floors.
**Honesty.** For this point only two stairs, mirror images of each other, stand at a wall: floor `-5` of the third and of the fourth counter. The first counter also has a wall close by, floor `2`, just above its range, but no walk gets to that floor. All other walls are far off, for example `-87` for the first counter; the walk
stops long before them, because the window happens to have no more connected places. Step 9 says so. The walls matter because they give a bound that works for every point at once.
**Walls in the data and in step 8.** `long_walls` lists the walls outside floors −2 to 2, which the proof can use whichever way the walk starts; for the first counter these are `-87` and `57`. The floor `2` of step 8 is a wall by `floor_two_isWall`: its line is outside the strip by `0.00016`.

### Second film: "The box"

**Claim.** Five pairs of walls leave finitely many labels, with the same bound for every point.
**Cast.** One point, `z = 0`, at two radii. At `r = 2.1317` a walk of 265 steps touches a wall below and a wall above;
it is drawn as a graph, the floor of the third counter after each step. At `r = 1.95` the walls are near, and the
window with its 18 centers stands beside the five rows, as in the central film.

| # | On screen | Caption |
|---|---|---|
| 1 | The graph: floor 0, the wall at `-28`, the wall at `27`; the walker on floor 0. | One counter of a walk that starts on floor 0. There is a wall below it and a wall above it. |
| 2 | The walk goes down for 88 steps. An inset shows the place where it touches. | After 88 steps the walk touches the wall below. There it is in a dead end. |
| 3 | It goes up to the last step, 265. A second inset. | It has to turn back. Much later it touches the wall above, in a dead end again. |
| 4 | One more step, back to floor 27. The inset stays. | If a walk starts between two walls and its first step does not cross one, it can touch both but pass neither. |
| 5 | `r = 1.95`: the window with the first center, and one row, with walls at `-7` and `6`. | The same point with smaller disks. The walls of this counter are closer now. |
| 6 | The four other rows with their walls. | Do this for all five counters. |
| 7 | A walk of five steps, one in each counter. The five dots are joined by a line, and the label `(1,-1,1,-1,1)` is read off. This is the still. | Each center is one choice in every row. |
| 8 | All 18 centers in the window. Three of them light up one after the other, each with its line through the rows; then all 18 lines. | From this point a walk can reach 18 centers. Each of them is one such line through the rows. |
| 9 | `10 · 15 · 15 · 15 · 15 = 506 250` choices. | However a walk goes, its counters stay in these rows. There are many choices, but finitely many. |

**How a wall is drawn.** A thick line on its floor `m`, as in Chapter 4, and a pale band up to the floor `m + 1`,
for the stairs up from `m`. A walk that starts well between two walls stays on the floors from the lower line
to the upper edge of the upper band; this gives the numbers of choices in step 9.
**Which walls.** Those of the proof: the nearest at floor `-3` or below and at floor `3` or above. The second and
the fifth counter have one more wall, at floor `2`; the figure caption says so.

**Text under it.** "The walk starts on floor 0 or 1. We take the lower wall at floor −3 or below and the upper wall at floor 3 or above, so the first step cannot cross either."

**Exact** [Lean: `mem_or_exists_adj_of_leaf`, `exists_abs_le_of_centerReach`, `finite_GG_of_lt`; data: `boxWalk_spec`, `box_walls`, `componentRows_eq`].
**Illustration.** The heights of the floors, and the mark on its way along the graph, which goes straight.

**Other figures.**

- `componentOfZero`: **redone** as data of "The box"; its 18 labels are a readable size.
- `walkToLeaf`: **becomes** steps 1 to 5 of the central film.
- `coordinateBox`: **becomes** steps 6 to 8 of "The box".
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

**Claim.** Almost the same wall works, once a visit to the small cap at the top of the window is not counted as a climb.
**The story.** Floor 0 is a wall, and yet the walker climbs from it. The film shows first that the wall seems broken, and then why it is not:
every visit to the cap ends on the floor where it began. No signs, marks or formula for the corrected counter are on screen; the shelves show it.
**Cast.** Above, the window for order 8, with the strip and the lines of film 4.5, now lying on their sides. Below, the floors as shelves, with the walker under its place in the window. The cap and its copy one step lower are plum. Bold steps are stairs.
**Radius.** `r = 1.71`, start `0.854 i`, `T = 0.853`, the example of the chapter's text. A radius of `1.70` does not serve: no stair leaves the strip below `r = A + B ≈ 1.7071`, so there the correction is not needed.
**Floors.** Floor 0 is the foot of the stairs to the cap, so the counted floors run from 0 to −7.

| # | On screen | Caption |
|---|---|---|
| 1 `steps` | Eight arrows from one point; dashed levels at 0, ±0.707, ±1. | Eight steps, all of length 1. Watch only how far each one goes up or down. |
| 2 `floors` | The walker takes a level step, a stair, an upright step and a stair, in the window and on the shelves. | Count only the slanted steps: each is a stair to the next floor. Level and upright steps stay on the floor. |
| 3 `strip` | The strip with its name; the lines of floor −2, then −1, each with the midpoint of the stair just taken. | As in Chapter 4: the midpoints of stairs lie on evenly spaced lines. On floors −2 and −1 one line falls in the strip. |
| 4 `wall` | The lines of floor 0; inset at 200 times at the upper edge of the strip; shelf 0 turns green. | In Chapter 4 the walker could go on only by stairs with midpoints in the strip. On floor 0 both lines miss it, by 0.001 or less. So floor 0 should be a wall. |
| 5 `cap` | The walker climbs to the cap; the midpoint of the stair is on the line outside the strip. On the shelves it is above the wall. | Yet a stair fits there. It leads to a tiny cap at the top of the window. (The cap is drawn deeper than it is.) |
| 6 `through` | It goes down on the other side. | In Chapter 4 such a stair led to a dead end. Here the walker leaves the cap by another stair, back to floor 0. |
| 7 `copy` | Up again, straight down to the copy; seven dashed steps fail. | The only other way out of the cap is straight down, to a copy of it. From there every step but the one back up leaves the window. |
| 8 `count` (still) | On the shelves the way over the wall becomes dashed, "not counted", and the walker goes back along floor 0. | So every visit to the cap ends on the floor where it began. We do not count it as a climb. |
| 9 `all` | The 64 places, spreading from the cap, above and on their counted floors; the 38 other stairs with their midpoints. | All other stairs have their midpoints (squares) in the strip. So with this count the walk never passes the wall. The dots are all its 64 places. |
| 10 `heights` | The view goes to the window; 15 horizontal lines through the places. | The next wall down is floor −577. Between two walls there are only finitely many floors, so only finitely many heights: here 15. |
| 11 `turn` | Everything turns by an eighth, and 15 new horizontal lines appear; the two through one place are bold. | Turn the picture by an eighth, and the same is true again. The two heights together fix a place. |
| 12 `barely` | Cap and copy in their true width, as thin bars. From the corner of the copy, a dashed stair up; inset at 200 times at its end, outside the rim. | One stair must stay impossible: this one, up from the corner of the copy. It ends just outside the window. (Cap and copy now have their true width.) |
| 13 `critical` | `r` runs to 1.7114 and the rim comes to the end of the stair. | At the critical radius, about 1.711, the rim reaches the end of this stair. |
| 14 `climb` | The inset leaves. The walker goes from floor 0 to the cap on floor 1, down to the copy, still on floor 1, and up the second stair to floor 2. | Now a visit to the cap can end two floors higher, past the wall. So we can no longer leave visits uncounted, and the argument fails. |

**Exact** [data: `TDCSGFigures/Films/OtherWalls/Data.lean`]. The walk and its floors (`walkAt_spec`, `visit_spec`, `floors_spec`), the way out of the copy (`copy_spec`), lines, strip and walls (`stairs_spec`, `walls_spec`: the next wall below is floor −577), the heights (`heights_spec`), and the visit at the critical radius (`critical_spec`): its second stair ends on the rim there, and `0.0007` outside at `r = 1.71`.
The general statements are those of the chapter [Lean: `finite_GG_eight_of_lt`, `finite_GG_ten_of_lt`, `finite_GG_twelve_of_lt`, `finite_GG_of_cap_barriers`]. "The argument fails" is about this argument; that the orbit is infinite there is Chapter 6.
**Illustration.** The caps are drawn from the height `0.8` instead of `0.853`; at true size they are slivers. In steps 12 to 14, where the corner matters, they have the true width of the critical radius and are thin bars. The heights of the shelves are a choice. The last radius is less than `10⁻⁸` below the critical one.
**Other orders.** Order 10, `r = 1.54`, start `0.769 i`, and order 12, `r = 1.37`, start `0.682 i`, have walks with 60 and 28 vertices [numerical]. In order 12 the two climbing heights are `√3/2` and `1/2` and the horizontal unit step counts twice, so order 8 is easier to explain.

**Other figures.** *The three caps* (new, still): orders 8, 10, 12 side by side with corners `(0.854, 0.061)`, `(0.769, 0.059)`, `(0.683, 0.085)`. A comparison at a glance; motion would show nothing.

---

## Chapter 8. What else is known

**Opening question.** Four orders are settled. What about the others, and what happens beyond the critical radius?

A survey: short sections, one picture each, no long proofs. The central film is the map; the others are small.

### Central film: "The map of critical radii"

Order to the right, radius upward from `r = 1`, where the disks touch. A filled point is exact, a flat bar is an
interval between proved bounds, an open ring is computed. The still is step 5.

| # | On screen | Caption |
|---|---|---|
| 1 | One upright line at `n = 5`. Beside it two disks grow with the running radius; the line grows with them, thin and "finite" up to a point, thick and "infinite" above it. | One upright line for each order. For order 5, turns by fifths, the group is finite below the critical radius, and infinite from there on. |
| 2 | Points with their formulas at 5, 8, 10, 12. "Always finite" over 6. | Four critical radii are known exactly. For order 6 there is none: that group is always finite. |
| 3 | A bar at `n = 7`. A round inset, enlarged 80 times: a finite part from below up to 1.621, an infinite part from above down to 1.62358, a gap with a question mark. | For order 7 the critical radius lies between 1.621 and 1.62358. The exact value is not known. |
| 4 | Open rings at 9 and 11 with rounded values. | For the orders 9 and 11 there are only computed values: open rings, no proof. |
| 5 | The curve `g(n) = \|2 - e^{2πi/n}\|` is drawn from left to right; the region under it is shaded, "always finite". All points lie on or above it. Order 6 has the word "none". | Proved: no critical radius lies below this curve. |
| 6 | The map is squeezed sideways. The orders 13 to 60 come in as small rings, down along the curve to 1. | Now the orders up to 60. The new points are computed, not proved. All points come down to the curve, and both go down to 1. |
| 7 | From 25 on a second curve above, the proved upper bound; the band between the two closes toward 60. | From order 25 on this much is proved: the critical radius lies in the band. For large orders the band closes. |

**Changes made after seeing the pictures.** Step 1 is new: without it nothing on screen says what a height means, or that a
point separates finite from infinite. Order 6 has its word, because a reader sees the empty place. The old last step is
two steps, the computed points and the proved band, so that the two kinds of knowledge are not mixed. The inset is a drawing
of its own: a view of the map enlarged 80 times has no room for the two numbers.

**Statuses.** Exact values [Lean]; `1.621 < r_c(7) ≤ 1.623576155884372` [Lean: `Seven.frontier_lt_criticalRadius`, `RotationCentres.seven_upper`]; `r_c(9) ≈ 1.408482`, `r_c(11) ≈ 1.290582` [numerical, known: arXiv 2302.12950]; lower bound `g(n)` [Lean: `norm_two_sub_exp_le_criticalRadius`]; upper bound `g(n) + 272|1-q|⁴`
for `n ≥ 25` [Lean: `criticalRadius_le_norm_two_sub_exp_add`]; the expansion `1 + θ² - (7/12)θ⁴ + O(θ⁶)` [paper], not in the film; the rings from 13 to 60 [numerical, same source]; order 6 [Lean: `finite_GG`].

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

The still is step 8.

| # | On screen | Caption |
|---|---|---|
| 1 | The main theorem in words, a line for each piece. | The claim, in words. |
| 2 | The words go to the left. A dotted line leads from each piece to its symbols on the right, one after the other. Then the symbols light up one after the other, each as it comes into the statement below. | The same claim, piece by piece, in a language that a computer can check. |
| 3 | The statement goes to the top. Under it two boxes, "finite below" and "infinite from there". | It has two halves: finite below the critical radius, infinite from there on. |
| 4 | A box for Chapter 2 with the two disks and the chord in three pieces, and three statements as open rings. | The infinite half: three sequences of moves slide the three pieces of a chord, for ever. You have seen this in Chapter 2. |
| 5 | A box for Chapter 3: the window with the six centers. | The finite half: a place is a center and a turn, and the centers stay in the window. |
| 6 | Boxes for Chapter 5, a counter that goes to and fro between two walls, and Chapter 4, the lens and the line. | Walls keep the counters of the centers in a box. So there are finitely many places. |
| 7 | Lines down from the lowest statements to a bar "the library Mathlib"; under it the three axioms. | At the bottom are the library Mathlib and three standard axioms. |
| 8 | The rings are filled from the bottom up, each after those that it uses; at the end a check mark beside the statement. | A computer has checked every statement, from the axioms up. |
| 9 | Everything fades but the statement. Above it come the two definitions, as they stand in the source. | To trust the result you need to read only this much: the claim and two definitions. |

**Changes made after seeing the pictures.** Step 2 is a table and not a `matchTo`: words and symbols have no letters in common, so a
change of shape showed only a blur across the other lines. The tree grows in four steps, one for each part, since sixteen
statements at once cannot be read; they are rings without words, each lower than all that use it, and the pictures and captions say what they are about. Step 8
is new: it answers the question of the chapter.

**Exact.** The dependency tree from Lean; the statement `FiveDisk.finite_iff`; axioms `propext`, `Quot.sound`, `Classical.choice`. **Illustration.** Which words go with which symbols, the places of the rings, the lines to Mathlib. Step 8: the check is that of the Lean kernel; the order of the filling follows the uses, not the clock.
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

The central film of **Chapter 7** carries the most bookkeeping. It has one idea in each step and shows the corrected counter as a walker that stays on its shelf. If a cold reader still gets lost, the fallback is steps 1 to 7 and 12 to 14, with the correction in the text.
