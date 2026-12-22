/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Astra, Claude
-/
import VersoManual
import VersoBlueprint
import PILeanVerso
import TDCSGFigureTheorems
import TDCSG.CriticalRadius.Five

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

/-- Interpret a letter of the PILean orbit engine in the proof library. -/
private def proofLetter : TDCSGFigures.Early.Letter → TDCSG.Letter
  | .a => .a
  | .aInv => .aInv
  | .b => .b
  | .bInv => .bInv

/-- The three displayed words are the three words of the interval-exchange proof. -/
private theorem displayedWords_eq :
    [TDCSGFigures.Early.word₁, TDCSGFigures.Early.word₂, TDCSGFigures.Early.word₃].map
      (List.map proofLetter) = [TDCSG.Five.word₁, TDCSG.Five.word₂, TDCSG.Five.word₃] := rfl

set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "The chord that never repeats" =>

%%%
tag := "chord"
htmlSplit := .never
-- Film place: film "Cut, slide, repeat", steps 1 to 8 (notes/storyboards.md, Chapter 2).
-- It stands here, under the opening text; the figure "critical-chord" stays below it as the map.
%%%

_Turn a disk by a fifth, five times, and everything is back where it began. How can turning by
fifths never come back?_

With one disk it always does. With two overlapping disks it need not, and we show this for one point:
$`0`, halfway between the two centers. We take the radius $`R=\sqrt{3+\varphi}\approx2.149`, where
$`\varphi=(1+\sqrt5)/2\approx1.618` is the golden ratio, and one straight segment through $`0`.
Three lists of turns cut this segment into pieces and put the pieces back in another order.
Repeating this carries $`0` to a new place every time. So at $`R` and every larger radius the group
$`GG_5(r)` is infinite.

# A chord that just fits

%%%
tag := "chord-fits"
number := false
%%%

Put the disk centers at $`-1` and $`1`. Write $`\zeta=\exp(2\pi i/5)` for the arrow of length one
that points $`72^\circ`, a fifth of a full turn, above the horizontal; $`\zeta^2` points
$`144^\circ` above it. The segment runs from $`-E` to $`E`, where
$$`E=\zeta-\zeta^2\approx1.118+0.363\,i.`

We call it the _chord_. At the radius $`R` it just fits inside both disks: $`E` lies on the rim of
the left disk and $`-E` on the rim of the right one, and the rest lies inside both.

:::figure TDCSGFigures.criticalChord (label := "critical-chord") (inline := true) (links := TDCSGFigures.criticalChord_spec) (alt := "Two overlapping disks about minus one and one. The chord from minus E on the right circle to E on the left circle passes through zero in three colored pieces.")
The two disks at the critical radius $`R=\sqrt{3+\varphi}` and the lens they share. The chord from
$`-E` to $`E` is drawn in three pieces, numbered 1, 2 and 3. The circles cross at
$`\pm(\zeta-\zeta^4)`.
:::

A point of the chord is $`tE` for a number $`t` between $`-1` and $`1`. So $`t` is a ruler laid
along the chord.

# Three pieces, three words

%%%
tag := "chord-words"
number := false
%%%

Recall that $`a` turns the left disk clockwise by a fifth of a full turn and $`b` does the same
with the right disk; $`a^{-1}` and $`b^{-1}` turn them back. A _word_ is a list of such turns, read
from left to right.

:::definition "chord_check" (lean := "TDCSG.Five.pointE, TDCSG.Five.word₁, TDCSG.Five.word₂, TDCSG.Five.word₃")
Let $`E=\zeta-\zeta^2`. Cut the parameter range $`[-1,1]` at $`t=1-\varphi\approx-0.618` and
$`t=3-2\varphi\approx-0.236`, that is, cut the chord at the points $`(1-\varphi)E` and
$`(3-2\varphi)E`. Each of the three resulting pieces uses its own finite word in $`a`, $`b` and
their inverses. In order from the left piece to the right piece, the words are
$`a^{-1}a^{-1}b^{-1}a^{-1}b^{-1}`, $`ababb`, and $`abab^{-1}a^{-1}b^{-1}`. Apply their letters from
left to right.
:::

We number the pieces 1, 2, 3 from left to right, and the words with them.

A word can slide a segment. Word 1 is five turns counterclockwise, word 2 is five turns
clockwise, and word 3 is three turns clockwise and three back. The turns add up to a full turn or to
nothing, so after each word the segment points in its old direction again. But they were made about
two different centers, so the segment has been slid. The words are chosen so that each piece slides
along the chord itself and ends inside it.

:::figure TDCSGFigures.wordLoop1 (label := "word-trace") (alt := "A short segment at the left end of the chord turns five times by a fifth and lands on the chord further right.")
Word 1, $`a^{-1}a^{-1}b^{-1}a^{-1}b^{-1}`, carries piece 1 back into the chord, moved by
$`(2\varphi-2)E`. The piece stays on the chord, dashed, while a copy is turned. A small circle marks
the center of the last turn; a dot marks an end that lies on the rim of the disk that turns next.
:::

The slides are easy to check. A disk has no dents: if both ends of a segment lie in it, the whole
segment does, and a turn carries it along as one rigid piece. So it is enough to check, before every
letter, that both ends of the piece lie in that letter's disk. Checks that hold at $`R` hold in
every larger disk.

Each piece slides by $`2\varphi-2` or by $`2\varphi-4`. These differ by $`2`, the length of the ruler.
We call them equal _modulo two_: up to a multiple of $`2`.

:::lemma_ "word_action" (lean := "TDCSG.Five.applyWord_chord, TDCSG.Five.applyWord_word₁, TDCSG.Five.applyWord_word₂, TDCSG.Five.applyWord_word₃") (uses := "disk_rotation, chord_check")
Let $`r\ge R`. The first word sends $`tE` to $`(t+2\varphi-2)E` for $`-1\le t\le1-\varphi`, and the
second does the same for $`1-\varphi\le t\le3-2\varphi`. The third sends $`tE` to
$`(t+2\varphi-4)E` for $`3-2\varphi\le t\le1`. Modulo two the displacement is always
$`2\varphi-2=2/\varphi`.
:::

::::proof "word_action" (lean := "TDCSG.Five.norm_embed_pointE_add_one_sq, TDCSG.applyWord_segment")
Every intermediate image of both ends of each piece is computed exactly. Write $`(x_0,x_1,x_2,x_3)`
for $`x_0+x_1\zeta+x_2\zeta^2+x_3\zeta^3` with integers $`x_i`. Since
$`1+\zeta+\zeta^2+\zeta^3+\zeta^4=0`, multiplication by $`\zeta` sends this vector to
$`(-x_3,x_0-x_3,x_1-x_3,x_2-x_3)`, and multiplication by $`\zeta^{-1}` sends it to
$`(x_1-x_0,x_2-x_0,x_3-x_0,-x_0)`. A letter subtracts its center $`c=\pm1` from $`x_0`, multiplies
by $`\zeta^{-1}` for $`a` and $`b` or by $`\zeta` for an inverse, and adds $`c` again.

Squared lengths are exact as well. From $`\zeta+\zeta^{-1}=\varphi-1` and
$`\zeta^2+\zeta^{-2}=-\varphi` one gets, for $`v=(x_0,x_1,x_2,x_3)`,
$$`|v|^2=(s_0-s_1)+(s_1-s_2)\varphi,`
where $`s_0=x_0^2+x_1^2+x_2^2+x_3^2`, $`s_1=x_0x_1+x_1x_2+x_2x_3` and $`s_2=x_0x_2+x_1x_3+x_0x_3`.
For instance $`E+1=(1,1,-1,0)` has $`s_0=3`, $`s_1=0`, $`s_2=-1`, so $`|E+1|^2=3+\varphi`, and $`E`
lies on the left boundary circle at $`R`.

The ends of the pieces are $`E=(0,1,-1,0)`, $`-E`, and the two cuts. Because
$`\varphi-1=\zeta+\zeta^4`, we have $`(\varphi-1)E=(1,-1,1,-1)`, and
$`(2\varphi-3)E=2(\varphi-1)E-E=(2,-3,3,-2)`; the cuts are the negatives of these two points. The
tables follow both ends. Each row gives the letter to be applied next, the two current ends, and the
squared distance of each from the center of that letter.

*Word 1*, on $`-1\le t\le1-\varphi`:

:::table +header
*
  * next letter
  * left end
  * right end
  * squared distances
*
  * $`a^{-1}`
  * $`(0,-1,1,0)`
  * $`(-1,1,-1,1)`
  * $`5-3\varphi`, $`5-3\varphi`
*
  * $`a^{-1}`
  * $`(-1,1,-1,1)`
  * $`(-2,-1,0,-2)`
  * $`5-3\varphi`, $`5-3\varphi`
*
  * $`b^{-1}`
  * $`(-2,-1,0,-2)`
  * $`(1,1,1,2)`
  * $`11-5\varphi`, $`3+\varphi`
*
  * $`a^{-1}`
  * $`(3,-1,1,2)`
  * $`(-1,-2,-1,-1)`
  * $`25-13\varphi`, $`3+\varphi`
*
  * $`b^{-1}`
  * $`(-3,2,-3,-1)`
  * $`(0,1,-1,0)`
  * $`41-25\varphi`, $`5-3\varphi`
*
  * landed
  * $`(2,-3,3,-2)`
  * $`(1,-1,1,-1)`
  * none
:::

*Word 2*, on $`1-\varphi\le t\le3-2\varphi`:

:::table +header
*
  * next letter
  * left end
  * right end
  * squared distances
*
  * $`a`
  * $`(-1,1,-1,1)`
  * $`(-2,3,-3,2)`
  * $`5-3\varphi`, $`41-25\varphi`
*
  * $`b`
  * $`(0,-1,1,0)`
  * $`(3,-2,3,1)`
  * $`3+\varphi`, $`25-13\varphi`
*
  * $`a`
  * $`(1,2,1,1)`
  * $`(-3,1,-1,-2)`
  * $`3+\varphi`, $`11-5\varphi`
*
  * $`b`
  * $`(-1,-1,-1,-2)`
  * $`(2,1,0,2)`
  * $`5-3\varphi`, $`5-3\varphi`
*
  * $`b`
  * $`(2,1,0,2)`
  * $`(1,-1,1,-1)`
  * $`5-3\varphi`, $`5-3\varphi`
*
  * landed
  * $`(1,-1,1,-1)`
  * $`(0,1,-1,0)`
  * none
:::

*Word 3*, on $`3-2\varphi\le t\le1`:

:::table +header
*
  * next letter
  * left end
  * right end
  * squared distances
*
  * $`a`
  * $`(-2,3,-3,2)`
  * $`(0,1,-1,0)`
  * $`41-25\varphi`, $`3+\varphi`
*
  * $`b`
  * $`(3,-2,3,1)`
  * $`(-1,-2,-1,-1)`
  * $`25-13\varphi`, $`3+\varphi`
*
  * $`a`
  * $`(-3,1,-1,-2)`
  * $`(1,1,1,2)`
  * $`11-5\varphi`, $`5-3\varphi`
*
  * $`b^{-1}`
  * $`(2,1,0,2)`
  * $`(-2,-1,0,-2)`
  * $`5-3\varphi`, $`11-5\varphi`
*
  * $`a^{-1}`
  * $`(-1,-1,-1,-2)`
  * $`(3,-1,1,2)`
  * $`3+\varphi`, $`25-13\varphi`
*
  * $`b^{-1}`
  * $`(1,2,1,1)`
  * $`(-3,2,-3,-1)`
  * $`3+\varphi`, $`41-25\varphi`
*
  * landed
  * $`(0,-1,1,0)`
  * $`(2,-3,3,-2)`
  * none
:::

The squared distances that occur are $`5-3\varphi\approx0.146`, $`41-25\varphi\approx0.549`,
$`11-5\varphi\approx2.910`, $`25-13\varphi\approx3.966` and $`3+\varphi\approx4.618`. None exceeds
$`R^2=3+\varphi`. So before each letter both current ends lie in that letter's closed disk at
radius $`R`, hence at every larger radius. A disk is convex, so the letter acts on the whole
current segment as one rotation. The composite of these rotations sends $`P+s(Q-P)` to
$`P'+s(Q'-P')` for $`0\le s\le1`, where $`P,Q` are the ends of the piece and $`P',Q'` their final
images.

The last rows show that $`P'-P` and $`Q'-Q` are the same multiple of $`E`. Word 1 carries $`t=-1`
to $`2\varphi-3` and $`t=1-\varphi` to $`\varphi-1`; word 2 carries $`t=1-\varphi` to $`\varphi-1`
and $`t=3-2\varphi` to $`1`; both add $`2\varphi-2`. Word 3 carries $`t=3-2\varphi` to $`-1` and
$`t=1` to $`2\varphi-3`, which adds $`2\varphi-4`. So every point of the piece moves by that
multiple of $`E`. Finally $`\varphi^2=\varphi+1` gives $`\varphi-1=1/\varphi`, and $`2\varphi-4`
differs from $`2\varphi-2` by $`2`. In Lean the kernel decides every check.
::::

# One turn of a circle

%%%
tag := "chord-circle"
number := false
-- Film place: steps 5 and 6 of the film "Cut, slide, repeat" (the pieces change places,
-- the chord bends into a circle). The figure "exchanged-intervals" stands here until then.
%%%

Now look only at the ruler. Pieces 1 and 2 both slide to the right by
$`2\varphi-2\approx1.236`. Piece 3 slides to the left by $`4-2\varphi\approx0.764` and fills the gap
they left. Together they cover the chord again, in the order 3, 1, 2.

:::figure TDCSGFigures.exchangedIntervals (label := "exchanged-intervals") (links := TDCSGFigures.exchangedIntervals_spec) (alt := "The pieces read 1, 2, 3 in the top row and 3, 1, 2 in the bottom row, on the same interval.")
The ruler from $`-1` to $`1` before the words are applied (top row) and after (bottom row).
:::

Join the two ends of the ruler, so that it becomes a circle of circumference $`2`. Numbers that
are equal modulo two, written $`\equiv`, now mark the same point. Going left by $`4-2\varphi` and
right by $`2\varphi-2` lead to the same place, because together they are once around. So the
exchange of three pieces is one turn of this circle, by $`2\varphi-2=2/\varphi` out of $`2`: the fraction
$`1/\varphi\approx0.618` of a full turn.

This is where fifths stop being fifths: $`1/\varphi` is not a fraction of whole numbers.

# Never the same place twice

%%%
tag := "chord-returns"
number := false
-- Film place: steps 7 and 8 of the film "Cut, slide, repeat" (the marks on the circle,
-- then back to the chord and the disks). The figure "chord-orbit" stands here until then.
%%%

Follow the point $`0`. It lies in piece 3, so apply word 3; look which piece it is in now, and apply
the word of that piece; and so on. Call each such step a _return_ to the chord, and let $`t_k` be
the place on the ruler after $`k` returns. The first places after $`t_0=0` are about $`-0.764`,
$`0.472`, $`-0.292`, $`0.944` and $`0.180`.

No place comes twice. Suppose the point came back to an earlier place. Between the two visits
the circle was turned $`d` times, and the total would be a whole number $`e` of full turns. Then
$`d/\varphi=e`, and $`1/\varphi=e/d` would be a fraction of whole numbers. It is not, because
$`\sqrt5` is not. So all the places $`t_0,t_1,t_2,\ldots` are different. A group with
finitely many elements can carry a point to finitely many places only, and every return is made of
turns of the two disks, so the group is infinite.

On the circle, $`k` returns are $`k` equal turns by $`2\varphi-2`; in symbols,
$`t_k\equiv k(2\varphi-2)\pmod{2}`.

:::theorem "threshold_infinite" (lean := "TDCSG.Five.exists_mem_orbit, TDCSG.Five.infinite_orbit_zero, TDCSG.Five.infinite_GG") (uses := "word_action, infinite_of_orbit, generated_by_two")
Let $`r\ge R`. For each natural number $`k` the orbit of zero contains a point $`t_kE` with
$`-1\le t_k<1` and $`t_k\equiv k(2\varphi-2)\pmod{2}`. The orbit of zero is infinite, and so is
$`GG_5(r)`.
:::

:::proof "threshold_infinite"
Every letter of a word is a generator or the inverse of one, hence an element of $`GG_5(r)`, so
each word maps the orbit of zero into itself. Start from $`t_0=0`. Given $`t_k` in $`[-1,1)`, use
{bpref "word_action"}[the action of the words] and apply the first word if $`t_k\le1-\varphi`, the
second if $`1-\varphi<t_k<3-2\varphi`, and the third if $`t_k\ge3-2\varphi`. The new parameter lies
in $`[2\varphi-3,\varphi-1]`, in $`(\varphi-1,1)` or in $`[-1,2\varphi-3)` respectively. So it
stays in $`[-1,1)`, and it differs from $`t_k` by $`2\varphi-2` modulo two. By induction
$`t_k\equiv k(2\varphi-2)\pmod2`.

If $`t_k=t_l`, then $`(k-l)(2\varphi-2)` is an even integer $`2m`. If $`k\ne l`, this gives
$`\varphi=1+m/(k-l)`, a rational number, which is false because $`\varphi=(1+\sqrt5)/2` is
irrational. So $`k=l`. The points $`t_kE` are therefore distinct, since $`E\ne0`, and the orbit of
zero is infinite. {bpref "infinite_of_orbit"}[An infinite orbit] forces an infinite group.
:::

:::figure TDCSGFigures.chordOrbit (label := "chord-orbit") (links := TDCSGFigures.chordOrbit_spec) (alt := "A point hops down 25 rows, each hop moving it along the ruler from minus one to one.")
The places $`t_0,t_1,\ldots,t_{24}` of the point $`0` on the ruler, one row per return $`k` from the
top. The bands mark the three pieces. Each point has the color of its band, whose word is applied
next. The end $`t=-1` (filled) belongs to the range and the end $`t=1` (open ring) does not.
:::

This is the infinite half of the main theorem. It holds at $`R` itself, so finiteness is possible
only strictly below $`R`.

# Why this radius

%%%
tag := "chord-radius"
number := false
-- Film place: film "Why it needs this radius" (the chord with r slightly below R).
-- Data for it: the first failing letters stated in the side remark "Which letters fail", read off
-- the tables in the proof of "word_action". No existing figure shows this.
%%%

What goes wrong if the disks are a little smaller? For $`r<R` the ends of the chord stick out,
$`E` of the left disk and $`-E` of the right one. The two cuts fail too, although they lie well
inside both disks: at the radius $`R`, a word carries each of them exactly to the rim of the disk
that turns next. In slightly smaller disks that turn misses the cut and the points of the piece
close to it. _(Proved on paper; see the side remarks.)_

Under repeated turns by an irrational fraction of a full turn, the places of a point come
arbitrarily close to every point of the circle.
_(Known: Kronecker.)_ The failing points fill whole intervals, so sooner or later the returns of
$`0` meet one of them, and the next word no longer does its work. _(Proved on paper. Known as a
heuristic: Brandon Enright, on the Twisty Puzzles forum; see the side remarks.)_

None of this shows that $`GG_5(r)` is finite for $`r<R`: there might be another way to infinity.
The next chapters prove that there is none, the harder half of the theorem.

# Side remarks

%%%
tag := "chord-remarks"
number := false
%%%

*What was known.* The group was known to be infinite at $`R`. On the Twisty Puzzles forum, in
[Are the Gizmo Gears jumbling?](http://web.archive.org/web/20230429102335/https://twistypuzzles.com/forum/viewtopic.php?t=25752),
R. A. Hearn derived the value geometrically, and Brandon Enright argued, by an irrational shift along
line segments, that the group is infinite there. Enright also observed that in a smaller disk the point
misses a move, a heuristic reason, not a proof, for finiteness below that radius. D. Engel's
[Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf)
excerpts these (Hearn on page 98, Enright on pages 141 to 144) and has Hearn's argument that an
infinite orbit stays infinite at larger radii (page 106). Theorem 2 of
[Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950), by Hearn, Kretschmer,
Rokicki, Streeter and Vergo, is a proof with the three words of this chapter. Google DeepMind's
[Lean formalization](https://github.com/google-deepmind/formal-papers-2023) of that 2023 paper contains
the infinite orbit of $`0` at this radius. J. Wu's
[thesis](https://resolver.tudelft.nl/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948) has a proof as well.
The Lean proof linked here treats all radii $`r\ge R` at once.

*The other two words*, played like word 1 in {figref "word-trace"}[].

:::figure TDCSGFigures.wordLoop2 (label := "word-trace-2") (alt := "A segment in the middle of the chord turns five times by a fifth and lands on the chord beside the landing of the first word.")
Word 2, $`ababb`, moves piece 2 by $`(2\varphi-2)E`.
:::

:::figure TDCSGFigures.wordLoop3 (label := "word-trace-3") (alt := "The longest segment, at the right end of the chord, turns six times by a fifth and lands at the left end.")
Word 3, $`abab^{-1}a^{-1}b^{-1}`, moves piece 3 by $`(2\varphi-4)E`, to the left end of the chord.
:::

:::figure TDCSGFigures.chordPieces (label := "chord-pieces") (inline := true) (links := TDCSGFigures.chordPieces_spec) (alt := "The chord in the lens of the two disks, cut into three numbered pieces; the three words are written below.")
All three pieces, with the word that moves each, at the radius $`R`.
:::

*Which letters fail.* At $`R`, the first letter of word 2 carries the cut $`(1-\varphi)E` to $`-E`,
on the rim of the right disk, and the next letter is $`b`. The first two letters of word 1 carry it
to $`1+\zeta+\zeta^2+2\zeta^3`, on the same rim, and the next letter is $`b^{-1}`. So for
$`1\le r<R` both words fail at this cut and close to it: word 1 just to its left, word 2 just to its
right. Word 3 fails near $`E` at its first letter, $`a`. Its first four letters carry the cut
$`(3-2\varphi)E` to $`-1-\zeta-\zeta^2-2\zeta^3`, on the rim of the left disk, and the next letter
is $`a^{-1}`; so in slightly smaller disks it also fails just to the right of this cut. _(Proved on
paper, from the tables above.)_ At $`r=2.13`, words 1 and 2 each fail on about ten percent
of their piece, and word 3 on about six percent. _(Numerical.)_

*The corners of the lens.* The circles cross at $`\pm i\sqrt{r^2-1}`. At $`r=R` this is
$`\pm(\zeta-\zeta^4)`, since $`|\zeta-\zeta^4|^2=4\sin^2(72^\circ)=2+\varphi=R^2-1`.

*What is exact in the pictures.* Every step is exact; the motion between steps is an illustration.
The steps of {figref "exchanged-intervals"}[] and {figref "chord-orbit"}[] are stated in
`TDCSGFigures.exchangedIntervals_keys` and `TDCSGFigures.chordOrbit_keys`.
