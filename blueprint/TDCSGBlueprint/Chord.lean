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
-- Film "Cut, slide, repeat" (notes/storyboards.md, Chapter 2): `cut-slide-repeat`. The figure
-- "critical-chord" below it is the map of the chapter.
%%%

_Turn a disk by a fifth, five times, and everything is back where it began. How can turning by
fifths never come back?_

With one disk it always does. With two overlapping disks it need not, and we show this for one point:
$`0`, halfway between the two centers. We take the radius $`R=\sqrt{3+\varphi}\approx2.149`, where
$`\varphi=(1+\sqrt5)/2\approx1.618` is the golden ratio, and one straight segment through $`0`.
Three lists of turns cut this segment into pieces and put the pieces back in another order.
Repeating this carries $`0` to a new place every time. So at $`R` and every larger radius the group
$`GG_5(r)` is infinite.

:::figure TDCSGFigures.FilmFigures.cutSlideRepeat (label := "cut-slide-repeat") (alt := "Two overlapping disks with a slanted chord in the lens, cut into three pieces. Turns of the disks carry each piece back onto the chord, in the new order 3, 1, 2. The old and the new order close to two circles, and one turn of the inner circle makes them agree. A point makes this turn again and again and leaves a new mark each time.")
_Cut, slide, repeat._ The two disks at the critical radius $`R=\sqrt{3+\varphi}` and the chord with its three
pieces: thin where they start, thick where the turns carry them. The disk that turns is tinted and shows
five spokes. In the rows and circles, a piece keeps its color and its number; the short line marks where the
ends of the chord are joined. The turns, the exchange and the marks are exact. The bending of the chord is
an illustration, and the circles are not to the scale of the chord.
:::

The sections below go through the film: the chord, its pieces and their words, the turn of the circle, and
the marks.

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

:::figure TDCSGFigures.criticalChord (label := "critical-chord") (inline := true) (links := TDCSGFigures.criticalChord_full) (alt := "Two overlapping disks about minus one and one. The chord from minus E on the right circle to E on the left circle passes through zero in three colored pieces.")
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

:::figure TDCSGFigures.FilmFigures.word1 (label := "word-1") (alt := "Piece 1 of the chord is carried by five turns of the two disks and lands on the chord again. The letters of the word stand below, and a bar marks the one that is played.")
_Word 1, letter by letter._ The word $`a^{-1}a^{-1}b^{-1}a^{-1}b^{-1}` carries piece 1 back into the chord,
moved by $`(2\varphi-2)E`, at the radius $`R`. The disk that turns is tinted and shows five spokes. The thin
line is the chord with its three pieces, the thick one the copy that is carried. A point marks an end that
lies exactly on the rim of the disk that turns next. All turns are exact. The {ref "chord-remarks"}[side remarks] have
the films of the two other words.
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
-- Steps 6 to 9 of the film `cut-slide-repeat` show this section.
%%%

Now look only at the ruler. Pieces 1 and 2 both slide to the right by
$`2\varphi-2\approx1.236`. Piece 3 slides to the left by $`4-2\varphi\approx0.764` and fills the gap
they left. Together they cover the chord again, in the order 3, 1, 2, as the rows “before” and “after” of
{figref "cut-slide-repeat"}[] show.

Join the two ends of the ruler, so that it becomes a circle of circumference $`2`. Numbers that
are equal modulo two, written $`\equiv`, now mark the same point. Going left by $`4-2\varphi` and
right by $`2\varphi-2` lead to the same place, because together they are once around. So the
exchange of three pieces is one turn of this circle, by $`2\varphi-2=2/\varphi` out of $`2`: the fraction
$`1/\varphi\approx0.618` of a full turn. In the film the inner circle makes this turn, and its pieces stop beside
those of the outer one.

This is where fifths stop being fifths: $`1/\varphi` is not a fraction of whole numbers.

# Never the same place twice

%%%
tag := "chord-returns"
number := false
-- Steps 10 to 13 of the film `cut-slide-repeat` show this section.
%%%

Follow the point $`0`. It lies in piece 3, so apply word 3; look which piece it is in now, and apply
the word of that piece; and so on. Call each such step a _return_ to the chord, and let $`t_k` be
the place on the ruler after $`k` returns. The first places after $`t_0=0` are about $`-0.764`,
$`0.472`, $`-0.292`, $`0.944` and $`0.180`. The film marks the first 34 places.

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

This is the infinite half of the main theorem. It holds at $`R` itself, so finiteness is possible
only strictly below $`R`.

# Why this radius

%%%
tag := "chord-radius"
number := false
-- Film "Why it needs this radius" (notes/storyboards.md, Chapter 2): `smaller-disks`. The first failing
-- letters stated in the side remark "Which letters fail" are read off the tables in the proof of
-- "word_action".
%%%

What goes wrong if the disks are a little smaller? For $`r<R` the ends of the chord stick out,
$`E` of the left disk and $`-E` of the right one. The two cuts fail too, although they lie well
inside both disks: at the radius $`R`, a word carries each of them exactly to the rim of the disk
that turns next. In slightly smaller disks that turn misses the cut and the points of the piece
close to it. _(Proved on paper; see the side remarks.)_

:::figure TDCSGFigures.FilmFigures.smallerDisks (label := "smaller-disks") (alt := "The two disks shrink a little, and the ends of the chord stick out. Each of the three words now has a turn that misses a small part of its piece, and that part stays behind. At the radius 2.13 the missed parts are shaded on the chord, and the point 0 lands in one of them after six returns.")
_Why it needs this radius._ The pieces are torn at $`r=2.05`, where the lost parts are easy to see. The same
turns miss a part of their piece at every radius from $`1.992` up to the critical one, but not at that one.
The last steps show the chord alone at $`r=2.13`, turned level and enlarged; the shaded parts are missed by a
turn of their word. The point is drawn on half circles from place to place, which is a choice of the
drawing. This shows that these three words fail, not that the group is finite: the next chapters prove that.
:::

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

*The other two words*, played like word 1 in {figref "word-1"}[].

:::figure TDCSGFigures.FilmFigures.word2 (label := "word-2") (alt := "Piece 2 of the chord is carried by five turns of the two disks and lands on the chord beside the landing of piece 1. The letters of the word stand below, and a bar marks the one that is played.")
_Word 2, letter by letter._ The word $`ababb` moves piece 2 by $`(2\varphi-2)E`. The marks mean the same as in
the film of word 1.
:::

:::figure TDCSGFigures.FilmFigures.word3 (label := "word-3") (alt := "Piece 3 of the chord is carried by six turns of the two disks and lands at the left end of the chord. The letters of the word stand below, and a bar marks the one that is played.")
_Word 3, letter by letter._ The word $`abab^{-1}a^{-1}b^{-1}` moves piece 3 by $`(2\varphi-4)E`, to the left end
of the chord.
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

*What is exact in the pictures.* The films draw the turns of the three words, the exchange of the pieces and
the marks from exact numbers. The radius $`R` is replaced by a rational number less than a millionth below it, and places on the circles
are rounded by less than that.
