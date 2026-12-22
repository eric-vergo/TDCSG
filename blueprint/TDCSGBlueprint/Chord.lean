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

With one disk it always does. With two overlapping disks something new can happen, and this chapter
shows it for one point, the point $`0` halfway between the two centers. We take the disks at the
radius $`R=\sqrt{3+\varphi}\approx2.149`, where $`\varphi=(1+\sqrt5)/2\approx1.618` is the golden
ratio, and look at one straight segment through $`0`. Three words, that is, three lists of turns
read from left to right, cut this segment into pieces and put the pieces back in another order.
Repeating this carries $`0` to a new place of the segment every time.

So at the radius $`R`, and at every larger radius, the point $`0` has infinitely many places, and
the group $`GG_5(r)` is infinite.

# A chord that just fits

%%%
tag := "chord-fits"
number := false
%%%

Put the disk centers at $`-1` and $`1`. Write $`\zeta` for the arrow of length one that points
$`72^\circ`, a fifth of a full turn, above the horizontal, and $`\zeta^2` for the arrow that points
$`144^\circ` above it; as a number, $`\zeta=\exp(2\pi i/5)`. The segment runs from $`-E` to
$`E`, where
$$`E=\zeta-\zeta^2\approx1.118+0.363\,i.`

The arrow $`E` leads from $`\zeta^2` to $`\zeta`: it is one side of the regular pentagon with
corners $`1,\zeta,\zeta^2,\zeta^3,\zeta^4`, moved so that it starts at $`0`. The segment from $`-E`
to $`E` is twice as long as that side. We call it the _chord_. At the radius $`R` it just fits
inside both disks: $`E` lies on the rim of the left disk and inside the right one, $`-E` lies on the
rim of the right disk and inside the left one, and everything between them lies in both.

:::figure TDCSGFigures.criticalChord (label := "critical-chord") (inline := true) (links := TDCSGFigures.criticalChord_spec) (alt := "Two closed disks of radius the square root of three plus phi, centered at minus one and one, drawn as circles, with their overlap shaded. The chord from minus E on the right circle to E on the left circle passes through zero in three colored pieces numbered 1, 2 and 3. The circles cross at zeta minus zeta to the fourth and its negative.")
The two closed disks at the critical radius $`R=\sqrt{3+\varphi}\approx2.149`, centered at $`-1`
(left disk) and $`1` (right disk), and the lens they share. The chord from $`-E` to $`E`, where
$`E=\zeta-\zeta^2`, passes through $`0` in three pieces, numbered 1, 2 and 3. The point $`E` lies
on the left circle, since $`|E+1|^2=3+\varphi`, and $`-E` on the right circle. The circles cross at
$`\pm(\zeta-\zeta^4)`.
:::

A point of the chord is $`tE` for a number $`t` between $`-1` and $`1`. So $`t` is a ruler laid
along the chord: $`t=-1` is the end $`-E`, $`t=0` is the middle, and $`t=1` is the end $`E`. The
numbers 1, 2 and 3 in the figure name three pieces of the chord. The next section says where the
cuts between them are, and what is done with each piece.

# Three pieces, three words

%%%
tag := "chord-words"
number := false
%%%

Recall that $`a` turns the left disk clockwise by a fifth of a full turn and $`b` does the same
with the right disk. Their inverses $`a^{-1}` and $`b^{-1}` turn the same disks back,
counterclockwise.

:::definition "chord_check" (lean := "TDCSG.Five.pointE, TDCSG.Five.word₁, TDCSG.Five.word₂, TDCSG.Five.word₃")
Let $`E=\zeta-\zeta^2`. Cut the parameter range $`[-1,1]` at $`t=1-\varphi\approx-0.618` and
$`t=3-2\varphi\approx-0.236`, that is, cut the chord at the points $`(1-\varphi)E` and
$`(3-2\varphi)E`. Each of the three resulting pieces uses its own finite word in $`a`, $`b` and
their inverses. In order from the left piece to the right piece, the words are
$`a^{-1}a^{-1}b^{-1}a^{-1}b^{-1}`, $`ababb`, and $`abab^{-1}a^{-1}b^{-1}`. Apply their letters from
left to right.
:::

:::figure TDCSGFigures.chordPieces (label := "chord-pieces") (inline := true) (links := TDCSGFigures.chordPieces_spec) (alt := "Two closed disks of the critical radius about minus one and one, their lens, and the chord from minus E to E through the lens, cut into three pieces numbered 1, 2, 3; the three words are written below.")
The cuts $`(1-\varphi)E` and $`(3-2\varphi)E` divide the chord from $`-E` to $`E` into the pieces
numbered 1, 2 and 3. Piece $`i` is moved by word $`i`, written out below the disks with its letters
applied from left to right. The disks are the closed disks of radius $`R=\sqrt{3+\varphi}` about
$`-1` and $`1`.
:::

*Why a word can slide a segment.* A turn tilts the segment by a fifth of a full turn. The five
letters of word 1 all turn counterclockwise and those of word 2 all turn clockwise, so in each case
the tilts add up to one full turn. Word 3 turns three times clockwise and three times back. After
each word the segment therefore points in its old direction again. But the turns were made about
two different centers, so it need not be in its old place: it has been slid. The three words are
chosen so that each piece slides along the chord itself and ends inside it.

*Why the slides can be checked.* A disk has no dents: if both ends of a segment lie in a disk, the
whole segment does, and the next turn carries it along as one rigid piece. So it is enough to follow
the two ends of each piece and to check, before every letter, that both lie in that letter's disk.
That is a finite list of checks. During a word the segment may leave the chord; it returns at the
last letter. Larger disks contain the smaller ones, so checks that hold at $`R` hold at every larger
radius.

The next statement compares slides _modulo two_, which means: up to adding or subtracting $`2` some
number of times. The slides $`2\varphi-2` and $`2\varphi-4` differ by exactly $`2`, so modulo two
they are the same. The number $`2` is the length of the ruler, from $`-1` to $`1`.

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

The next three figures follow the words letter by letter. The piece stays on the chord, dashed,
while a copy of it is turned. A small circle marks the center of the last turn. A dot marks an end
that lies on the rim of the disk that turns next: that disk only just holds it.

:::figure TDCSGFigures.wordLoop1 (label := "word-trace") (alt := "Two crossing circles about minus one and one, their lens and the chord. A short segment at the left end of the chord turns five times by a fifth of a turn, about minus one or one, and lands on the chord further right.")
Word 1, $`a^{-1}a^{-1}b^{-1}a^{-1}b^{-1}`, carries the piece $`[-E,(1-\varphi)E]` back into the
chord, moved by $`(2\varphi-2)E`. Every letter turns counterclockwise. Before the third and
before the fourth letter, the end that started at $`(1-\varphi)E` lies on the rim of the disk about
to turn.
:::

:::figure TDCSGFigures.wordLoop2 (label := "word-trace-2") (alt := "Two crossing circles about minus one and one, their lens and the chord. A segment in the middle of the chord turns five times by a fifth of a turn, about minus one or one, and lands on the chord beside the landing of the first word.")
Word 2, $`ababb`, carries the piece $`[(1-\varphi)E,(3-2\varphi)E]` back into the chord, moved
by $`(2\varphi-2)E`, and lands beside the image of the first piece. Every letter turns clockwise.
:::

:::figure TDCSGFigures.wordLoop3 (label := "word-trace-3") (alt := "Two crossing circles about minus one and one, their lens and the chord. The longest segment, at the right end of the chord, turns six times by a fifth of a turn, three times clockwise and then three times counterclockwise, and lands on the chord at its left end.")
Word 3, $`abab^{-1}a^{-1}b^{-1}`, carries the piece $`[(3-2\varphi)E,E]` back into the chord, moved
by $`(2\varphi-4)E`: it changes direction after the third letter, and it lands at the left end of
the chord.
:::

# One turn of a circle

%%%
tag := "chord-circle"
number := false
-- Film place: steps 5 and 6 of the film "Cut, slide, repeat" (the pieces change places,
-- the chord bends into a circle). The figure "exchanged-intervals" stands here until then.
%%%

Now forget the disks and look only at the ruler. Pieces 1 and 2 both slide to the right by
$`2\varphi-2\approx1.236` and end at the right end of the chord, side by side. Piece 3 slides to
the left by $`4-2\varphi\approx0.764` and fills the gap they left. Together the three pieces cover
the chord again, with no gap and no overlap except at the cuts, in the order 3, 1, 2.

:::figure TDCSGFigures.exchangedIntervals (label := "exchanged-intervals") (links := TDCSGFigures.exchangedIntervals_spec) (alt := "Before the return the pieces read 1, 2, 3. A copy of each piece slides down to the row after the return, pieces 1 and 2 to the right and piece 3 to the left end; after the return they read 3, 1, 2 on the same interval.")
The interval from $`-1` to $`1` before one return (top row) and after it (bottom row). Pieces 1 and
2 travel along different routes through the disks but land side by side, with the same displacement
$`2\varphi-2`. Piece 3 moves by $`2\varphi-4` and reappears at the left. If the two ends of the
interval are joined to make a circle of circumference two, all three moves are the same rotation,
by $`2/\varphi`.
:::

Join the two ends of the ruler, so that it becomes a circle of circumference $`2`. Two numbers that
differ by a multiple of $`2` mark the same point of this circle, so “modulo two” now means “as
points of the circle”. Going left by $`4-2\varphi` and going right by $`2\varphi-2` lead to the same
place, because together they are once around. So the exchange of three pieces is one turn of this
circle. Since $`\varphi-1=1/\varphi`, the turn is by $`2\varphi-2=2/\varphi` out of $`2`: the
fraction $`1/\varphi\approx0.618` of a full turn.

This is where fifths stop being fifths. Each single letter turns a disk by a fifth, and five of
those come back. But a whole word turns the circle by $`1/\varphi` of a full turn, and $`1/\varphi`
is not a fraction of whole numbers.

# Never the same place twice

%%%
tag := "chord-returns"
number := false
-- Film place: steps 7 and 8 of the film "Cut, slide, repeat" (the marks on the circle,
-- then back to the chord and the disks). The figure "chord-orbit" stands here until then.
%%%

Follow the point $`0`. It lies in piece 3, so apply word 3; look which piece it is in now, and apply
the word of that piece; and so on. Call each such step a _return_, since the point comes back to the
chord, and let $`t_k` be its place on the ruler after $`k` returns. The first few are:

:::table +header
*
  * return $`k`
  * place $`t_k`
  * about
  * next word
*
  * $`0`
  * $`0`
  * $`0`
  * 3
*
  * $`1`
  * $`2\varphi-4`
  * $`-0.764`
  * 1
*
  * $`2`
  * $`4\varphi-6`
  * $`0.472`
  * 3
*
  * $`3`
  * $`6\varphi-10`
  * $`-0.292`
  * 2
*
  * $`4`
  * $`8\varphi-12`
  * $`0.944`
  * 3
*
  * $`5`
  * $`10\varphi-16`
  * $`0.180`
  * 3
:::

*Why no place comes twice.* Suppose the point came back to a place where it had been before. Between
the two visits the circle was turned some number of times, say $`d` times, and the total would be a
whole number of full turns, say $`e` of them. Then $`d/\varphi=e`, and $`1/\varphi=e/d` would be a
fraction of whole numbers. It is not, because $`\sqrt5` is not. So all the places
$`t_0,t_1,t_2,\ldots` are different. Every return is made of turns of the two disks, so all of them
are places of the point $`0`. And a group with finitely many elements can carry a point to finitely
many places only.

On the circle, $`k` returns are $`k` equal turns by $`2\varphi-2`. The theorem writes this as
$`t_k\equiv k(2\varphi-2)\pmod2`: the two sides differ by a multiple of $`2`, so they mark the same
point of the circle.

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

:::figure TDCSGFigures.chordOrbit (label := "chord-orbit") (links := TDCSGFigures.chordOrbit_spec) (alt := "The orbit of zero along the chord: a point hops down 25 rows, one per return k from 0 to 24, each hop moving it along the parameter line from minus one to one and leaving a point in the row it leaves; three vertical bands mark the pieces of the three words.")
The returns $`t_0E,t_1E,\ldots,t_{24}E` of the orbit of zero to the chord, one row per return $`k`
from the top (the axis on the left), on the parameter line $`t\mapsto tE`, $`-1\le t<1`. The bands
mark the pieces of the three words, cut at $`t=1-\varphi` and $`t=3-2\varphi`. Each point lies in
the band of the word applied next and has its color; that word adds $`2\varphi-2` modulo $`2`. The
end $`t=-1` (filled) belongs to the range and the end $`t=1` (open ring) does not. The rotation is
irrational, so the points never repeat.
:::

This is the infinite half of the main theorem. It holds at $`R` itself, so no argument can prove
finiteness up to and including $`R`: the other half must stop strictly below it.

# Why this radius

%%%
tag := "chord-radius"
number := false
-- Film place: film "Why it needs this radius" (the chord with r slightly below R).
-- Data for it: the first failing letters stated in this section, read off the tables in the proof
-- of "word_action". No existing figure shows this.
%%%

What goes wrong if the disks are a little smaller? The ends of the chord stick out: for $`r<R` the
point $`E` is outside the left disk and $`-E` is outside the right one. The first letter of word 3
is $`a`, and it no longer moves the points near $`E`.

The cut between pieces 1 and 2 fails too, although it lies well inside both disks. The tables in
the proof above show where. In word 2, the first letter carries the cut $`(1-\varphi)E` exactly to
$`-E`, on the rim of the right disk at the radius $`R`, and the next letter is $`b`. In word 1, the
first two letters carry the same cut to $`1+\zeta+\zeta^2+2\zeta^3`, again on the rim of the right
disk, and the next letter is $`b^{-1}`. So for every radius $`r` with $`1\le r<R` the cut falls out
of the right disk in both words, and so do the points close to it: those just to its left in word
1, and those just to its right in word 2.

The other cut, $`(3-2\varphi)E`, fails in word 3. At the radius $`R` the first four letters of that
word carry it to $`-1-\zeta-\zeta^2-2\zeta^3`, on the rim of the left disk, and the next letter is
$`a^{-1}`. So in slightly smaller disks word 3 fails near both ends of its piece: near $`E`, and
just to the right of this cut.

The turning circle cannot avoid the failing points. When a circle is turned again and again by an
irrational fraction of a full turn, the places of a point come arbitrarily close to every point of
the circle. For there are infinitely many places, so two of them are as close together as we like;
the turns that lead from one to the other make a tiny step, and that step, repeated, goes all the
way around. The failing points fill whole intervals, so sooner or later the returns of $`0` meet one
of them, and the next word no longer does its work. _(Proved on paper.)_ At $`r=2.13`, words 1 and 2
each fail on about ten percent of their piece, next to the common cut, and word 3 on about six
percent of its piece, near its two ends. _(Numerical.)_

*Status.* The statements about the chord's ends and the two cuts follow from the exact tables; they
are proved on paper, not by a separate Lean theorem. That the places of an irrational turn come
close to every point is a classical fact. _(Known: Kronecker.)_ That in smaller disks the point
misses a move was observed before, as a heuristic. _(Known: Enright, on the Twisty Puzzles forum;
see the side remarks.)_ The places where each word fails are computed here.

None of this shows that $`GG_5(r)` is finite for $`r<R`: one way to infinity is closed, but there
might be another. That there is none is the harder half of the theorem, and the next chapters prove
it.

# Side remarks

%%%
tag := "chord-remarks"
number := false
%%%

*What was known.* That the group is infinite at $`\sqrt{3+\varphi}` was known before this work. The
thread
[Are the Gizmo Gears jumbling?](http://web.archive.org/web/20230429102335/https://twistypuzzles.com/forum/viewtopic.php?t=25752)
of the Twisty Puzzles forum has a geometric derivation of the value by R. A. Hearn, and an argument
by Enright, by an irrational shift along line segments, that the group is infinite there. Enright
also observed that in a smaller disk the point misses a move, as a heuristic reason, not a proof,
why the group should be finite below that radius. These are excerpted in D. Engel's
[Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf): Hearn's
derivation on page 98, Enright's argument on pages 141 to 144, and his heuristic on pages 143
to 144. The manual also has Hearn's argument that an infinite orbit stays infinite at larger radii
(page 106). Theorem 2 of [Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950), by
Hearn, Kretschmer, Rokicki, Streeter and Vergo, proves that the group is infinite at
$`\sqrt{3+\varphi}` with the three words of this chapter. J. Wu's
[thesis](https://resolver.tudelft.nl/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948) gives a proof as
well, and a [Lean formalization](https://github.com/google-deepmind/formal-papers-2023) of that
paper by Google DeepMind contains the infinite orbit of $`0` at this radius. The Lean proof linked
here treats all radii $`r\ge R` at once. That $`R` is the exact threshold needs the finite half as
well.

*Tight on every word.* Each of the three words has moments at which an end of its segment lies on
the rim of the disk about to turn: before letters 3 and 4 of word 1, before letters 2 and 3 of word
2, and before letters 1, 2, 5 and 6 of word 3. These are the entries $`3+\varphi` in the tables. No
other test is tight.

*The corners of the lens.* The two circles cross at $`\pm i\sqrt{r^2-1}`. At $`r=R` these corners
are $`\pm(\zeta-\zeta^4)`, whole-number combinations of the arrows, because
$`|\zeta-\zeta^4|^2=4\sin^2(72^\circ)=2+\varphi=R^2-1`. In each of the three words an end of the
moving segment comes to one of these corners.

*What is exact in the pictures.* All points of the figures in this chapter are exact combinations
of powers of $`\zeta`, or exact numbers of the form $`p+q\varphi`. In the moving figures the still
at each step is exact, the images after each letter or each return, and the motion between two
steps is drawn by the browser as the turn or the slide in question. The last still of
{figref "exchanged-intervals"}[] and of {figref "chord-orbit"}[] is the figure its theorem states
(`TDCSGFigures.exchangedIntervals_spec`, `TDCSGFigures.chordOrbit_spec`); their single steps are
stated in `TDCSGFigures.exchangedIntervals_keys` and `TDCSGFigures.chordOrbit_keys`. In
{figref "chord-orbit"}[] twelve returns are played one by one, and then the remaining rows appear at once.
