# A finite choice of words along an irrational chord

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[Hearn and coauthors](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=4)
use translations on parts of a segment at order five and ask about
[algebraicity of critical radii](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8).
Here is a sufficient test that permits unequal rotation orders and
a change of word at every visit. One successful orbit record suffices.
No choice rule for the words is assumed.

## The record

Let $m,n\ge3$ with least common multiple outside $\{1,2,3,4,6\}$.
Use common radius $r$ and centers $-1,1$. Fix an irrational
$0<a<1$, a nonzero complex vector $h$, a base $c$ and a phase $x$.
Write
$$
 z_i=c+\{x+ia\}h,\qquad i=0,1,\ldots
$$
where braces denote fractional part. Each word in a finite set $W$
is a list of signed powers of the two rotations. Evaluate the list
from right to left. Every block must be active in its own closed disk
at the moment it acts, even a power representing the identity.
[`point` and `Active`](../../TDCSG/Walls/MixedSpellingWord.lean)

Say the record is realized if for each $i$ some word of $W$ is active
at $z_i$ and takes it to $z_{i+1}$. The orbit segment between these
visits can leave the chord. A first return is not required.

**Theorem.** If a record is realized at the first infinite-orbit radius
$F(m,n)$, then $F(m,n)$ is algebraic. A uniform bound on the number
of signed blocks per step suffices, even if the integer exponents are
unbounded. For any feasible fixed $W,a,h$ the minimum radius over
bases and phases is attained and algebraic. One minimizing base works
for every phase.

[`Record.isAlgebraic_firstRadius` and `exists_record_of_length_bound`](../../TDCSG/CriticalRadius/MixedChord.lean) ·
[`Record.minimum`](../../TDCSG/CriticalRadius/MixedChordMinimum.lean)

## From one record to two closed covers

In the coordinate $z=c+th$, the desired displacements on the two
open intervals are $ah$ for $0<t<1-a$ and $(a-1)h$ for $1-a<t<1$.
For a given displacement a word with the wrong global action can
agree at at most one point. Indeed, an orientation-preserving affine
isometry agreeing with a translation at two points is that translation.
The irrational orbit has distinct points, so discard a finite prefix
containing every such coincidence on the two branches.

Each remaining translation is active on a closed set of parameters.
Their finite union covers a dense tail in the relevant interval.
It therefore covers the closed interval. Both displacements are
available at $1-a$. Their difference is $h\ne0$, so they require
distinct words. Conversely the
closed covers work at every phase using the original menu.
[`Record.covers`, `Covers.record` and `translates_of_two_points`](../../TDCSG/CriticalRadius/MixedChordBasic.lean)

## Lowering a transcendental radius

Expand each mixed word into turns at the common order
$\operatorname{lcm}(m,n)$, retaining its action and every activity
constraint. Restrict attention to that finite image of $W$.
Both displacements are algebraic because they are global translations
of rotation words. The two branches are segments with algebraic
vectors $(1-a)h$ and $ah$.

Suppose $r$ is transcendental. The
[derivation theorem](../../TDCSG/Family/RealDerivation.lean) supplies
a $\mathbb Q$-linear derivation $D$ of the reals with $D(r)=1$.
Write $D_{\mathbb C}$ for its action on both coordinates. The
[finite face argument](../../TDCSG/Family/FaceDescent.lean) applied
with second side zero moves each segment base $p$ to
$p-tD_{\mathbb C}p$ and decreases the radius to $r-t/2$ for all
sufficiently small positive $t$. It permits a change of covering word
near a contact. The two bases differ by the algebraic vector $(1-a)h$,
whose derivative is zero, so the segments move together. The expansion
equivalence returns every chosen word to its actual mixed spelling.
[`Covers.eventually_descent`](../../TDCSG/CriticalRadius/MixedChord.lean)

The new record has infinitely many different points in one physical
orbit. This contradicts minimality at $F$. For a fixed feasible menu
restrict attention to radii at most one feasible value $r_0$.
The base lies within distance $r_0+1$ of zero by an active nonidentity
step at parameter zero. The closed-cover condition is closed jointly
in radius and base. Compactness gives a minimum, and the same decrease
excludes a transcendental minimum.

## What remains at seven

Reduce exponents modulo the common order, retaining the disk test on
every block. Bounded list length now gives a finite menu. Consequently
if $F(7,7)$ were transcendental, every proposed irrational chord and
every block budget would have some visit without a valid realization
within that budget. The visit might have no legal realization at all.
The same conditional obstruction holds at every admissible pair.

The [examples](../../scripts/critical-radius/MixedChord.lean) include a genuine
$(3,5)$ record starting at the seam, a single rim hit where a rotation
imitates a translation at just one point, and conditional tests at seven
and $(7,14)$. They leave existence of the required record at either
of those first radii open. An algebraic minimum for a particular menu
can exceed the first radius. A useful exclusion test is to prove a menu
minimum exceeds a certified upper bound for the first radius.

The [independent controls](referee-report-cost-chord.md) include a
rational two-cycle where the inference to closed covers fails. They
also show that if the first radius were transcendental, every feasible
fixed menu, slope and vector would have a positive gap above it.

## Reproduction

```sh
lake build TDCSG
lake env lean scripts/critical-radius/MixedChord.lean
```
