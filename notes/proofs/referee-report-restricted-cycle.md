# Independent review of the sevenfold palindrome and mixed frame tests

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [sevenfold construction](critical-restricted-cycle.md) proves
$1.621<F_7\le 1.6235761558844$, with an infinite orbit of zero
for the closed disks at the upper endpoint. The written argument
bounds the degree of the minimum radius for this walk by six.
The exact first radius and its algebraicity remain open. I found
no blocking defect.

## The two endpoints

I checked the 61 intervals in the [lower certificate](../../TDCSG/CriticalRadius/SevenFrontier.lean).
Their successive endpoints agree from zero through 3,533,780, and
35 use shared tables. At scale $10^7$ the folded radius is 8,105,000
and the upper ordinate covers the sector since
$100\cdot3533780^2\ge19\cdot8105000^2$. The
[reduction](../../TDCSG/CriticalRadius/SevenFrontierReduction.lean)
includes a target exactly on the rim in its switch closure. A finite
trap at every sector point excludes equality with the first radius.

For the [upper certificate](../../TDCSG/CriticalRadius/RestrictedCycleSeven.lean),
an even word preserves an additive change to its starting point
at its endpoint. At intermediate steps the change alternates sign.
Thus the two shifts are $\zeta^6 c$ and $\zeta c$, and the endpoint
difference becomes $P-Q-(\zeta-\zeta^6)c$. The order of subtraction
is essential. Reversing the second word after this correction and
adding one to every direction makes the bridge start at $q=1/2+c$
and end at $\zeta^2q$.

I get the following exact rational margins with the article's
$\beta,\delta,s,r$.

$$
 1.5636\delta-0.000000000000295=2.084\cdot10^{-15},\qquad
 r/2-s-(|\beta|+\delta)r=1.08345482704143862472\cdot10^{-14}.
$$

The [transport proof](../../TDCSG/CriticalRadius/RestrictedCycleWord.lean)
uses a separate shifted copy of the outgoing chain for the return,
with offset $-2c\overline{s_i(y)}$. Both shifts fit because the
original switch tests both ends. This also explains why the full
word theorem asks separately for preservation of the disk on an
empty word. At seven the half-unit seed is fixed. Distances from
it to the iterated endpoints decrease strictly. The
[folded orbit](../../TDCSG/CriticalRadius/FoldedWalk.lean) uses
the seeds obtained by negation and conjugation, all zero in this
application. The [shifted-pair chord](../../TDCSG/Physics/Seven.lean)
uses the larger radius $1.623576155885$.

## Independent replay of the digits

I read the [certificate](../../TDCSG/CriticalRadius/SevenClosePair.lean)
as 115 and 117 blocks. I combined the little-endian 256-bit limbs
as bytes, padded each octal expansion to the declared block size
and reversed its digits. All were below seven. The two lengths
were 58,470 and 59,472. The 117,942-switch bridge begins
$1,2,3,2,1,0,6,5$ and ends $3,2,1,0,6,0,1,2$. Even after removing
two digits at each end, the counts by direction were
$16880,16863,16879,16866,16792,16792,16866$.
As a numerical cross-check I isolated the positive root of
$X^3+X^2-2X-1$ on a grid of spacing $10^{-50}$ and formed
$\zeta$ using the positive imaginary part. A walk from $q$ gave
a peak norm of about $0.8117873885308131$ at switch 19,402.
The rational proof above supplies the bound.

For an integer check, let $e_i$ be the row for $X^i$ modulo
$X^7-1$. Starting with $e_6$ and $e_1$ respectively, I updated
each row by $v\mapsto 2e_i-v$. Subtracting the endpoints and
solving $(X-X^6)D=2(P-Q)$ with constant coefficient zero gave
$D=(0,1097,-1829,2133,-2133,1829,-1097)$. Let $h$ be the row
for the bridge applied to zero, now using $v\mapsto e_i-v$.
The outgoing chain translates by the sum of its rotated copies
of $h$. The reverse subtracts the same sum. For all seven digits
I checked the first and second replacement rows exactly.

$$
 u_i=e_{-i}-2\sum_{j=0}^{3i+6}X^{2j}h=e_0+D-X^{-i}D,
 \qquad
 \sum_j (u_i)_j u_j=e_0+(X^i-1)D\bar D .
$$

The second row formula uses odd lengths so that the alternating
signs survive concatenation. The constant term in the affine
reflection is essential. The multiplier $D\bar D$ has zero
residue at one, whereas an odd block has nonzero residue modulo
seven. For even blocks, a balanced row is unique because the
only degree-at-most-six rational relation among the roots is a
multiple of the all-ones row. Alternating the positive and negative
units of the balanced row attains the bound without disk restrictions.
I recovered minimum lengths 154,993,534, 69,123,414 and 124,411,286
for cyclic differences one, two and three. These bounds concern
the specified scale and permit arbitrary interior visits.

The seven lengths are $2(3i+7)\cdot117942+1$. With digits reduced
modulo seven the first digit is always one, giving nested prefixes
from the legal one-switch word. Every pair image under the
second iterate starts with $(1,2)$ and ends with $(2,1)$. At joins
two identical involutions cancel. Thus the fixed word has infinite
range and fails injectivity in center and label. A useful next test
is whether deleting loops preserves a common substitution on the
remaining pairs.

## Contacts and registration

In physical coordinates the paired displacement has sign opposite
to its folded displacement and twice the magnitude. Indeed
$a_i=1-2(-1)^i y_i$ starts at zero and has increments
$2(-1)^i\zeta^{k_i}$. With labels $-1,1,-1,\ldots$ this is exactly
the [switch equation](../../TDCSG/CriticalRadius/SwitchWalk.lean).
At even indices two substitution rounds scale $a_i$ by
$\lambda=|2c|^2$. Each internal occurrence adds its fixed prefix.
There are finitely many such maps, so the union of the images of
the compact closures is closed. Including the odd visits by their
one-step offsets gives every disk test. This verifies the written
application of the [cover theorem](../../TDCSG/CriticalRadius/RestrictedCyclePolicy.lean).
The squared minimum radius lies in the real cubic field. A smaller
enclosing disk than the initial budget could move the seed, and
there is no proof this walk minimizes over all walks.

Fixing the exposing direction leaves at most one selected point
per state. Independent variation of each child suffices to preserve
that direction at the child. For instance, take two children
$\{0,1\}$, each of weight $1/4$, with both selected at zero and
parent $\{0,1/4\}$. Each child can vary alone at the exposed parent
zero, while varying both to one would leave the parent. Zero weights
can simply be omitted. A weight of one on a singleton self-loop
outside the field defeats the conclusion. Compactness is needed
for contacts of the minimum disk, and conjugation stability is
used for the center and squared radius.

The [transcript theorem](../../TDCSG/CriticalRadius/RestrictedCycleTranscript.lean)
counts affine frames, including the identity. Each set of at most
three tests uses a single isometry. Pulling the model center back
gives a point in the intersection of the corresponding enlarged
disks. Helly's theorem joins these intersections. It cannot give
a common registration. For example, every triple of vertices of
a square maps onto three fixed corners by a rotation. The whole
square cannot fit into their triangular hull by area. Conversely,
pairs alone cannot bound the enclosing radius sharply, as shown
by the equilateral triangle.

As an independent Lean test I obtained, for every admissible pair
and every center $p$ and radius $t$,

$$
 \mathrm{Transcripts}(m,n,\overline B(p,t))
 \quad\Longleftrightarrow\quad F_{m,n}\le t .
$$

For the reverse implication take an
[attaining seed](../../TDCSG/Supercritical/FirstRadius.lean) $x$.
The [evaluation identity](../../TDCSG/CriticalRadius/ProjectionHeightPaths.lean)
makes the frames on its critical disk infinite. Apply
`transcripts_of_frames` and translate each registration by $p-x$.
At $(5,10)$ this accepts the critical disk at every center and
rejects radius one. A one-state critical disk centered outside a
conjugation-stable input field therefore cannot satisfy `Cover`.
This separates a successful geometric fit from the field hypothesis.

The disk comparison can be checked as a separate client.

~~~lean
import TDCSG.CriticalRadius.RestrictedCycleTranscript
open TDCSG TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.CriticalRadius.RestrictedCycle TDCSG.CriticalRadius.ProjectionHeight
open Complex Set Metric

theorem disk_iff {m n : ℕ} (h : Admissible m n) (p : ℂ) (r : ℝ) :
    Transcripts m n (closedBall p r) ↔ firstRadius m n ≤ r := by
  refine ⟨fun ht ↦ ht.first_le h (Set.Subset.refl _), ?_⟩
  intro hr
  obtain ⟨x, _, hx⟩ := hasInfinite_firstRadius h
  have hi : (frames m n (closedBall x (firstRadius m n))).Infinite := by
    intro hf
    apply hx
    rw [← image_frames_eq_orbit (by have := three_le_lcm h; omega)]
    exact hf.image _
  intro k ε hε
  obtain ⟨A, hA, ht⟩ := transcripts_of_frames h hi k ε hε
  refine ⟨A, hA, fun I hI h3 ↦ ?_⟩
  obtain ⟨g, hg⟩ := ht I hI h3
  let f := IsometryEquiv.addRight (p - x)
  refine ⟨g.trans f, fun a ha ↦ ?_⟩
  obtain ⟨y, hy, hd⟩ := hg a ha
  refine ⟨f y, subset_convexHull ℝ _ ?_, (f.dist_eq _ _).trans_le hd⟩
  have hxy : dist y x ≤ firstRadius m n :=
    mem_closedBall.mp (convexHull_min (Set.Subset.refl _) (convex_closedBall _ _) hy)
  have hfx : f x = p := by change x + (p - x) = p; ring
  rw [mem_closedBall, ← hfx, f.dist_eq]
  exact hxy.trans hr
~~~

## Verification and replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/critical-radius/RestrictedCycle.lean
~~~

The library and all 23 example modules built in 11,408 jobs.
The 20 unused-tactic warnings were in the existing critical-radius
proofs at eight and twelve. I also elaborated each of the four new
modules directly. All 4,654 self-tests passed. The engine checked
16 animations with zero errors and no labels closer than three pixels.
The [replay script](../../scripts/critical-radius/RestrictedCycle.lean) passed.
I checked the internal links and anchors, parsed all eleven role
files and compared the portable goal byte for byte.

Fresh clients through direct imports and `TDCSG` checked the bracket,
the orbit of zero, two rounds on any legal word and the disk test above. At $(5,10)$ the
[finite support example](../../TDCSG/CriticalRadius/ProjectionHeightExamples.lean)
fails to match any unit disk at tolerance $(R_k-1)/2$,
where $R_k>1$ is its frame threshold. I checked that
$\{0,1\}$ matches an arbitrary singleton exactly from tolerance $1/2$
onward.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all root kinds](referee-report-walls-star.md#reproducing-the-replay)
and the [name capture](referee-report-duration-stride.md#verification-and-replay).
Select modules by `m.toString.startsWith "TDCSG.CriticalRadius.RestrictedCycle"`.
Add `TDCSG.Seven.frontier_lt_criticalRadius` to the root names before
the axiom check and export.

| Module | Theorems | Definitions |
| --- | ---: | ---: |
| RestrictedCycleWord | 7 | 3 |
| RestrictedCycleSeven | 5 | 0 |
| RestrictedCyclePolicy | 6 | 2 |
| RestrictedCycleTranscript | 5 | 2 |
| SevenFrontier, lower bound only | 1 | 0 |

All 30 new public roots, including `chart.eq_1`, and the lower
bound passed `#check` and `#print axioms`. Lean 4.36.0 accepted
the 413,752,181-byte export from an empty environment. I matched
every root by name and kind. The closure contained 44,917 theorems,
11,336 definitions, 1,005 inductive types, 1,109 constructors,
1,007 recursors and four opaque declarations. Its only axioms were
`propext`, `Classical.choice` and `Quot.sound`. The new modules
and script contain no proof placeholders, native decision shortcuts
or new axioms.
