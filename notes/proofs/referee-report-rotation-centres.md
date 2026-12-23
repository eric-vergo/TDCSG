# Independent review of rotation centres and phase data

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The centre, price, scale and spin results passed an independent source build.
I rebuilt the seven `RotationCentres` modules, `SevenOrigin`, `SevenExact`,
`TDCSG.Supercritical` and `TDCSG` in a private overlay with local dependency
artifacts. Both scripts passed through `import TDCSG`. The reported axioms
were `propext`, `Classical.choice` and `Quot.sound`. [Original checks](../../scripts/critical-radius/RotationCentres.lean) ·
[Independent checks](../../scripts/reviews/RotationCentresReview.lean)

## Legal words and thresholds

- A centre uses an affine word with the prescribed factor and all closed-disk
  prefix tests active at the seed. The identity factor gives every point via
  the empty word. For a nonidentity factor of a nonzero order, the translation
  coefficient divided by $1-u$ gives the centre in the cyclotomic field.
  The near-return correction divides the endpoint error by $|1-u|$
  and pays that displacement in the radius. The closure
  and chain tests use every strict enlargement. [Centre proofs](../../TDCSG/CriticalRadius/RotationCentresBasic.lean)
- Replaying the second word at the first centre costs $D=|p-q|$. The
  translation and four of its rotations have total length at most
  $5|1-u|D$. Strict slack at $r+11D$ comes from $|1-u|<2$. The
  hypothesis $u^{12}\ne1$ also gives irrational trace. In degree six the
  proof extends from the trace slope to every irrational real field slope in
  $(0,1)$. `order_three_price_without_infinite_orbit` verifies a price of
  22 from two genuine one-letter words at order three, where every orbit
  is finite. [Pair construction](../../TDCSG/CriticalRadius/RotationCentresPairs.lean)
- For $c\ge11$ and $u^{12}\ne1$, `critical_lt_wordPrice` checks strict
  slack above the first infinite-orbit radius for **each** word price.
  `lower_bounds` and `wordPrices_iff` compare the infimum of all such prices.
  The greatest-lower-bound formulation also gives a definite test for a
  factor without any witnesses. At five the original script verifies equality
  of the infima even though the negative chord endpoint fails the exact
  centre test at criticality. [Price proofs](../../TDCSG/CriticalRadius/RotationCentresPrices.lean) ·
  [Threshold proofs](../../TDCSG/CriticalRadius/RotationCentres.lean) ·
  [Fivefold checks](../../scripts/critical-radius/RotationCentres.lean)

## Sevenfold endpoints and recorded information

At $B=1.623576155884372$, the larger model gives a sequence of exact
centres tending to zero and an infinite orbit at zero. The scaling proof
uses the larger model radius to obtain open local affine agreement, then
takes a repeated active subword to the seed using closed prefix tests.
The outermost moved point proves strict contraction. The lower bound
$1.621<R$ and `seven_upper` give $R\le B$. All-phase tracks anchored at
zero are proved for $s>B$, and `seven_spin_iff` includes $s=B$.
`no_nontrivial_centre_zero` rules out any nonidentity exact centre there.
`approximate_not_exact` exhibits a primitive seventh root as an approximate
phase at $B$ with no exact return of that phase. [Scale proofs](../../TDCSG/CriticalRadius/RotationCentresScale.lean) ·
[Contraction proof](../../TDCSG/Supercritical/SevenOrigin.lean) ·
[Lower bound](../../TDCSG/CriticalRadius/SevenFrontier.lean) ·
[Sevenfold certificate](../../TDCSG/CriticalRadius/RotationCentresSeven.lean) ·
[Spin classification](../../TDCSG/CriticalRadius/RotationCentresSpin.lean)

The proof note correctly counts two exact **phases**.
`distinct_exact_negative_lifts` gives two distinct lifts of phase $-1$
at zero, using the two disk sign permutations at $B$. The identity is a
third exact lift. [Proof note](critical-rotation-centres.md) ·
[Independent checks](../../scripts/reviews/RotationCentresReview.lean)

`seven_prefixes` matches any finite list of phases and a finite horizon
using one larger admissible slope. The registered first bit at
phase $1-b$, for $0<b<1$, is true exactly when $b\le a$.
`first_bit_iff` and `first_bit_separates` check this including the tie. For
$0\le a<1$, `first_bits_sum` verifies the finite identity
$$
\lfloor x+na\rfloor-\lfloor x\rfloor
   =\sum_{j=0}^{n-1}\operatorname{bit}\bigl(a,(x+j)/n,0\bigr)
$$
with bits interpreted as integers. Subtract the sums for successive
horizons to get the later bit. `same_words_same_slope` also verifies that
the executing pair of words fixes the slope even when the phases, bases
and radii vary. The proof recovers the displacement by subtracting the
two translations and uses its nonzero value to cancel. [Independent checks](../../scripts/reviews/RotationCentresReview.lean) ·
[Mechanical coding](https://arxiv.org/pdf/2103.13619#page=1) ·
[Formal Hermite identity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Floor/BigOperators.html#Int.sum_floor_add_div)

## Open tests

1. Decide whether there are word prices below every $s>R$ at seven. The
   certificate gives prices below every $s>B$. Placement at $B$, the
   value and algebraicity of $R$, and persistence down to $R$ remain open
   in these results. Test whether the shifted-word certificate leaves a
   positive activation margin below $B$. [Certificate](../../TDCSG/CriticalRadius/RotationCentresSeven.lean) ·
   [Threshold tests](../../TDCSG/CriticalRadius/RotationCentres.lean)
2. Use the finite-coordinate identity to test the proposed split interval
   of limit records. The included and excluded cuts at an interior slope
   should differ at phase $1-a$, with the boundary times and the limit at
   slope one checked separately. The sum and first-bit controls verify the
   symbolic identities. The closure classification and query bounds remain
   proposed. [First-bit sum](../../scripts/reviews/RotationCentresReview.lean)

## Replay

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean scripts/critical-radius/RotationCentres.lean
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean scripts/reviews/RotationCentresReview.lean
```
