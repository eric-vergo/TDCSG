# Referee report on separated area capacity and two-site confidence

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The [capacity proof](physics-sector-bound.md), [confidence proof](physics-lens-projector.md)
and [physics overview](../physics.md#514-what-can-a-single-occupation-bit-reveal)
agree with the checked Lean declarations. The register is a finite direct
sum of complex $L^2$ spaces on planar area. A site multiplies the sector
at radius $r_i$ by the closed window indicator evaluated at $z-x$.

## Single-site capacity

The upper bound in `card_le_of_lattice` applies to any complex linear
isometry with pairwise disjoint compact **closed essential supports**
per sector and identical basis-letter diagonals at weight-zero probes.
Radii must exceed the fivefold threshold and may repeat. Letter-dependent
sector masses are allowed. The convolution support is the sum of the
essential supports. At a maximum of the common support norm,
`offset_eq_of_isMaxOn` forces two representations in the same sector to
use the same offset. `card_le_at_extreme` only needs separation at offsets
that contribute to that maximum. `exists_sharp` attains equality for any
positive finite number of distinct above-critical radii and gives scalar
compression on all logical superpositions.
[Capacity and sharpness](../../TDCSG/Physics/SectorBound.lean) ·
[Convolution supports](../../TDCSG/Physics/SectorBoundSupport.lean)

The original controls rule out three separated letters in two sectors and
verify attainment at three radii, a null singleton mask, tangent compact
supports, and a one-sector orthonormal pair with equal diagonals and
coincident supports.
Vanishing pointwise product permits touching essential supports. The
capacity for overlapping supports under full scalar compression remains
open here. The fresh `dense_survivors` and `capacity_after_erasure` controls
obtain the upper bound from single-site diagonals only on surviving probes.
[Original controls](../../scripts/physics/SectorBound.lean) ·
[Independent controls](../../scripts/reviews/AreaPairReview.lean)

## Two-site readings and the copied bit

With finitely many **distinct** above-critical radii, `eq_zero_of_read_zero`
identifies integrable complex sector densities up to area-null sets from
the full family of surviving two-site readings beyond any internal
separation bound. Choose the chord to exclude smaller sectors and shrink
the lens at a largest contributing sector, then vary its midpoint to
detect the signed density. This is the role of the midpoint variation
mentioned in §5.14. In `sampleOutside`, erasure excludes labels by internal
position. The hypothesis `¬ RelativelyDense E` supplies a ball of each size
somewhere in the complement, with the center left free. This is the
meaning of arbitrarily large holes in the research map. Physical inputs
are $2P(a)$ and $2P(b)$. The new `hit_physical_bound` control bounds
their distance on a positive hit by some sector-window diameter, even
with arbitrarily large internal separation.
[Reading and uniqueness](../../TDCSG/Physics/LensProjectorRead.lean) ·
[Surviving pairs](../../TDCSG/Physics/LensProjectorGeometry.lean) ·
[Independent controls](../../scripts/reviews/AreaPairReview.lean)

`exists_likelihood` chooses one orthonormal pair per encoder, then one
displacement per tolerance and internal separation bound, then a base
site for each allowed erasure. `confidence_lub` gives equal-prior
posterior supremum one on positive-probability hits. Whether a specified
encoder attains that supremum is a separate question. In
`exists_not_restores` the environment receives the conjunction bit and
the receiver keeps the projected area register. For the selected sites,
every isometric decoder into the stated arbitrary residual and syndrome
spaces fails exact restoration of all logical inputs.
`sharp_single_and_joint` checks this on the same code that corrects
each individual copied site bit.
[Confidence and restoration](../../TDCSG/Physics/LensProjector.lean) ·
[Channel and restoration definitions](../../TDCSG/Physics/SiteDecoderChannel.lean)

`original_basis_likelihood` favors either original basis letter on a
separated two-sector code. On the same code `balanced_basis_half`
gives posterior $1/2$ on every positive hit for the balanced basis.
The original `no_uniform_floor` control fixes two distinct above-critical
radii and, for every $\delta>0$, gives a code correcting each single bit
with every pair and every unit input having hit probability below $\delta$.
That code still has posterior supremum one in a suitable basis.
The repeated-radius control gives signed cancellation in the density
problem, and the half-plane control verifies an unbounded erasure.
[Independent controls](../../scripts/reviews/AreaPairReview.lean) ·
[Original controls](../../scripts/physics/LensProjector.lean)

Croke et al. use the posterior given a specified outcome in Eq. (2).
Here that outcome is restricted to a two-site hit. Baake and Grimm's
Eq. (9) uses the window overlap area for the autocorrelation coefficient.
Here the same lens integrates an unknown density at a variable midpoint.
Li and Boyle's §III traces out spatial tensor factors in a tiling state.
Here the erased set restricts the admissible probes and the receiver
retains the area register.
[Croke et al., Eq. (2)](https://arxiv.org/pdf/quant-ph/0604026#page=1) ·
[Baake and Grimm, Eq. (9)](https://arxiv.org/pdf/math/0610411#page=4) ·
[Li and Boyle, §III](https://arxiv.org/pdf/2311.13040#page=3)

A next test is to fix confidence, erasure and separation, and check
whether operator-norm compactness of an encoder family gives a positive
hit floor by continuity at strict witnesses. A quantitative bound with
concrete support and regularity constraints remains open here.

## Replay

The seven area modules, then `TDCSG.Physics` and `TDCSG`, rebuilt in
dependency order in a private overlay. The overlay used symlinks for
unchanged artifacts and excluded prebuilt artifacts for all nine
rebuilt modules. All three scripts ran against that overlay through
`import TDCSG`. The printed axiom lists contained only `propext`,
`Classical.choice` and `Quot.sound`. The six fresh declarations are in
`TDCSG.Physics.AreaPairReview`. Replay in a standard checkout with

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
for script in SectorBound LensProjector AreaPairReview; do
  caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -R . scripts/*/"$script.lean" || exit
done
```
