# Referee report on moving binary alphabets

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Conclusion.** I found no defect in the eight Lean modules, the
[pair argument](walls-block.md) or the [counting argument](walls-block-count.md).
For even $N\ge4$ binary registers and the prescribed erasure errors,
the maximum at every vertex of a transported alphabet is $2^{N-2}-1$.
The grid and either Penrose side support such transport exactly for
$r\ge R=\sqrt{3+\varphi}$. The proof needs only linear growth for pairs
with equal stabilizers. At $R$ it establishes the stronger conclusion
of finite orbit for every such pair of distinct sites.
[Paper, Section 27](../walls.md#27-moving-a-binary-alphabet)

## Synchronization and the centre exception

1. The interior model turns the **closed** disk. Whether a point moves
   is a separate test because the centre stays put. The condition
   `SameStabilizer` quantifies over the whole group. After a prefix $g$,
   a letter $f$ fixes $gp$ exactly when $g^{-1}fg$ fixes $p$. This
   justifies synchronized motion at every prefix and deletion of the
   letters fixing the pair, even when only one site belongs to the
   disk. An arbitrary common edge word has no such synchronization
   requirement.
2. For a moving segment $(x,x+v)$ relative to the centre, let
   $u=|x+tv|$. The squared margin is at least $t(1-t)|v|^2$.
   If $|x+tv+e|\ge r$, then
   $r^2-u^2\le 2(|r|+1)|e|<t|v|^2/2$, impossible for $0<t<1/2$.
   Motion itself forces $r\ge0$. A stationary near endpoint must
   therefore be the centre. Its distinct stationary partner has
   distance $|v|>r$ from the centre. The moving far endpoint then
   gives $|v|\le r+|\delta|$, excluded by the strict gap test.
3. **Negative control.** Set $r=1/2$ and use coordinates relative to
   the right centre. The two segments are
   $(-1/20,1/2)$ and $(0,11/20)$. Here $v=11/20$,
   $\delta=1/20=v/11$, $e=0$, and $|\delta|=|v|-r$. The right turn
   moves both endpoints of the first segment, including its boundary
   point, and fixes both endpoints of the second. The disks are
   disjoint, so on the first pair a word acts by the net right
   rotation and the second pair is fixed by every word. Both pairs
   separately have equal stabilizers. Allowing equality in the extra
   gap test would thus invalidate the one-letter comparison. The
   example concerns that local lemma only. These segments are in
   different ordered orbits.
4. Reverse both endpoints and exchange the two segments to get the
   converse comparison. This changes $(v,\delta)$ to $(-v,-\delta)$,
   retaining the cone hypothesis. Every moving step rotates both
   vectors by the same unit multiplier. A fixed step uses the identity. The
   inequalities are invariant in either case.
   [Cone and tracking](../../TDCSG/Walls/BlockCone.lean)

## Repeated words and local projection

A word taking one pair to the next can change active letters on
repetition. I checked the induction without assuming repetition of its
first mask. Write $x_m=g^m x$ and $v_m=g^m(x+v)-x_m$. Apply the
four-point comparison to $g^m$ on the **original** two segments. For
one unit multiplier $a_m$ it gives
$$
 v_m=a_m v=v_{m+1},\qquad x_{m+1}-x_m=a_m\delta.
$$
Since $v_0=v\ne0$, every $a_m=1$. The bound
$|x_m|\le\max(|x|,1+r)$ then rules out every nonzero $\delta$.
Outside the disk union the same bound holds because the orbit is fixed.

Take the comparison radius $D=|v|/2$, reduced to
$\min(D,|v|-r)$ only if $r<|v|$. Choose $g$ or $g^{-1}$ so that
$z=\delta/v$ has nonnegative real part. If
$|\delta|>(|v|+4(|r|+1))|\operatorname{Im}z|$, then
$4(|r|+1)|\operatorname{Im}z|<|v|\operatorname{Re}z$.
Thus $0<\operatorname{Re}z<1/2$ for $|\delta|<D$, and the cone test
applies with $e=i(\operatorname{Im}z)v$. This yields the required
local estimate with constants independent of the word budget.
[Projection and iteration](../../TDCSG/Walls/BlockProjection.lean)

## Independent spacing and counting checks

For an integral label $a$ write $P(a)=\sum a_j\zeta^j$ and
$I(a)=\sum a_j\zeta^{2j}$. An independent check of the reciprocal
scale uses the integers
$$
 A=\sum_j a_j(a_j-a_{j+1}),\qquad B=\sum_j a_j(a_{j+1}-a_{j+2})
$$
with cyclic indices. Expanding the squares gives
$|P(a)|^2=A+B\varphi$ and $|I(a)|^2=A+B(1-\varphi)$.
Their product is the integer $A^2+AB-B^2$. If $P(a)\ne0$, irrationality
of $\varphi$ keeps the second factor nonzero too. Hence
$|P(a)||I(a)|\ge1$. For two different endpoints with the same phase,
take $a$ to be their label difference. Then $|I(a)|\le 2\ell M$
with $\ell=|1-\zeta^2|$. This gives spacing at least $1/(2\ell M)$
for $M>0$ and excludes such a difference for $M=0$.

The [formal count](../../TDCSG/Walls/BlockCount.lean) uses the golden
minimum instead. Subtracting the constant weight from $5a$ preserves
both projections up to a factor five and gives weight zero. The least
$k\ge0$ with $10M<\varphi^{k+1}$ satisfies $\varphi^k\le10(M+1)$,
including $k=0$. Dividing the projected bound by five gives spacing
$s/(50(M+1))$, with $s=|1-\zeta|$. The strict inequality on the
internal coordinate is in the correct direction.

A fixed finite cover by **open** balls of radius $D/2$ makes distances
within each ball strictly less than $D$. With projection constant $C$,
assign bins of width $s/(50C(M+1))$ to the shifted transverse coordinate.
A shared floor index forces a strict gap smaller than that width. The
strict choice of the bin count includes the upper endpoint. Choosing
one phase, ball and bin per point therefore gives an injection into a
finite set before using natural cardinality. The [orbit decomposition](../../TDCSG/Walls/BlockOrbit.lean)
sums the resulting bounds over five segment orientations. No disjointness
of the cover or uniqueness of label lifts is needed.
[Growth theorem](../../TDCSG/Walls/BlockGrowth.lean)

## Midpoint and transport checks

* The [midpoint argument](../../TDCSG/Walls/BlockMidpoint.lean)
  deletes each step fixing both sites. Such a step could move the
  midpoint at the reduced radius. At a genuinely moving step the
  parallelogram law puts the midpoint in the reduced closed disk and
  preserves the chord length. The midpoint may itself be the centre.
  A midpoint and one of five displacements determine an ordered pair,
  so infinite ordered orbit implies infinite midpoint orbit. Positivity
  of $R$ forces a positive radicand before squaring, giving
  $R^2+|q-p|^2/4\le r^2$. This is a necessary condition only.
* Let $A(M+1)$ be the linear bound and $B$ the edge budget. With
  $L=A(2B+1)+1$, any translated $L$ by $L$ grid square would require
  $L^2$ images inside budget $2LB$, whereas
  $A(2LB+1)\le A(2B+1)L<L^2$. For the Penrose side the sampled
  quadrant has budget $10B$. Connecting an arbitrary vertex to its
  origin carries both distinctness and equality of stabilizers there.
  This is why the result covers vertices outside the sample.
  [Transport](../../TDCSG/Walls/BlockTransport.lean)
* For distinct sites the block condition implies equality of stabilizers.
  The contrapositive forces a singleton intersection at every vertex.
  No converse is needed. The [erasure classification](walls-erasure-bound.md)
  now applies separately at each vertex to arbitrary complex encoding
  amplitudes. Writing $N=n+2$, positivity of $n$ and evenness of $N$
  give exactly the stated register range. The lower bound restricts
  the nonconstant complement code along an injection of logical indices.
  One matrix works for every pair of distinct sites. The edge bound
  constrains transport only, while the error word on survivors has
  no length limit. [Dimension theorem](../../TDCSG/Walls/BlockCapacity.lean)
* The overlap equations compare two branches at a fixed vertex and
  known erasure position. Each branch can use its own collective
  permutation. The theorem does not impose comparisons between vertices,
  recover an address, or cover independent errors at the surviving
  positions. The [three-site conjecture](walls-block.md#further-question-about-three-points)
  remains open and plays no role in the proof.

## Public verification

The [umbrella](../../TDCSG/Walls.lean) imports `BlockCapacity`,
`BlockCount` and `BlockMidpoint`. Lean 4.36.0 completed all 9,452 jobs
in `lake build TDCSG`. The only warnings were eight unused tactics in
`CriticalRadius/Eight` and twelve in `CriticalRadius/Twelve`. The
project test driver was last run for the [paired review](referee-report-walls-paired.md#public-verification)
at `e661864`. I did not rerun it for this review.

Twenty-four fresh examples with only `import TDCSG` passed. They include
conjugation and reversal, common word reduction, the strict centre gap
and its boundary arithmetic, exclusion of nonzero cone translations,
the zero budget, slice counting, linear growth, midpoint membership,
finiteness below the midpoint bound and at equality for a block, and
the static four-state maximum at $R$. The checks also cover actual
critical tracks, singleton overlap, pointwise maxima of three and
fifteen, shared amplitudes, both subcritical exclusions, both dimension
exclusions, attainment at $R$ and Penrose attainment at the necklace
radius.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| BlockCone | 6 | 2 |
| BlockProjection | 3 | 0 |
| BlockCount | 1 | 0 |
| BlockOrbit | 4 | 2 |
| BlockGrowth | 1 | 0 |
| BlockMidpoint | 4 | 1 |
| BlockTransport | 5 | 0 |
| BlockCapacity | 5 | 1 |
| Total | 29 | 6 |

All 35 public roots matched `#print axioms` and their declaration kinds
in the leanexport 3.1.0 stream. The dependency closure contained 28,505
distinct theorem names, 8,467 definitions, 864 inductive types, 969
constructors and 866 recursors. Both inventories gave exactly `propext`,
`Classical.choice` and `Quot.sound`. The empty default kernel accepted
the stream via `leanchecker --from-export`.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.BlockCapacity, `TDCSG.Walls.BlockCone, `TDCSG.Walls.BlockCount,
    `TDCSG.Walls.BlockGrowth, `TDCSG.Walls.BlockMidpoint, `TDCSG.Walls.BlockOrbit,
    `TDCSG.Walls.BlockProjection, `TDCSG.Walls.BlockTransport].contains m
```
