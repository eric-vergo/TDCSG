# Separating fivefold charts by single-site readings

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**A summable mixture of distinct translated fivefold charts is determined
by its single-site readings when each radius carries finitely many nonzero
coefficients.** The number can grow without bound across radii.
[The finite-support theorem](../../TDCSG/Walls/ArcTomographyFinite.lean)
also gives a noise bound. If every reading has absolute value at most
$\epsilon$, then a coefficient at a radius with $m$ nonzero coefficients
has absolute value at most $2^m\epsilon$. Only that radius needs finite
support for this estimate.

Here a chart is any translate of the [internal sample](walls-star-model.md)
of an infinite closed orbit at $s>R$, where $R=\sqrt{3+\varphi}$.
Write $S_i$ for the resulting sets. A reading at $p$ is
$\sum_i c_i\mathbf1_{S_i}(p)$, with $\sum_i|c_i|<\infty$.
The coefficients may be complex. Apply the theorem to the difference
of two mixtures after combining identical sets. In Lean the zero test is
`eq_zero_of_finite_charts` and the estimate is `norm_le_of_finite_charts`.

## What one radius contributes

Put $K_s=\{x:T(x)\le s\}$ for the closed seed window.
First consider physical readings and group repeated pairs by their total
coefficient,
$$
f(p)=\sum_i c_i\mathbf1_{K_{r_i}}(p-\delta_i),\qquad
d_s(y)=\sum_{i:(r_i,\delta_i)=(s,y)} c_i .
$$
All $r_i>R$. For each $s>R$ there is a nonempty finite mask $A_s$
of disk centres, independent of the mixture. If $|f-g|\le\epsilon$
on any dense physical set for a continuous function $g$, then
$$
\left|\sum_{a\in A_s} d_s(z-a)\right|\le 2\epsilon
\qquad(z\in\mathbb C).
$$
[The mask estimate](../../TDCSG/Walls/ArcTomography.lean)
is `exists_mask_bound_of_diskCut`. The sites $2P(a)$ for weight-zero
labels are dense by paired rounding. Taking $g=0$ and $\epsilon=0$
gives `exists_mask`. If only one coefficient is nonzero at its radius,
the same $2\epsilon$ bounds it. This constant against a continuous
background is sharp. One row of weight two is everywhere exactly one
unit from the constant function one.

### Choosing the mask

1. [Finite word tests](../../TDCSG/Walls/CutDescent.lean) express
   membership using positive Boolean combinations of closed disks.
   Each word asks for all its prefix tests. Adding successful disk
   tests preserves membership. Above a fixed cutoff $t>R$ one finite
   family of centres works for every $s\ge t$ (`exists_diskCut_above`).
2. The window contains a neighbourhood of zero and has nonempty
   exterior. Its boundary is uncountable, since removing a countable
   set from the plane leaves it path connected. Every boundary point
   lies on a test circle. Write it as $a+v$, with $a$ a test centre
   and $|v|=s$. For each such $v$ collect all centres reaching the
   boundary at that displacement. There are finitely many possible
   masks, so one nonempty mask occurs for uncountably many $v$.
   At a single contact the formula agrees locally with that disk
   by monotonicity. See [`DiskCut.exists_mask` and
   `DiskCut.locally_disk`](../../TDCSG/Walls/ArcTomographyCut.lean).
3. Fix $z$. The circle about $z$ of radius $s$ meets each noncoincident
   translated test circle in at most two points. The support is
   countable, so a displacement with the chosen mask survives all
   exclusions. Approach $z+v$ from inside and outside through the
   dense observation set. A row with nonzero coefficient jumps precisely
   when its radius is $s$ and its offset is $z-a$ for $a\in A_s$. All jumps have the
   same orientation. [`exists_mask_limit`](../../TDCSG/Walls/ArcTomographyJump.lean)
   passes to the sum by dominated convergence with bound $2|c_i|$.
   The continuous background has zero jump.

For a finite support, take the lexicographically greatest offset and
greatest mask centre, comparing real parts first. Their sum has a
unique representation. Removing the detected coefficient at most
doubles the remaining error. Induction gives `finite_mask_bound` and
the stated $2^m\epsilon$ bound. No separation between offsets or
between radii enters.

## Internal samples and general summable slices

Fix one translation $u_0$. Only translations with
$u_i+I(b_i)=u_0$ for a weight-zero label $b_i$ can contribute at
$I(a)+u_0$. There their rows have physical offsets
$-p_{j_i}(b_i)$, with $p_{j_i}$ the chart endpoint for the given seed.
Coincident radius-offset pairs in this group give identical translated
sets. This is `exists_aligned_group`.

For infinite support within a radius, `eq_zero_of_reading`,
`slice_zero_of_continuous` and `eq_zero_of_chart` take one explicit
input. For a nonempty finite $A$, convolution with its indicator
must have zero kernel on summable functions on the additive plane.
The geometric proof works for every $s>R$, including below the
necklace radius. It uses no lower gap above $R$.

For comparison, [Rosenblatt’s translation theorem](https://doi.org/10.1017/S1446788700038519)
concerns finite linear combinations of translates of a single
$L^p$ function. Here the functions may have different radii and
only dense physical samples enter the jump argument.

Run `lake build TDCSG.Walls` and `lake env lean scripts/walls/ArcTomography.lean`.
The [controls](../../scripts/walls/ArcTomography.lean) include $n+1$ offsets
at the necklace radius plus $n$, arbitrary finite translations of an
actual chart, and cancellation of duplicate rows. A subcritical window
is empty. With increasing radii and unit coefficients every pointwise
series eventually adds one at each step, so Lean's default value zero
for a divergent sum would give a false zero test without summability.
The [finite crop test](../../scripts/reviews/ArcRowsReview.lean) rules out a
uniform coefficient estimate from any bounded internal crop and any
finite set of physical probes. Fix chart zero of seed zero at $s>R$ with weight
one. A slightly larger radius gives another chart that agrees on the
entire crop and all those probes. Giving it weight $-1$ hides the first
coefficient. An open question is what accuracy a finite crop gives
when the other radius-offset pairs belong to a prescribed compact set
separated from the target.
