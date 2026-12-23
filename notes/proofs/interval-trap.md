# Algebraicity from finitely many interval translations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A finite family of translating words can force algebraicity at the first
infinite-orbit radius even when two open branches have overlapping images.
At order seven we construct such a family with three rationally independent
steps. Its best radius exceeds $2.61$, so it misses onset.

[Hearn et al.](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8)
ask whether critical radii are algebraic. For the interval dynamics,
[Drach, Staresinic and van Strien](https://arxiv.org/abs/2605.00186)
study translations on finite partitions with overlapping images. We also
permit overlapping source cells, with either move available on an overlap.
We use no theorem on typical maps or on their attractors.

## The certificate

Use the two closed disks at $-1,1$ with orders $m,n$ and common radius $r$.
Parametrize a segment by $c+xv$, $0\le x\le L$, with $v\ne0$ and $L>0$.
Take a finite cover of $[0,L]$ by closed subintervals $[a_i,b_i]$.
Choose one signed mixed word per cell. Its global action must add $d_i v$,
it must be active at both endpoints, and
$[a_i+d_i,b_i+d_i]\subseteq[0,L]$. The tests include every block, even
a full turn. Intermediate sites may leave the segment.

**Escape.** Require that no nonempty list of steps, allowing repetitions,
sums to zero. A sufficient test is a single additive map from $\mathbb R$
to $\mathbb R$ positive on every step. Rational independence also suffices.
For nonzero orders, convexity of the pulled-back disks makes the whole
cell legal. Replay the active words using powers of the original disk
permutations. Every itinerary has distinct return sites since a repetition
would give a zero sum. Thus every point of the segment has infinite orbit,
including all endpoints.
[`Certificate.infinite_orbit`](../../TDCSG/CriticalRadius/IntervalTrapBasic.lean)

## Descent with moving cuts

**Theorem.** For admissible orders, an escaping certificate at
$F(m,n)$ implies that $F(m,n)$ is algebraic over $\mathbb Q$.
For any feasible escaping family at nonzero orders, fixing $v$, the words
and the steps gives an attained algebraic minimum over the base, length
and all cuts. Cells may shrink to points at the minimum.
[`Certificate.isAlgebraic_firstRadius`](../../TDCSG/CriticalRadius/IntervalTrap.lean) ·
[`Certificate.minimum`](../../TDCSG/CriticalRadius/IntervalTrapMinimum.lean)

All physical displacements are algebraic by expansion at the common order.
Use any nonzero step $q=d_j$ as the coordinate unit, so $qv$ is algebraic.
The displacement $qv$ fixes the line of $v$. Its scale is free, so we
need no algebraicity assumption on $v$. At a positive transcendental
radius take a real derivation $D$ over $\mathbb Q$ with $D(r)=1$, acting on complex
coordinates as $D_{\mathbb C}$. For small positive $t$, replace
$$
 r\mapsto r-t/2,\quad c\mapsto c-tD_{\mathbb C}c,\quad
 x\mapsto f_t(x)=x-tqD(x/q).
$$
Apply the last rule to all cuts and the carrier length. The new endpoint
is exactly $c+xv-tD_{\mathbb C}(c+xv)$. The
[face descent lemma](../../TDCSG/Family/FaceDescent.lean) on a singleton
preserves its chosen spelling. Each ratio $d_i/q$ is algebraic, so
$f_t(x+d_i)=f_t(x)+d_i$.

Only finitely many comparisons must survive. For coverage, a gap would
split the moved cells into those on the left and those on the right.
Both classes are nonempty since the endpoints are covered. Take the
largest original right end in the first class and smallest original left
end in the second. They cannot have overlapped, since that comparison
survives. Their original gap contradicts coverage. This argument needs
no global monotonicity of $f_t$.

The decrease contradicts minimality at onset. For the placement minimum,
restrict to radii no larger than one feasible value. Both ends of the
segment have norm at most $r+1$ by the first active block at each.
This bounds the base, length and cuts. Any nonzero step bounds the
length away from zero. Closedness of coverage follows by testing
each fixed fraction of the carrier length against a finite union of
closed conditions. Compactness gives attainment and descent gives
algebraicity.

## Sevenfold test and controls

In [the Lean examples](../../scripts/critical-radius/IntervalTrap.lean) take $m=7$, $n>3$,
$\zeta=\exp(-2\pi i/7)$ and $v=-2(1-\zeta^3)(1-\exp(-6\pi i/n))$.
On $[0,4],[4,5],[5,7]$ use the respective steps
$$
 1,\qquad 2\Re\zeta,\qquad 2\Re(\zeta^2)-2.
$$
Multiplying a rational relation by $\zeta^2$ reduces it to independence
of the first six powers. The first and last images overlap in their
interiors. Commutators and rotated copies give words of at most 24
blocks. The radius $80$ suffices by the elementary cost bound, including
at the mixed $(7,5)$ seam.

At $(7,7)$ the first displacement alone has norm
$2|1-\zeta^3|^2>7.22$. An active nonempty word starts and ends within
$r+1$ of zero, so $r>2.61$ regardless of cuts or spelling. Hence the
attained minimum for this family lies in $(2.61,80]$, strictly above
[the certified upper bound](../../TDCSG/CriticalRadius/RotationCentresSeven.lean)
$F(7,7)\le1.623576155884372$. This excludes the specified scale.
A next test is a shorter independent triple with legal prefix costs
near the upper bound.

If $F(7,7)$ were transcendental, every finite certificate there would
have a formal zero sum (`Certificate.cancellation_seven`). This says
nothing about whether those cells can be visited in that order.
In `two_cycle`, opposite nonzero steps actually alternate on the two
open cells. This only proves periodicity of the selected returns.
In `stationary`, an identity word at radius one covers the segment
while every full disk orbit is finite. Existence of an escaping
certificate at sevenfold onset and algebraicity there remain open.

## Reproduction

```sh
lake build TDCSG
lake env lean scripts/critical-radius/IntervalTrap.lean
```
