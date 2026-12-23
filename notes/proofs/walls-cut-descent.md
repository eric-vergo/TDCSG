# Fivefold endpoint prices and finite cuts

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Write $R=\sqrt{3+\varphi}$, $S=2\sqrt{4-\sqrt5}$ and $T(x)$ for the
least radius with infinite closed orbit from $x$. Use the closed
fivefold disks centred at $-1,1$. The strict orbit at $r$ is the union
of the closed orbits at smaller radii.

**For every pair joined by an unrestricted word, the endpoint price
equals the supremum certified by [finite barriers](walls-finite-cut.md)
from either endpoint.** This is `exact_five` in
[CutDescentBounds](../../TDCSG/Walls/CutDescentBounds.lean). At a
positive price other than $R$, a word and a finite barrier both attain
the price. At $R$ a word can attain the price with no matching finite
barrier, as in `critical_split`.

## Why infinite orbits approach zero

[Hearn et al.](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=4)
use a pentagonal chord to produce an infinite orbit at $R$. Here the
key is to make a path cross a second path in the conjugate plane.
The two projections are the cyclotomic coordinates of the
[cut-and-project construction in §3.2 of Baake et al.](https://arxiv.org/pdf/math/0609393#page=10).
The graph and its legal disk moves are checked in Lean.

1. For $a\in\mathbb Z^5$ use $P(a)=\sum a_j\zeta^j$ and
   $I(a)=\sum a_j\zeta^{2j}$, with $\zeta=e^{2\pi i/5}$. For seed $z$,
   keep weights $\sum a_j=0,1$ and $|P(a)-(z+1)/2|\le r/2$. Join
   $a$ of weight zero to $a+e_j$ whenever both are present. A reachable
   weight-zero label gives the actual orbit point $z-2P(a)$.
   Conversely a valid translation between such points lifts to a walk
   of internal excursion at most the word length plus one.
   See [CutDescentWalk](../../TDCSG/Walls/CutDescentWalk.lean).
2. Fix $0<\rho<t-R$. Round points of a unit-spaced vertical line in
   the internal plane to weight-zero labels with $|z-2P(a)|\le\rho$
   and bounded internal error. Consecutive differences form a finite
   set because both projections are bounded. For each difference
   `cyclotomic_lens_zero` supplies one translation word valid at every
   relevant starting point. The maximum length bounds the width of
   the resulting [strip](../../TDCSG/Walls/CutDescentStrip.lean)
   independently of the seed, position, orientation and height.
3. Rotate a long internal displacement to the horizontal. A strip
   between the endpoints can be extended above and below the entire
   finite walk. The [crossing lemma](../../TDCSG/Walls/CutDescentCrossing.lean)
   gives vertices at squared distance at most $1/2$. Only the
   weaker distance bound one is needed here. For the label difference
   $d$, Parseval gives
   $5\sum d_j^2=(\sum d_j)^2+2|P(d)|^2+2|I(d)|^2$.
   When $t\le r$ and $((r+t)/2)^2<6$, the sum of squares is less
   than three. A difference of two distinct basis vectors has
   internal length greater than one. Thus the vertices coincide or
   share a legal edge at $r$, by
   [CutDescentBasic](../../TDCSG/Walls/CutDescentBasic.lean).
4. Consequently a component missing the central ball has bounded
   internal diameter. Its physical diameter is already bounded.
   [CutDescentEnclosure](../../TDCSG/Walls/CutDescentEnclosure.lean)
   obtains one finite list of possible output maps. For any cutoff
   above $R$, we can take $t$ below that cutoff and at most $11/5$,
   then shrink $\rho$ as needed. Since $S<8/3$, the contact estimate
   holds up to $S$. Above $S$ the closed disk union has dense orbits
   and exterior points are fixed.

In particular `zero_mem_closure_orbit_five` proves that every infinite
closed orbit at $r>R$ approaches zero at $r$ itself. For an infinite
orbit at $R$, use an intermediate radius below any proposed larger
strict radius. This proves `exact_five` by `exact_five_iff`.

## Uniform bounds and prices

For each $t>R$, `exists_uniform_bound_five` gives one $N$ for **all**
$r\ge t$ and seeds $x$. Closed orbits with $r<T(x)$ and strict orbits
with $r\le T(x)$ are finite of size at most $N$. Indeed a point near
zero already has an infinite orbit by replaying the critical orbit
of zero with a little extra radius. A finite closed orbit must miss
a fixed ball. A single family of output maps also covers the union of
smaller orbits by starting the estimate slightly below $t$.

* `exists_uniform_test_five` detects $T(x)\le r$ by more than $N$
  distinct points in the forward word ball of depth $N$.
  [CutDescent](../../TDCSG/Walls/CutDescent.lean) removes the seed
  dependence of the distinctness test. At most five reachable affine
  maps can give the same output at one seed. Take all sets of words of
  length at most $5N$ representing more than $5N$ distinct maps.
  Then $\max(t,T(x))$ is the minimum over these sets of the maximum
  of $t$ and their word costs. This is a finite formula for all $x$.
  The proof gives existence of the cutoff depth, without a numerical
  estimate for its size.
* `isAlgebraic_seedThreshold_five` proves algebraicity for algebraic
  seeds. Local maxima also have algebraic values. The critical value
  is algebraic directly. At higher values the strict orbit at the
  threshold is finite, so the existing contact theorems apply.
* [CutDescentAttainment](../../TDCSG/Walls/CutDescentAttainment.lean)
  proves that every represented affine motion $g$ has continuation
  radius at most $\max(T(x),T(gx))$. Above $R$, move both infinite
  endpoints near zero and use the local word theorem there. A finite
  orbit at either endpoint gives attainment by a positive gap to
  inactive tests. Thus `active_iff_radius_le_five` and
  `mem_orbit_iff_endpoint_le_five` hold at every nonnegative radius
  other than $R$. Attainment for all motions at $R$ is left open.
* `exists_uniform_certified_five` supplies one finite budget for all
  prices $r\ge t>R$. Below $R$ the finite group gives a bound at
  each fixed radius. The critical split excludes every budget at $R$,
  proving `exists_certified_five_iff` for positive prices.

The [checks](../../scripts/walls/CutDescent.lean) also test the forty-site
pin obstruction and the formula
$T(x)=\inf_w\max(\mathrm{price}(w,x),R+|w(x)|)$.
When $T(x)>R$, words of price $T(x)$ land arbitrarily near zero.
A critical chord seed can fail to attain this infimum.
A further test is to bound the word depth as $t$ decreases to $R$.

## Replay

The cut results are in `TDCSG.Walls.FiniteCut`. The strip proof uses
`TDCSG.Five.cyclotomic_lens_zero`. The downstream
axiom checks use only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake build TDCSG.Walls.CutDescent
lake env lean scripts/walls/CutDescent.lean
```
