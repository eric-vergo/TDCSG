# Referee report on the one-site and two-site plane encodings

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Conclusion.** For the interior fivefold action a Borel plane embedding
into the disk union with null image, exact orbit labels by selected
displacement and a common word budget on Penrose vertex edges exists
exactly at $r>R=\sqrt{3+\varphi}$. No nonzero translation works everywhere
on its selected image. A pair of sites gives a separate construction above
$R$ with a uniform bound on displacement error and arbitrarily close
pairs at distinct addresses. The one-site obstruction leaves the sharp
threshold for synchronized pairs open.
[Article](../walls.md#22-encoding-the-plane-at-one-disk-site)

## Proof checks

1. **Orbit separation.** On $c+tv$ with $v=1+im$, a nonzero translation
   along the line has nonzero real part. Its slope would have to be $m$,
   excluded for every projected label. For a rotation $z\mapsto dz+a$
   with $d\ne1$ the imaginary part of $d$ is nonzero, so the preimage
   parameter of a possible intersection is uniquely
   $-\operatorname{Im}((dc+a-c)/v)/\operatorname{Im}d$. Removing all
   such parameters leaves an uncountable Borel set. The Lean construction
   also removes a harmless parameter zero from total division by zero.
   The Borel isomorphism theorem gives an embedding of the whole plane
   into this set. No orbit meets its image twice. A word fixing a seed
   acts identically as an unrestricted affine transformation. A disk word
   fixing a seed has this property after its idle letters there are
   removed. Its action elsewhere can differ.
   [Transversal](../../TDCSG/Walls/Transversal.lean)
2. **Selection and ties.** Finite patches and the covering radius give a
   minimum, then a countable enumeration gives a Borel choice. The Lean
   selector uses existence and choice. Its public properties specify a
   measurable minimizer without prescribing which vertex wins a tie.
   A vertex is selected at itself. If $d>0$ separates distinct vertices,
   the strict inequality $2|u|<d$ makes $p$ the unique nearest vertex to
   $p+u$ simultaneously for every $p$ on that side.
   [Address](../../TDCSG/Walls/PlaneFoldAddress.lean)
3. **Full product.** Fix $r>R$. One $s<r$, tolerance $\rho>0$ and
   seed map $\eta$ work for all sufficiently large depths. For each such
   depth $n$, each side $V$ and every radius at least $s$, the chart
   $H(p,u)=C_n(p)+\eta(u)+E$ has the orbit of $\eta(u)$ on
   $V\times\mathbb C$. Here $u$ is unrestricted. The tolerance bounds
   $|\eta(u)+E|$, independently of $|u|$. Deleting inactive letters
   preserves endpoints along one trajectory, so the seeds still separate
   disk orbits. At equal displacement injectivity reduces to that of
   $C_n$ on $V$. The chart image lies in the disk union because all
   its orbits are infinite. The Borel inverse follows from injectivity on
   the standard Borel product. Infinitely many disjoint translates of
   the seed range in a bounded set force that range to have zero area.
   Countability of $V$ then gives zero area for the whole chart.
   [Chart](../../TDCSG/Walls/PlaneFoldChart.lean) ·
   [Area](../../TDCSG/Walls/TransversalArea.lean)
4. **Words.** Fixing $n$ and a signed direction gives one word before
   choosing the side, vertex, displacement or operating radius at least
   $s$. At arbitrary pairs a word may depend on the vertices but still
   works at all displacements and all these radii. The uniform upper
   constant can depend on depth. The lower bound for every actual word
   uses nonresonance of the translated seed. For equal selected residuals
   $x-y=p(x)-p(y)$, so both metric bounds pass to the original plane.
   At $r\le R$ a hypothetical embedding already contradicts the Penrose
   obstruction by restriction to vertices. This converse uses the edge
   condition.
   [Selected fold](../../TDCSG/Walls/PlaneFold.lean)
5. **Synchronized pair.** For $0<\sigma\le\rho$ and $|u|\le1$ both
   offsets $\pm\sigma u$ satisfy the same word tests. The pair edge law
   therefore uses the identical word on both sites. Its selected version
   holds on a common small disk of offsets at every edge. The lens bound
   is checked at the chosen operating radius $r$ using
   $3|2E\tau^n|+\sigma\le r-R$. The mean and scaled difference recover
   vertex and residual from exact data whenever $\sigma\ne0$. At fixed
   address the pair depends continuously on the residual. No continuity
   across changes of selected address is assumed.
   [Pair](../../TDCSG/Walls/PlanePair.lean)
6. **Limits.** If a translation took each selected one-site value into
   its own orbit, the residual would agree at each translated pair.
   Its zero set would have this period, impossible for a nonzero
   translation by Penrose aperiodicity. For the pair, take any injective
   sequence of vertices. Their means are in a common compact ball.
   Successive terms of a converging subsequence are as close as desired,
   and at vertices both sites equal the mean. This excludes a uniform
   positive tolerance for recovering the exact address at any fixed
   depth. An independent reviewer checked both proofs and separately
   derived the point-dependent word obstruction and strictly positive
   pair distances arbitrarily close to zero for positive scale.
   [Limits](../../TDCSG/Walls/PlaneFoldLimits.lean)

## Independent checks

At $r=11/5$ take $n=16$ and $\sigma=1/100$. From $\tau<5/8$,
$|E|\le2$ and $R<54/25$,
$$
 3|2E\tau^{16}|+\sigma
 \le12(5/8)^{16}+1/100
 <17/1000<1/25<11/5-R.
$$
The same cloud words with tolerance $1/100$ also supply one-site
chart data by choosing a transversal in that ball. For site errors
$e_+,e_-$, the recovered displacement changes by
$(e_+-e_-)/(2\sigma)$. Opposite errors of size $1/10000$ attain
the bound $1/100$. Equal errors cancel.

Twenty-one fresh examples using only `import TDCSG` checked the
unchosen tied chart and uniqueness of selection, reconstruction,
covering bound, different residual orbits, null seed range and empty
interior, whole-plane translation by one, the unit-edge lower bound,
uniform pairwise words and vertex budgets, the obstruction at equality,
existence above it, translated copies of the graph, and depth-16 data.
The pair examples checked both lens memberships, Borel recovery, the
two coordinate formulas, the numerical error bound, distinct vertices
closer than $1/10000$ in the product metric, and a common word for
direction $-\zeta^3$ on both registers.

## Formal verification

The [umbrella](../../TDCSG/Walls.lean) imports `PlaneFoldLimits` and
`Transversal` publicly. The latter is a private import of the chart
module. The Lean 4.36.0 public build completed 9,388 jobs. The only
warnings were eight existing unused tactics in `CriticalRadius/Eight.lean`
and twelve in `CriticalRadius/Twelve.lean`. The project test suite was
last run at `2bd0547`. This check covered the public build, fresh Lean
examples, declaration audit and kernel replay.

| Modules | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Transversal`, `TransversalArea` | 3 | 0 | 0 | 0 | 0 |
| `PlaneFoldAddress` | 12 | 2 | 0 | 0 | 0 |
| `PlaneFoldChart` | 16 | 3 | 1 | 1 | 1 |
| `PlaneFold` | 14 | 1 | 0 | 0 | 0 |
| `PlanePair` | 16 | 4 | 0 | 0 | 0 |
| `PlaneFoldLimits` | 2 | 0 | 0 | 0 | 0 |
| Total | 63 | 10 | 1 | 1 | 1 |

All 76 public roots matched the `#print axioms` inventory and their
declaration kinds in the `leanexport` 3.1.0 stream. The closure contained
30,848 distinct theorem names, 8,896 definitions, 904 inductive types,
1,009 constructors and 906 recursors. Both checks gave exactly
`propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted the export in the empty default
kernel environment.

## Reproducing the replay

Use the [wall recipe](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration kinds and decoder](referee-report-walls-star.md#reproducing-the-replay),
removing the theorem-only filter. Select the seven modules as follows.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.Transversal, `TDCSG.Walls.TransversalArea, `TDCSG.Walls.PlanePair,
    `TDCSG.Walls.PlaneFold, `TDCSG.Walls.PlaneFoldAddress,
    `TDCSG.Walls.PlaneFoldChart, `TDCSG.Walls.PlaneFoldLimits].contains m
```
