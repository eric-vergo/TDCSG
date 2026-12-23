# Independent review of registered rows, mask bounds and switching costs

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The three claims hold under the stated hypotheses. The
[downstream checks](../../scripts/reviews/CostReview.lean) use `import TDCSG`.
I inspected and recompiled all seven source files and ran independent
tests before comparing the author scripts and notes. The printed axiom
dependencies contain only `propext`, `Classical.choice` and `Quot.sound`.

## Registered rows

For [chart zero](adaptive-rows.md), a bit tests an internal address for
membership in the actual orbit sample. The seed varies throughout a
closed disk. The single-site construction allows for both seed and
projection errors. Closing the ordered centers into a cycle bounds each
site by two changes. This counts the entire installed list. The leaf
count bounds the reads on a path. At radius four the same 196 sites
support depth nine for 392 packets of radius $1/24711840$.

At the necklace radius, `replacement` erases any six addresses and
recovers eleven packets with six surviving sites and four reads. Five
fixed sites or three adaptive reads fail. In `outside_crop`, erasing any
prescribed closed ball forces every query outside it while preserving
both optima. Thus a bound on observation radius must account for the
erasure. One test would bound the crop in terms of the location of a
sufficiently large surviving ball. The separate 392-letter code with
multiple radii still needs its own adaptive analysis.

## Mask bounds

The [paired exchange](equal-walk.md) uses a common nonzero shift for
both maximizing sets, which may depend on the pair. The dominant tap
bound has sharp constant one, attained by the unit mass. For equal
moduli the six terms in the cubic identity cost $6\varepsilon/u$ for
positive common modulus $u$. Dividing by the number of surviving shifts
gives constants three with a midpoint and two otherwise.

In `residual` one choice of phases at $0,1,3$ works for every $K>0$.
The same finite signal has mass at most one, positive error bound
$\varepsilon$, $K\varepsilon<|c(0)|$ and $|c(0)|^3\le2\varepsilon$.
In `coincidence` all three translations coincide and a unit mass vanishes
from the readings. The quadratic question for distinct equal-modulus
taps remains open here.

## Switching centers

For the [opposite signs](switch-growth.md) at centers zero and one,
`tangent` evaluates the real derivative of the actual sixteen-letter
word at $p$ on the first basis vector. Its coordinates are $(5,3)$.
The cone estimate gives a distance factor $(3/2)^k/2$ after $8k$
letters on a pair chosen for that length. In `beats` sixteen blocks
outperform every pure run of at most 128 letters on the same arbitrarily
close pair. The pure factor is at most 289 using $\pi<4$.

For radial perturbations, the exit scale is independent of the input
distance $\delta$. The upper bound counts eight letters per block and
uses $2\rho/\delta$ inside the logarithm. The lower bound uses the
one-letter factor $1+\pi/2+1/4$ checked by `gain_value`. Separation
alone leaves the cost of steering to prescribed destinations unresolved.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for check in CostReview AdaptiveRow MaskEqual SwitchGrowth
do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true scripts/*/"$check.lean" || exit 1
done
```
