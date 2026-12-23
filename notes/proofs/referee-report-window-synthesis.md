# Independent review of strict returns and fivefold observations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

I checked the Lean changes from `b8c8152` through `c382858`. I inspected
the definitions, hypotheses and proofs, rebuilt the changed modules
and tested the public import before comparing the
[synthesis](window-synthesis.md) with the seven specialist reviews.
I found no remaining discrepancy in the stated claims.
The [new controls](../../scripts/reviews/WindowSynthesisReview.lean) use the
actual motions, germs, orbits, charts and area overlap.

## What survives a return

A motion records two endpoints and the slope. Its inverse affine
map sends the target back to the source. Precomposition therefore
preserves the value and multiplies degree $k$ in the recentered
series by $u^{-k}$. The empty motion is included. At odd orders
a nonidentity slope fixing zero would force $n/2$ to be an algebraic
integer. Thus even at a large radius two paths from zero to the
same endpoint give identical transport.

For positive order only finitely many slopes occur. A slope excluded
from the limiting set has a neighborhood with no such transports.
Each recurring slope must preserve every coefficient by continuity.
Thus intersecting the finitely many exclusion neighborhoods gives
simultaneous exact equality. At an accumulation point a single local
representative must also take the source value on distinct nearby
endpoints. The identity theorem then gives a constant germ. At an
isolated source one only needs invariance under actual loops.
[General proof](../../TDCSG/Continuation/ReturnGermLimit.lean)

* At radius four, `simultaneous_tests` checks every monomial at zero.
  Degree five passes the fivefold coefficient test and fails the
  sevenfold one. Degree seven reverses the answers. Degree 35
  passes both, but neither family admits one analytic representative
  for it. Degree zero passes all tests. At radius one every power
  has a representative for order seven by `contact`.
* At radius two, `punctured_gap` gives one fixed positive discrepancy
  at nonzero endpoints arbitrarily close to zero for each degree
  outside the multiples of seven. In the other direction,
  [the seventh-power test](../../scripts/walls/WindowSynthesis.lean)
  has value error exactly $|y|^7$ against the source polynomial.
  On a convergent sequence with its limit this violates the
  little-$o$ condition in [Rainer and Schindl, §2.6](https://arxiv.org/pdf/1709.00932#page=6).
  Their real-coordinate condition applies to real and imaginary
  parts separately. Observing all endpoints through any one finite
  Taylor degree can still miss both distinctions by `finite_jets`.

I tested the [endpoint proof](../../scripts/continuation/StrictReturnEndpoint.lean)
separately before reading its explanation. At the rational certificate
radius $B=1.623576155884372$ I proved in Lean that the strict and closed
sevenfold orbits of zero coincide. The cost of a finite active word
from an algebraic integer is an algebraic integer. It cannot equal
$B$, so each word works at a smaller radius with unchanged slope.
Degree five still fails the coefficient test at $B$ and degree 35 still
passes it while failing the representative test.

The formula $C^k(1-u)$ alone gives zero when $u=1$. The proof of
`seven_punctured` composes two motions to obtain a nonzero endpoint
even then. In `seven_phases`, for each $ε>0$ one $1<t<B$ works for all
fourteen phases at every $r≥t$, allowing different lifts. I separately
checked both signs at $t$ with distances strictly between zero and
$ε$. A single $t$ for all accuracies would require a further argument.

## What the chart indices recover

The [fivefold test](../../TDCSG/Continuation/ReturnGermLimitFive.lean)
needs the observation radius above the first infinite-orbit radius
and both observations on infinite orbits. The motion radius must
strictly exceed both seed thresholds. The two radii can be in either
order. The erasure is common **after translation** and must leave
arbitrarily large disks of observations. A shared point restores
alignment in the label module. Equality of surviving bits restores the
full rows, recovering both the endpoint equation and the prescribed
slope. Conversely the global affine word can be replaced with an
active one between the thresholds and the motion radius.

* `tip_translation` determines the unique translation from chart zero
  of $5$ to chart zero of $-5$ at four, even if both marked sites are
  erased. It is the internal image of $(4,-1,-1,-1,-1)$, namely $+5$.
  `origin_mismatch` excludes **every** shift from chart zero to chart
  one of zero after any such erasure.
* `tip_threshold` checks the occupied pair in chart zero of $-5$.
  The corresponding slope-one motion to $5$ exists exactly above
  four. At four there is no strict first letter at $-5$. The physical
  displacement is ten, and the radius-four overlap has area zero.
  At each fixed radius above the first threshold a finite dictionary
  detects exceptional charts. Among infinite orbits only the orbit of
  $5$ fails to have all patches recur with bounded gaps at four.
  At larger radii the same pair has bounded gaps in every eligible
  chart. [Exceptional orbit checks](referee-report-exceptional-orbit.md)

## Transfers between observations

* **Summable readings.** Distinct translated sets are essential.
  Repeated sets only determine their total coefficient. The
  boundary jump supplies a finite convolution at one radius.
  Cancellation uses absolute summability. With all sites observed,
  $m$ nonzero terms at that radius and error at most $ε$, the bound
  is $2^m ε$. Under a common erasure with arbitrarily large holes,
  uniform recovery uses a mass bound and a cutoff strictly above
  criticality. A bounded crop plus finitely many physical samples
  can hide a unit coefficient. [Arc and row checks](referee-report-arc-rows.md)
* **Storage and recovery.** Summable products of counting amplitudes
  put the single-site scalar compression equations under that
  cancellation theorem. For every encoded qubit on distinct
  charts there is a site where exact recovery fails. In the area
  construction each specified copied bit is separately correctable.
  The sector alone is private. The receiver retains the dephased register.
  Classically observing the whole surviving row can identify a
  basis letter. A spatial tensor factorization and arbitrary
  trace-class reference states lie outside these results.
  [Receiver checks](referee-report-site-window.md)
* **Cost.** An $m$-outcome measurement in positive dimension $d$
  uses $md$ distinct above-critical sectors in the construction.
  The same code permits one menu per allowed erasure. The input
  isometry can depend on the measurement. Two measurements sharing
  it must admit a joint measurement, and that condition suffices
  in the product construction. For six specified translates parity
  always takes two adaptive or three fixed probes in the worst case.
  The swapped code at four and five instead gives a conclusive
  double hit with probability at least $1/328$ on letter one and
  zero on letter zero. Both can miss.
  [Readout checks](referee-report-window-readout.md)
* **Arithmetic.** The proof of `return_scale` uses an algebraic
  contraction $C$ with $0<|C|<1$ at radius two.
  [WindowScaleSum.reading](../../scripts/continuation/WindowScaleSum.lean)
  proves that selecting $k=5\cdot7^j$ in the strict
  endpoints $C^k(1-u)$ and dividing their norms by $|1-u|$
  gives a summable series with transcendental sum. Apply
  `Mahler.hasSum_weighted` to $X^5$ at $|C|$ and use the norm
  product and power rules. The scale index need not equal the
  number of letters. For rational polynomials vanishing at zero,
  common integer base $b\ge2$ and algebraic $0<x<1$, the chain
  matrix computes rational dimension modulo algebraic
  numbers. The stronger transcendence-degree equality uses
  [Nishioka, Theorem 2](https://www.jstage.jst.go.jp/article/tmj1949/48/1/48_1_51/_pdf/-char/ja#page=2)
  in a written argument. The substitution is $x\mapsto x^b$ and the
  linear part is the identity. The iterates are distinct and tend to
  zero. A nonzero column minor survives extension to the number field,
  and a nonzero chain total recurs in infinitely many degrees, ruling
  out a polynomial combination.
  [Scale and input checks](referee-report-scale-chain.md)
* **Coding and prices.** Exact execution of two mechanical words
  determines the real slope via their two translations. Finite
  prefixes at finitely many phases can agree for different slopes.
  At order seven the penalty $11|p-q|$ leaves strict slack in
  each price. Equality of the price infimum with the first radius
  needs one infinite critical seed with the prescribed approximate
  spin return at every enlargement. At the certificate radius
  the two exact signs describe phases, with multiple lifts possible.
  [Centre and spin checks](referee-report-rotation-centres.md)
* **Simultaneity.** The finite spin section theorem assumes full
  symmetric position reachability on at least two sites. It needs a
  proper even cycle and either an odd cycle or odd register size.
  The smooth forward-word density theorem uses centers zero and one,
  distinct initial points, a continuous left profile injective on
  positive radii, nonzero logistic scale and width and positive order.
  Access to an irrational turn away from its center is required
  from every point. This permits one word to approximate the
  whole target tuple. It gives no length bound.
  [Spin and sweep checks](referee-report-spin-sweep.md)

A useful next test is to find, at each enlargement of the first
sevenfold infinite-orbit radius, some infinite seed with a limiting
slope other than one. The seed can vary with the radius. The
[`moving_returns` criterion](../../scripts/reviews/ScaleChainReview.lean)
would give the first radius as the infimum of all-phase placement
radii for each irrational real slope between zero and one in the
seventh cyclotomic field. The strict returns at $B$ leave a gap
if the first radius lies below $B$.

## Verification

I rebuilt the 67 changed library files in a private directory using
local dependencies. All are reachable by public imports from `TDCSG`.
`lake build TDCSG` passed with existing unused-tactic warnings in
`CriticalRadius/Eight.lean` and `Twelve.lean`. `lake test` passed
4,654 checks. PILean checked all 16 animations without errors or
labels closer than three pixels.

I checked the inventories against the declarations, then looked up
all 427 [library roots](window-synthesis-roots.txt) through
`import TDCSG`. Lean's default kernel accepted my export of those roots
and separate exports of the nine germ and chart controls and
`WindowScaleSum.reading`. I independently ran all 26 scripts and
matched all 229 [script roots](window-synthesis-scripts.txt) to the
coordinator's exports, axiom reports and kernel acceptance logs.
For every listed theorem I checked that its exported record names a
proof value with a corresponding expression. The only axioms were
`propext`, `Classical.choice` and `Quot.sound`.

The [two plates](window-plates.md) regenerated byte for byte and both
rendered legibly. I independently enumerated the weight-zero labels
using integer arithmetic in $\mathbb Z[\sqrt5]$. The six crops hold
173, 177, 173, 178, 165 and 167 sites, with 118 in common and 228
in their union. The other two hold 298 and 441 sites. I checked every
plotted label and colour, all probe answers, the parity decisions and
the six interval bars. The largest coordinate error across the 1,772
drawn sites was below 0.05 pixel per axis. These are finite rendering
checks. The two-site probabilities use the full area measure.

I parsed all eleven role files, checked the ten routing directions
and tested local links and heading anchors in the changed Markdown.
`git diff --check` passed.

## Reproduction

Run from the repository root with the pinned toolchain and local
dependencies. The kernel checks below retain the named proof bodies.
The last step uses `rsvg-convert` to render the figures.

~~~sh
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
d=$(mktemp -d "$PWD/.lake/window-review.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
lib=notes/proofs/window-synthesis-roots.txt
scr=notes/proofs/window-synthesis-scripts.txt
awk 'BEGIN {print "import TDCSG"} {print "#check " $2; print "#print axioms " $2}' \
  "$lib" > "$d/Public.lean"
caffeinate -i lake env lean "$d/Public.lean"
caffeinate -i lake env leanexport TDCSG -- $(awk '{print $2}' "$lib") > "$d/Library.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/Library.ndjson"

for m in $(awk '!seen[$1]++ {print $1}' "$scr")
do
  caffeinate -i lake env lean -R scripts -o "$d/$m.olean" scripts/*/"$m.lean"
  awk -v m="$m" 'BEGIN {print "import " m} $1==m {print "#print axioms " $2}' \
    "$scr" > "$d/Check.lean"
  caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$1/Check.lean"' sh "$d"
  caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
    sh "$d" "$m" -- $(awk -v m="$m" '$1==m {print $2}' "$scr") > "$d/$m.ndjson"
  caffeinate -i lake env leanchecker --from-export "$d/$m.ndjson"
  rm "$d/$m.ndjson"
done
caffeinate -i lake env lean --run scripts/plates/WindowPlate.lean --check
for m in window-adaptive window-joint
do
  rsvg-convert -o "$d/$m.png" "notes/figures/physics/$m.svg"
done
~~~
