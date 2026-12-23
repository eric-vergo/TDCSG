# Independent review of slow resonance and active triples

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Both results passed independent review. At orders three and six the
smooth flag has a sharp distinguishing length of $8t+7$ at resonance.
An arbitrarily small slowdown can make that length ambiguous. At the
first infinite-orbit radius an injective frame ray supplies limiting
triples of actual disk tests. One registered support gives a conditional
algebraicity criterion, and long matching active itineraries constrain
the starting sites. [Slow resonance](smoothing-slow-resonance.md) ·
[Active triples](critical-active-triples.md)

## Slow resonance

I checked the common logistic width, the independent phases and the
closed comparison in `logistic`. The lower bound for `ambiguity_iff`
uses $2(t+1)$ disagreements on $8(t+1)$ ticks and discards one tick.
The upper bound uses the actual four/eight pair and the exact criterion
for two substitution balls to intersect. At $t=3$ the exact minima
at 31 ticks are 6, 7 and 7 for drifts $-1/100$, $0$ and $1/100$.
The tilted witness has six disagreements and minimum phase clearances
$1/6400$ and $9/6400$ turns for the short and long records. The fresh
client also checked a collision at $t=5$. [Discrimination](../../TDCSG/Smoothing/SlowResonance.lean)

Dividing the `crossover` error by $8N$ gives $|d|+1/N$ for $N>0$.
At aperture $w=9/25$ the normalized limiting curve is flat through drift
$3/25$, then rises to $9/25$ at drift one. Finite windows retain the
sign of the drift. The script's 53 minima agreed with a separate
enumeration of boundary phases and cell midpoints using exact bit
masks. The clearance table uses a rational Taylor calculation. The
Mathlib bounds `Real.pi_gt_d20` and `Real.pi_lt_d20` give squared
distance error below $2.5\cdot10^{-13}$ and squared threshold error
below $4.1\cdot10^{-11}$ for the printed rows. The witness script
also pins both resonant rows used in the figure. I regenerated the
plate in a separate directory, compared the SVG byte for byte and
inspected an offline render. Its legend includes the observation
at zero drift. [Moving windows](../../TDCSG/Smoothing/SlowResonanceWindow.lean) ·
[Replay](../../scripts/smoothing/SlowResonance.lean) ·
[Plate](../figures/smoothing/slow-resonance.svg)

## Active triples

The ray existence proof starts at the identity with two possible
forward turns at each frame. The finite-block proof rebases at the
actual starting frame and retains $k+2$ distinct frames. Injectivity
allows repeated physical sites. I checked the planar support argument
and the squared displacement coefficient against the script's padded
antipodes, which attain equality. The client also extracted a limit
from windows starting at $(k+1)^2$ for $(14,9)$, and recovered an
initial physical position from an infinite match of active disk
choices. [Ray existence and rebasing](../../TDCSG/CriticalRadius/MixedFrameGapRay.lean) ·
[Window supports](../../TDCSG/CriticalRadius/ActiveTriple.lean) ·
[Itineraries](../../TDCSG/CriticalRadius/ActiveTripleItinerary.lean)

`Along.field` requires one registered full-rim support in a compact
state, a fit at the first radius for every tuple of that state and the
finite discount hypotheses. The other tuples may choose their own
centers. The field conclusion remains conditional at $(7,7)$ and
$(7,14)$. At $(182,189)$ the client extracted a sevenfold supporting
limit and excluded every isometric copy from a state fitting at the
target radius. The obstruction uses the strict comparison
$1+20000/180^2<1.621<F_{7,7}$, so also applies when the sevenfold
turns remain available in the larger orders. [Field criterion](../../TDCSG/CriticalRadius/ActiveTripleField.lean) ·
[Sevenfold obstruction](../../TDCSG/CriticalRadius/ActiveTripleSeven.lean)

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/smoothing/SlowResonance.lean --check
caffeinate -i lake env lean scripts/critical-radius/ActiveTriple.lean
```

The library and all 23 example modules built in 11,954 jobs. Twenty
existing unused-tactic warnings came from the eightfold and twelvefold
critical-radius files. All 4,654 self-tests passed. The engine checked
16 animations with zero errors and zero label gaps below three pixels.
Fresh clients compiled through the direct imports, both topic imports
(`TDCSG.Smoothing` and `TDCSG.Supercritical`) and the umbrella.

Use the [empty-environment recipe](referee-report-tetrahedron.md#verification-and-replay)
with defining module names beginning `TDCSG.Smoothing.SlowResonance`
or `TDCSG.CriticalRadius.ActiveTriple`. The 85 public roots comprised
62 theorems and 23 definitions. Each passed `#check` and
`#print axioms`, and matched its export name and kind. Lean 4.36.0's
default kernel accepted the 431,563,912-byte export from an empty
environment. The only axioms were `propext`, `Classical.choice`
and `Quot.sound`. I found no proof placeholders, native decision
shortcuts or new axioms in the new modules or scripts.

All eleven role files parsed. I checked 508 local references and
compared the portable goal byte for byte.
