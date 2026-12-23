# Independent review of high passages and occupation

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [passage argument](smoothing-random-extremes.md) gives a mean-one
exponential limit and convergence of all positive moments for the first
high **level** hit on its clock. The corresponding maximum has a Gumbel
limit. I checked the physical radius conversion, the almost-sure
approximation of the whole cloud, the ordered spin reading and the
full segment of occupation limits. These are written results. The
[Lean module](../../TDCSG/Smoothing/RandomExtremes.lean) proves the
discounted identities for capped words and a conditional transform
limit. [Plate 16](../figures/physics/16-random-twist.svg) tests finite
words numerically.

## Hypotheses and drift

Start from a fixed point with independent letters of fixed probabilities
$p,q>0$, $p+q=1$. The maps are continuous and every forward orbit is
dense. Use centers $0,1$ and smooth exterior angular velocities in
**radians** as functions of squared distance, with the derivative bounds
of the [exterior construction](smoothing-random-twist.md), exact leading
exponential tails and the stated logarithmic derivative limits. Relabel
so $0<\alpha\le\beta$ and orient so $c_0>0$. Equal rates require
$c_1>0$. The faster field at unequal rates may turn either way. For
the squared-radius logistic of order $m\ge2$ and width $h>0$ the rate
is $1/h$ and the amplitude magnitude is $(2\pi/m)e^{R^2/h}$. The
[forward density theorem](../smoothing.md) applies. In particular these
are literal smooth letters. No disk test is applied to a step.

Writing $V=e^{-\alpha u}$, $t=|z|^2$, $s=|z-1|^2$, I obtain
$w=-V_t=p\omega_0+q\omega_1(1-\cos\theta/\sqrt t)$ at fixed angle.
Thus $\rho w=\alpha V$ for $\rho=t_u$. The mean field preserves
$u$ and $Xu=-(q/p)Yu$. The second-order radial variance coefficient
is $(p(Xu)^2+q(Yu)^2)/2=q(Yu)^2/(2p)$. For the actual time-one maps
one also needs the drift correction. In the guide's pullback order
the mixed term is $-qYXF/2$, giving $qY((Yu)F')/(2p)$ together with
$qY^2F/2$. The higher $X$ terms cancel through degree $K+1$ when
$K\alpha\ge\beta$, so the remaining bound
$O_*(e^{-((K+1)\alpha-\beta)u})$ suffices even for widely separated
rates. Integrating the divergence against $\rho$ gives $(DF')'$.
The periodic angular correction leaves $(DF')'/M$ up to the stated
error. Both $D$ and $M$ use twice the ordinary area element.

The exact tails imply $u_t\to1$ and $u_{tt}\to0$. In the unequal case
the faster tail divided by the slow one tends uniformly to zero. In
the equal case the sum is positive and its two logarithmic derivatives
at fixed angle tend to the same value. Off the zeros of $\sin\theta$
the logarithmic derivative in $u$ of $|Yu/\sin\theta|$ is
$$
 \frac{\rho}{2t}
 +\rho s_t\frac{\omega_1'(s)}{\omega_1(s)}
 +\rho\frac{\omega_0'(t)}{\omega_0(t)}+\alpha .
$$
This tends uniformly to $-\beta$ and the quotient extends across the
zeros. Since $(\log\rho)'\to0$, integration gives $D'/D\to-2\beta$.
Consequently $B=1/D$ is eventually increasing and
$\int^b v B(v)\,dv\sim bB(b)/(2\beta)$. The corrected positive-part
test $f$ for $g=u$ has that leading value and bounded nonnegative
drift tending to $1/(2\pi)$.

## The stopped identity and the limiting law

Minimality supplies a uniformly bounded menu of words reaching the
positive drift region from the remaining compact. A block must include
the drift evaluation **after** reaching that region. With this convention
its expected gain is bounded below everywhere. The first sampled block
hit bounds the unrestricted hitting time from above. The fixed-length
overshoot tends to zero uniformly, so the stopped test is bounded by a
constant times $T=\pi b B(b)/\beta$, uniformly over sublevel starts.
This gives a uniform $O(T)$ mean. Restarting after twice that bound
gives the geometric tail needed for positive moments. At the true
one-letter hit the normalized test $F=2\pi f/T$ tends uniformly to one.

For the Lean bridge take discount $d=e^{-s_0/T}$ for $s_0>0$, target
$\{u\ge b\}$ and deadline $N=\lceil T^2\rceil$. Write $L$ for the
discounted terminal mean of one, $H$ for that of $F$, and $O$ for
discounted occupation strictly before the hit or deadline. I checked
the factor and sign of every term of `discountedPassage_residual`.
$$
 [1+T(1-d)]L-1
 =T(1-d)\left(F(z)+O(d(P-I)F-1/T)-(1-d)O(F)-(H-L)\right).
$$
The geometric sum is valid even at $d=1$. The residual needs $T\ne0$.
The algebra holds for arbitrary real weights and discounts. The
probability interpretation uses the weights and discount above.

1. $F(z)\to0$ for the fixed start. The terminal discrepancy $H-L$
   tends to zero by the overshoot estimate and the $O(d^N)$ contribution
   when the deadline is reached first.
2. In the drift term the error from $d$ in its constant part is at
   most $1/T$. Through $CT$ steps the expected number of visits to
   any fixed compact is $o(T)$. The remaining drift error outside a
   large compact is uniformly arbitrarily small in units of $1/T$.
   The discounted tail is $O(e^{-s_0 C})$.
3. The normalized test is bounded before hitting. Below $b-H_0$ it
   is $O(e^{-\beta H_0})$ by eventual growth of $B$. The expected
   visits to the remaining fixed-width band through $CT$ steps are
   $O_{C,H_0}(T/\log T)$ by the uniform band estimate. These bounds
   make $(1-d)O(F)$ vanish, taking $b$ large before $C,H_0$.

Thus $T(1-d)\to s_0$ gives $L\to1/(1+s_0)$, precisely the conditional
limit in `tendsto_discountedMean_one_of_passage`. The deadline changes
the unrestricted transform by at most $d^N$. Verifying these estimates
on actual random paths, using Laplace uniqueness and obtaining the
moments are written steps. The strict maximum event is exactly survival
through step $n$, including the initial state. The shift $x/(2\beta)$
multiplies the clock asymptotically by $e^x$. Squeezing by neighboring
shifts handles equality and gives $\exp(-e^{-x})$.

## Angles, lengths and spin

For distinct rates, $t=u+a+o(1)$ uniformly. In $D$ the angular weight
is $\sin^2\theta\,e^{k\cos\theta}$ with $k=4\beta\sqrt{u+a}$.
The rescaling at zero gives $\sqrt{2\pi}e^k/k^{3/2}$, so the factor
$t$ leaves $u^{1/4}$. At equality the transition between the two tails
controls the integral. The two half circles supply the full factor
$\sqrt u$ in the change to $y=t-s$. For the fast-center fraction $w_1$,
the remaining integral is
$\beta^{-1}\int_0^1 w_1(1-w_1)\,dw_1=1/(6\beta)$. This gives
$D\sim\beta\sqrt u\,e^{-2\beta u}/(3pq)$.

To check the physical clock, first set separation to one. Substitute
$b=r^2-a$ at distinct rates and $b=(r-1)^2-a_1$ at equality.
The slow amplitude cancels in the first case and
$e^{-2\beta a_1}=(\beta/(qc_1))^2$ in the second. For separation
$d$ use $r/d$ and $\beta d^2$ in those formulas. With physical
$h=r-d$ the common factor $pe^{2\beta h^2}/(q c_1^2)$ multiplies
$2\sqrt{2\pi\beta/d}\,h^{3/2}$ and $3\pi h/d$, respectively.
This identifies an amplitude magnitude from a law at known parameters.

At equal rates it matters that a path actually reaches the preferred
ray. Stop the unwrapped angle and level in a unit collar about $b$.
Over $\lceil C e^{\alpha b}\rceil$ steps the radial drift sum and the
quadratic variations of both martingales are $O_*(e^{-\alpha b})$.
On the good event the mean angular advance is $C\alpha+o(1)$.
A sufficiently large $C$ completes a turn with negligible overshoot
in $o(T)$ letters. The mesh times any fixed polynomial in $b$ vanishes,
so sampling the ray suffices at squared-radius precision.

For integer levels the failure probabilities at tolerance $1/b$ are
summable. The upper drift bound gives early-hit probability
$O_z((1+t)/T)$ by time $t$. Together with the mean bound it puts the
passage time between $T/b^2$ and $b^2T$ eventually almost surely.
The resulting $O(\log b)$ level margin costs $o(1)$ in length. Complete
turns through the lower levels, gaps $O(1/\sqrt b)$ between adjacent
contours and recurrent visits to a compact net give the **filled**
cloud. When the rates differ $\sqrt{b_n}=R_n+1+o(1)$ in unit
separation. At equality the union of two radius-$\sqrt{b_n}$ disks
is within $O(1/\sqrt{b_n})$ of its convex hull. Subtracting the exact
leading support $R_n$ therefore recovers a disk in the first case
and a segment in the second. The disk forgets the direction to the
faster center.

On the completed turn the instantaneous polar speed about zero for
the second field differs from its letter speed by at most
$|\omega_1|/\sqrt t$. The uniform bound $|\omega_1|=O(e^{-\alpha b})$
uses positivity at equality and faster decay otherwise. Summing costs
$O(1/\sqrt b)$. The signed half-angle phase tends to $-1$ while the
endpoints approach each other. This conclusion uses the ordered path
and does not assert an exact closed word.

## Occupation on a single path

For $R=\log n/(2\beta)$ the scaled level is $u/R$ and the spatial
coordinate is $Z/\sqrt R$. The maximum law gives almost-sure tightness
on a fixed compact and radial support in $[0,1]$ in the limit. For
$g=R\phi(u/R)$ with $\phi(0)=0$ and support below $1-\delta$, the
test is $o(n)$ and the martingale increments are bounded by
$n^{(1-\delta)/2+o(1)}$. The probability of a deviation of size
$\varepsilon n$ is at most $2\exp(-c_\varepsilon n^{\delta+o(1)})$.
Compact occupation tends to zero almost surely. Telescoping therefore
annihilates $\phi'$ in each radial limit. Primitives of smooth
zero-integral tests force constant density in the interior, and a test
with $\phi'(0)\ne0$ removes the possible origin atom. At the other end
an atom is still allowed.

Angular tests can include that endpoint. With support in a compact
subinterval of $(0,3/2)$ the angular primitive is at most
$n^{3\alpha/(4\beta)+o(1)}=o(n)$. Its change in a step is only
$n^{o(1)}$ because the derivatives are multiplied by the small field
coefficients. This stronger increment bound makes the angular
deviations summable. Separability and uniform approximation give a
common probability-one event. Under $r=\sqrt v$ the uniform law in $v$
has radial density $2r$, which gives uniform disk area with the uniform
angle. The remaining mass has uniform rim distribution. Convergence
in probability to disk area supplies an almost-sure subsequence by
choosing a deterministic sequence of summable error probabilities.
Existence of the rim endpoint requires a second argument.

### Successful excursions

Fix the low set $K$ so the negative-drift test applies outside it.
One can choose the starting compact annulus $A$ with nonempty
interior and the clipped submartingale at least one on $A$. Before
either boundary is hit, expected time to one of them is finite for
fixed upper level by the strictly negative drift on the intermediate
compact collar. The two tests from $g=1\pm e^{-\alpha u/2}$ are
asymptotic to $B(u)/(2\beta)$, uniformly in angle. Stopped comparison
gives a lower success probability $c/B(b)$ from $A$ and an upper
bound $C B(u)/B(b)$ from pre-stop states. The negative-drift test
can be made nonnegative by adding a constant, avoiding any need to
clip a supermartingale from below.

For starts on a fixed compact the expected visits to a unit band
before entering $K$ are uniformly bounded. In the
[return-band argument](smoothing-random-twist.md#truncated-mean-of-the-first-return)
the starting term and terminal collar are uniformly bounded, and
the expected sum of $e^{-\alpha u/2}$ before entry is bounded by the
initial supermartingale divided by its drift coefficient. This
dominates the correction errors. Summing over bands below
$(1+\varepsilon)R$ and bounding the excess by $n$ times a crossing
probability gives $O(\log(2+n))$ for the truncated entrance mean.
For the two-boundary approach of length $\sigma$ and success event
$E_b$, condition at each time $j<\sigma$. The same band bound gives
$$
 \mathbb E[\sigma\mathbf 1_{E_b}]
 \le C\sum_{k\le b} B(k)/B(b)=O(1)
$$
over bands above $K$. Eventual geometric growth bounds this sum.
Consequently the success probability **within** $C_0B(b)$ letters
is at least $c'/B(b)$ for a large fixed $C_0$.

### Staying near the rim

For the localized input $g=D(u)B(b)h_0'(u-b)$, the drift construction
requires polynomial bounds uniform in $b$ on all needed derivatives.
Each fixed $u$-derivative of $\rho$ and $Yu/\sin\theta$ is bounded by
a polynomial times the absolute value of its respective undifferentiated
factor. This follows by differentiating the product formula above,
using $|\omega_i^{(j)}|\le C_j|\omega_i|$ in the exterior,
$V=e^{-\alpha u}$ and the polynomial coordinate bounds.
Thus $|D^{(j)}|\le C_j(1+u)^{m_j}D$. On any fixed collar around $b$,
$D(u)B(b)$ stays between positive constants. This proves the required
uniform bounds for the localized family.

For $h_0=1-x^2+C(1-x^2)^2$ the two root values of
$h_0''-2\beta h_0'$ are $-2+8C\pm4\beta$. Take $C$ large and
extend negatively just beyond the roots before cutting off away
from the band. Near both roots the corrected drift is strictly
positive. Elsewhere on its positive region the test is at least
$c B(b)$ and the drift is bounded below. One-step moves from that
region cannot skip the negative collar. For the killed kernel $Q$
and clipped test $H\ge0$ this gives $QH\ge(1-C'/B(b))H$ throughout.
Since $H/\sup H$ at first arrival is bounded away from zero, iterating
gives a positive lower probability of survival for $D_0 B(b)$ steps
for each fixed $D_0$. Uniformity in $D_0$ is unnecessary.

### Repeating the trials

Choose the steering words to reach the interior of $A$ with a common
length bound $l$. The next trial begins at the first visit to $K$ at
least $l$ steps later. At that time the previous success or failure
is known, since after steering any return before completion defeats
the approach or stay. The conditional truncated gap estimate applies
on the compact set of $l$-step images. For a trial at time $t\ge3$
the expected increment of $\log\log t$ is $O(1/t)$, using the truncated
mean up to $t$ and integrating $O(\log x/x)$ against
$1/((t+x)\log(t+x))$ above $t$. On the event of a finite sum of these
conditional means the nonnegative increments have finite sum almost
surely, by stopping before each integer compensator threshold. Since
trial times diverge, $\sum_j 1/t_j=\infty$ almost surely.

With $B(b)=t_j$ the conditional chance of a successful trial is at
least $c_{D_0}/t_j$. Conditional Borel–Cantelli applies without
independence between trials. Let the positive integer $D_0$ increase
along a diagonal subsequence of late successes. The stay then supplies
a fraction approaching one, at relative squared radius approaching
one. Angular uniformity gives the rim endpoint. Consecutive empirical
radial second moments differ by $o(1)$ and the two endpoint moments are
$1/2$ and $1$. Every intermediate value is therefore attained along a
subsequence and determines its mixture uniquely.

## Numerical replication

I used a separate implementation with 64-bit unsigned wraparound.
The initial state is $(i+1)\cdot11400714819323198485+6174517289280456$
modulo $2^{64}$. All 256 seeds are nonzero. Apply the three xor shifts
right 12, left 25, right 27, and inspect the high bit **after**
multiplying by $2685821657736338717$. The next state retains the
unmultiplied shifted value. Bit zero chooses center zero. Trial zero starts with the
40 bits `0010111100011111100100101100011101101100`.
Both systems share the words. Even indices start at $(0.41,0.36)$,
odd at $(-0.84,0.72)$. Each turn is counterclockwise with the velocity
evaluated at the pre-letter squared distance from its own center.

For the independent potential I used the two squared distances directly
and `log1p` for each logistic tail. I bisected in radius, integrated
over a half circle using symmetry, and compared 240 Simpson subintervals
and 87 angular midpoints with the stored integral on 128 by 96 nodes.
The largest relative difference was below $0.000073$. In the script
the two extreme-angle bracket checks suffice by monotonicity for
$t>1$. Enclosed area in the doubled convention has derivative $M$.
Thus the finite integral, endpoint clock and fully asymptotic formula
agree to leading order at infinity. They differ substantially here.

The following independent counts use 256 paths in each system. The
three survival columns compare the first hit with the specified
multiples of the finite integral. Censored paths contribute the
deadline to the mean. The marker itself is one larger.

| Rates | Level | Half | One | Two | Censored | Capped mean |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Equal | 6 | 159 | 99 | 42 | 0 | 14,762.19 |
| Equal | 7 | 151 | 105 | 35 | 0 | 39,377.59 |
| Equal | 8 | 165 | 97 | 40 | 5 | 117,984.66 |
| Unequal | 6 | 162 | 99 | 35 | 0 | 12,625.07 |
| Unequal | 7 | 158 | 89 | 34 | 0 | 37,717.37 |
| Unequal | 8 | 152 | 99 | 35 | 3 | 104,948.68 |

The deadlines are 449,106 and 430,102. All 1,536 individual crossing
records including censor markers agree with the native Lean simulation.
The strict maximum counts at shifts $-1,0,1$ are $20,105,188$ and
$33,89,149$ using horizons 39,611 and 36,637. Equality with the
one-unit survival counts at the middle shift follows from rounding
the horizon down and retaining the strict maximum convention.

I checked the [script](../../scripts/smoothing/RandomExtremes.lean) with the
[native flags](../figures/physics/README.md#reproduce-and-inspect)
on arm64 macOS. The SVG matched byte for byte. At native size
$1400\times776$ in `rsvg-convert` the chronology, contour, proof
and table were legible. All 1,366 plotted positions agreed with the
separate replay to within 0.01 pixel per coordinate and all colors
matched the corresponding time thirds. The display takes leading
decimal digits, so $99/256$ appears as $0.386$.

On this platform a native build allowing a combined sine and cosine
call changes the last bit of the ordinate at step 115 on the first
equal-rate word. The random state is identical. The one-unit counts
then become $103,85,94$ and $97,104,104$. This sensitivity precludes
reading the sample as exact motion or expecting portable bitwise
agreement. The finite batches do not establish any of the limit laws.

## A test beyond the simulated levels

The finite-width calibration question suggests checking the flux without
simulating exponentially many letters. I separately computed
$D(u)/D_{\mathrm{lead}}(u)$ with the plate parameters, where the
denominator is the [explicit leading term](smoothing-random-extremes.md#the-explicit-constants).
For unequal rates I also retained $u+a$ in place of $u$ **only** in
$u^{1/4}\exp(4\beta\sqrt u)$, as suggested by the angular integral.
Here $a=2\log(2\pi/3)+2.25$. These are numerical ratios.

| Level | Equal | Unequal | Unequal with the shift retained |
| ---: | ---: | ---: | ---: |
| 8 | 1.18640 | 0.23282 | 0.03537 |
| 32 | 1.05265 | 1.11208 | 0.41364 |
| 64 | 1.02677 | 1.96693 | 0.97347 |
| 256 | 1.00678 | 1.41067 | 0.99219 |

For reproduction, use the script's velocity and tail formulas with
`log1p`. At each midpoint $\theta=(j+1/2)\pi/N$ use 53 bisections
in radius on $[1,50]$ to solve $V=e^{-u/2}$. Average
$\rho q(Yu)^2/(2p)$ over the half circle and multiply by $2\pi$.
The displayed digits agreed at $N=2048,4096$. This is a refinement
check, without a certified rounding bound.

The unequal-rate ratio crosses one and moves farther away before
returning toward it. Retaining the shift helps at 64 and 256 but fails
badly at the lowest levels. A further experiment could
hold $(\beta-\alpha)\sqrt u$ fixed and plot the angular flux alongside
the tail ratio on the fast-center ray. This tests when replacing both
tails by the slow potential in the coordinate change loses accuracy.
For boundary recovery the directional information lost by the
unequal-rate limiting disk remains a separate obstacle.

## Public imports and kernel checks

Lean 4.36.0 built `TDCSG`, the 23 modules ending in `Examples` and
[RandomExtremesCheck](../../TDCSG/Smoothing/RandomExtremesCheck.lean)
in 10,812 jobs. The build replayed 20 unused-tactic warnings in
`CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.
`lake test` passed all 4,654 orbit checks and ran all 16 animations
with no engine errors and no label gaps below three pixels.
The [earlier finite-word checks](../../scripts/smoothing/RandomTwist.lean)
passed. The complete interpreted `--check` matched both the stored
SVG and the full native standard output.

Eight fresh checks through each of `TDCSG.Smoothing` and `TDCSG`
tested a biased two-letter walk, the initial hit, a zero deadline,
zero occupation from inside the target, the geometric identity and
a concrete instance of the four-error limit. For instance, start
at zero, step by one or two with probabilities $1/3,2/3$, target
$[2,\infty)$, discount by $1/2$ and stop by step two. The discounted
terminal means of one and the position are $5/12$ and $8/9$. The
discounted occupation of one before stopping is $7/6$.

Both imports exposed the same 14 public roots, 11 theorems and
three definitions including generated declarations. Their `#check`
and `#print axioms` results agreed with the 39,524,767-byte export.
The default Lean kernel accepted the dependency closure from an empty
environment. It contained 6,108 theorem names, 2,868 definitions,
408 inductives, 467 constructors and 410 recursors. The only axioms
were `propext`, `Classical.choice` and `Quot.sound`. Use the
[replay recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this defining-module selector.

```lean
  let selected (m : Name) := m == `TDCSG.Smoothing.RandomExtremes
```
