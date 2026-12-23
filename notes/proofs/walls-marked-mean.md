# Reading an isospectral law with the second disk

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Abstract.** Put two disks of common radius $R$ at $-1,1$. For every
$R>1$ and order $N\ge3$ there is a strict circular orbit of the left turn
on which two right-disk flags from the same draw isolate a designated
site. At $R\ne2$ one flag suffices. This distinguishes all unit
relabelings of a particular isospectral family with probability gap
at least $N^{-3}$, including opposite orientations. A separate one-flag
design works at every radius for another choice of the interpolation
time. For arbitrary laws, translating one flag of width $k$ works
exactly when $\gcd(k,N)=1$. The shortest formula for one mass and the
sharp amplification of errors both involve the least absolute inverse
of $k$ modulo $N$.

## 1. Experiment and conventions

Use the [interior generators](../../TDCSG/Basic.lean). The left
generator rotates clockwise by $2\pi/N$ on its closed disk. The right
disk supplies the yes/no test $|z-1|\le R$. We read it without turning.
Equivalently, one may turn and immediately undo that turn, keeping only
the first bit, as in the [returning scan](walls-scan.md). We avoid both
rims. An observation here is the probability of a specified event under
repeated preparations. One Bernoulli outcome cannot convey that number.

Write $x\in\mathbb Z/N$ for the **clockwise** coordinate. Choose a
placement $z_x$ such that the left generator sends $z_x$ to $z_{x+1}$.
Let a flag mean inside at $R\le2$, outside at $R>2$. In the first
experiment the flagged coordinates are $0,\ldots,k-1$ with
$1\le k\le N/2$. In a separate counterclockwise labeling the marked
site is label 1. With a unit multiplier $a$, a source of law $p$ puts
its draw $j$ at $x=1-aj$. This specifies the source. The only
intervening command in the joint test is a power of the left generator.

**Theorem 1 (a physical site test).** For $R>1$, $N\ge3$, one such
placement exists, with $k=1$ if $R\ne2$. Flag at the start and after
$k-1$ clockwise turns. Both flags hold exactly at initial coordinate
zero. The probability is $p_{a^{-1}}$. A prefix of $-y\bmod N$ turns
instead isolates initial coordinate $y$, for any law on the physical
sites. At $R\le1$ no orbit strictly inside the left disk can hit the
right disk.

**Proof.** Put $u=\pi/N$, $\alpha=(k-1)u$ and
$$
 z_x=-1+v e^{i(\alpha-2xu)},\qquad 0<|v|<R.
$$
The sites are distinct. Every prefix stays strictly in the left disk.
The squared distance to 1 is $D(v,c)=v^2+4-4vc$ for
$c=\cos(2xu-\alpha)$. Inside the first $k$ coordinates
$c\ge\cos\alpha$. Elsewhere $c\le\cos((k+1)u)$, by folding the
angle at $\pi$. Take $v>0$ for $R\le2$ and $v<0$ for $R>2$.
Then $v(R^2-D(v,c))$ increases with $c$ and the desired flag is
positive score away from ties.

For $R\ne2$ set $k=1$, $d=2-R$. At $v=d$ the score at $c=1$
is zero and all others are strictly negative. Since $0<|d|<R$, take
$v=d(1+s)$ for sufficiently small $s>0$. The first score becomes
$d^2(1+s)s(2+R-v)>0$. Strict negativity persists elsewhere.

For $R=2$ any $\lfloor N/3\rfloor\le k\le\lfloor N/2\rfloor$
works. Choose
$$
 \max(0,\cos((k+1)u))<v/4<\min(1/2,\cos((k-1)u)).
$$
The interval is open and nonempty since $(k+1)u>\pi/3$,
$(k-1)u<\pi/2$ and the cosines are strictly ordered.
The right-disk test is $c>v/4$. Conversely, on any noncentral
strict circle of radius $\rho<2$ about the left centre, the inside
arc has length $L=N\arccos(\rho/4)/\pi$ measured in site spacings.
This ranges over $(N/3,N/2)$. With arbitrary phase and no ties the
possible counts are $\lfloor L\rfloor,\lceil L\rceil$, including a
single count for integral $L$. Thus the shorter widths above exhaust
the possibilities, allowing complement. A desired inside count $w$
can be centred by choosing $|L-w|<1$ in that open range.

Finally, once $0\le x<k$, adding $k-1$ cannot wrap around because
$2k\le N$. The second flag therefore requires $x=0$. The prefix
claim follows by translation. At $R\le1$ the triangle inequality
excludes every point strictly inside the first disk from the second.
$\square$

## 2. The probability gap and the spectral ambiguity

Write $\zeta=e^{2\pi i/N}$, $0<t<1$, $0<\epsilon<1/(N-1)$.
Prescribe positive-exponent Fourier coefficients
$$
 F_0=1,\qquad F_h=\epsilon e^{i\pi t(1-2h/N)}\quad(1\le h<N).
$$
Inverting gives a real, strictly positive normalized law. Conjugate
pairing includes the even middle mode. Each nonconstant summand has
modulus $\epsilon/N$. Summing the geometric progression with ratio
$e^{-2\pi i(j+t)/N}$ gives
$$
 p_j=\frac{1-\epsilon\cos(\pi t)+
   \epsilon\sin(\pi t)\cot((j+t)\pi/N)}N,\qquad 0\le j<N.
$$
This definition needs no spin representation at even order. The
parameter $t$ selects preparation weights, with no fractional turn
in the physical command.

**Why these laws are ambiguous.** Put $H_{rs}=F_{r-s}$ with indices
reduced modulo $N$, $b=e^{-2\pi i t/N}$, $c=\epsilon e^{i\pi t}$.
Conjugating by $\operatorname{diag}(b^r)$, with its inverse on the
left, gives diagonal 1, constant $c$ below the diagonal and constant
$\bar c$ above, since $cb^N=\bar c$. Thus principal minors depend
only on size. Multiplying site labels by $a$ replaces $F_h$ by
$F_{ah}$ and simultaneously permutes rows and columns of $H$.
Every corresponding principal minor agrees. This property survives
multiplication on both sides by $\sqrt D$ for any fixed nonnegative
diagonal $D$, since the minor on $S$ picks up $\prod_{r\in S}D_{rr}$.
Summing minors proves equality of characteristic polynomials. In the
coherent-state model, grouping the number basis by degree modulo $N$
gives precisely this matrix on the occupied span with
$D_{rr}=e^{-\lambda}\sum_{m\equiv r\pmod N}\lambda^m/m!$ at
intensity $\lambda>0$. Translation of the circle centre and a common
phase are unitary changes of frame. At zero all states coincide.

At $t=1/2$ an alternative convention uses $F_h=i\epsilon e^{i\pi h/N}$
for $h\ne0$. This is the same law shifted by one site, since the
ratio is $\zeta^h$. The test then reads $p_{a^{-1}-1}$ in the original
array. This distinction matters for the identity of the measured site.
The same gap works. At orders with a unit other than $\pm1$, distinct
weights imply that some ambiguous pairs are inequivalent even under
dihedral symmetry. At orders $3,4,6$ the orientation distinction remains.

**Theorem 2 (resolution).** For $j\ne l$,
$$
 |p_j-p_l|=
 \frac{\epsilon\sin(\pi t)|\sin((l-j)u)|}
 {N\sin((j+t)u)\sin((l+t)u)}
 \ \ge\ \frac{\epsilon\sin(\pi t)\sin u}{N}.
$$
Indeed subtract the cotangents. Each denominator sine belongs to
$(0,1]$, and the numerator sine in absolute value is at least $\sin u$.
At $t=1/2$, $\epsilon=1/(2N)$, Jordan's inequality gives
$\sin u\ge2/N$. Theorem 1 therefore distinguishes every two units
by at least $N^{-3}$. For odd primes the sites $(N-1)/2,(N+1)/2$
are units with exact gap $\epsilon\tan u/N$ at this time. Thus the
order in $N$ is sharp for this one-site experiment.

For the [explicit pentagon pair](physics-blind-spectrum.md), the
displayed tangent law has weights $p^{\rm half}_{2-j}$ in our labels,
since $\cot((5/2-j)\pi/5)=\tan(j\pi/5)$. At label 1 the original
and doubled laws give a difference
$(\sqrt{5-2\sqrt5}+\sqrt{5+2\sqrt5})/50$. This uses the site
arrays directly and is independent of the Fourier sign convention.

An error strictly less than half the gap identifies the unit by nearest
probability. For $m$ independent draws the empirical mean has variance
at most $1/(4m)$, so Chebyshev gives error probability at most $N^6/m$.
Exact placement is assumed. A deterministic approximation of denominator
$B>2N^3$ follows by taking floors of $Bp_j$ and distributing the remaining
counts to the largest fractional parts. Each mass changes by less than
$1/B$. These visits can be selected along the strict circle by skipping
unwanted visits. Spectral equality need not persist after rounding.

## 3. A single membership probability at every radius

Theorem 1 already uses one flag off radius two. At radius two, trying
to isolate one site fails as soon as $N\ge6$. Two other designs use
one flag there. They assume one known starting phase and a choice of
source weights.

**Exact separation at $t=1/N$.** In fact any two distinct equal-size
subsets have different masses. Let $f$ be the difference of indicators.
The constant coefficient cancels. Equality would imply
$$
 \sum_{h=1}^{N-1}b^h\sum_j f_j\zeta^{-jh}=0,
 \qquad b=e^{-2\pi i/N^2}.
$$
The cyclotomic degree formula gives
$[\mathbb Q(b):\mathbb Q(\zeta)]=\varphi(N^2)/\varphi(N)=N$,
since $b^N=\zeta^{-1}$.
See [Conrad, Cyclotomic extensions, Theorem 2.5](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf).
Thus all coefficients vanish and Fourier inversion forces $f=0$.

Choose the singleton or omitted singleton at 1. For a width
$2\le k\le N-2$ choose the counterclockwise interval $I=[0,k-1]$.
The loss in overlap under a shift $0\le d<N$ is
$\min(d,N-d,k,N-k)$, by subtracting
$\max(0,k-d)+\max(0,k+d-N)$ from $k$. A unit preserving $I$
must preserve the loss for shift one, so it is $\pm1$. Reflection
fails since $1\in I$ and $-1\notin I$. Hence all $a^{-1}I$ are
distinct. The phase can realize any translate. This proof gives no
useful polynomial resolution at this time for the broad flag.

**Polynomial separation at $t=1/(16N^2)$.** Aim for a flagged
interval $I=\{-m+1,\ldots,m\}$ with $m$ a unit. Inside or outside
can be used here, so it suffices that
$\lfloor N/3\rfloor\le2m\le\lceil 2N/3\rceil$. These phase and
polarity choices are independent of the first experiment.

| Order | Choice |
| --- | --- |
| Odd | The integer among $(N-1)/4,(N+1)/4$ |
| $N\equiv2\pmod4$ | The odd one of $(N-2)/4,(N+2)/4$ |
| $N=4q$, $q$ even | $m=q-1$ |
| $N=4q$, $q$ odd, $q\ge5$ | $m=q-2$ |
| $4$ | $m=1$ |
| $12$ | Use $I=\{1,2,3,4\}$ instead |

In the first two rows $4m-N$ is $\pm1$ or $\pm2$, respectively.
In the next two $m$ is odd and every common divisor divides four
or eight. The first two widths differ from $N/2$ by at most one,
which fits directly for $N\ge6$ and gives widths $2,2,2$ at
$3,4,5$. For $N=4q$ the widths $2q-2$ and $2q-4$ meet the lower
bound for $q\ge3$ and $q\ge6$, respectively. At $q=2,5$ they
equal the floor. At twelve the only admissible even widths are
$4,6,8$, all with nonunit halves.

Discard the common contribution at zero if present, and write
$$
 K_a(s)=\sum_{j\in a^{-1}I\setminus\{0\}}\cot((j+s)u)
$$
using representatives $1,\ldots,N-1$. At zero all opposite pairs
cancel except the term at $a^{-1}m$. Its gaps are at least
$\sin u\ge2/N$ by the same subtraction as in Theorem 2. At twelve,
for inverse multipliers $1,5$ the sets are $(1,2,3,4)$ and
$(5,10,3,8)$. Using $\cot(\pi/12)=2+\sqrt3$ and
$\cot(5\pi/12)=2-\sqrt3$ yields $3+7\sqrt3/3$ and
$3-7\sqrt3/3$. Negating the multipliers gives the other two
negatives. The smallest gap is $14\sqrt3/3-6>2$.

For $0\le s\le1/2$, Jordan's inequality and reflection give
$\sin((j+s)u)\ge \min(j,N-j)/N$. In a difference of two sums
every site occurs with coefficient of absolute value at most one.
Hence
$$
 |(K_a-K_b)'(s)|\le 2\pi N\sum_{j\ge1}j^{-2}\le4\pi N
$$
by integral comparison. At the chosen time the change is at most
$\pi/(4N)$, leaving a gap above $1/N$. Multiplying by
$\epsilon\sin(\pi t)/N\ge2\epsilon t/N$ gives a probability gap
of at least $\epsilon/(8N^4)$. This argument establishes a different
one-time design from the half-time joint experiment.

## 4. Translated flags on arbitrary laws

Use clockwise coordinates for an unknown law $p$. Let
$$
 W_x=\sum_{i=0}^{k-1}p_{x+i}.
$$
Taking $-x\bmod N$ left turns before reading a flag returns exactly
this probability. Complementing the observed bit subtracts its mass
from the known total.

**Theorem 3 (identifiability).** For $1\le k<N$ these data determine
every law if and only if $d=\gcd(k,N)=1$. On signed perturbations
of total zero the kernel consists of $d$-periodic profiles summing to
zero over a period. In particular its dimension is $d-1$.

**Proof.** Since $W_x-W_{x+1}=p_x-p_{x+k}$, a kernel element is
constant on the orbits of addition by $k$, exactly the classes modulo
$d$. Conversely the window contains $k/d$ periods. For $d>1$,
normalize $1+(x\bmod d)$ to mass one and compare with its one-step
translate. Both are strictly positive and have identical readings.
For $d=1$ the kernel with total zero is trivial. $\square$

The matrix is circulant. Its frequency response is the geometric
sum $1+z+\cdots+z^{k-1}$ on the $N$th roots of unity. This gives
the same kernel via [Gray, Toeplitz and Circulant Matrices, Theorem 3.1](https://ee.stanford.edu/~gray/toeplitz.pdf#page=42).
The physical interpretation adds the feasible widths and the option
to read two flags on each draw.

**An explicit inverse.** Choose $1\le r<N$ with $rk=qN+1$.
For total $T$,
$$
 p_x=\sum_{i=0}^{r-1}W_{x+ik}-qT.
$$
The windows concatenate to $q$ full cycles and one site. Since
$\sum W_x=kT$, one can instead subtract the other $N-r$ readings
from $(k-q)T$.

**Theorem 4 (sharp cost for one fixed width).** With known total,
the minimum number of distinct translated readings needed to determine
one prescribed mass of an arbitrary positive law is
$h=\min(r,N-r)$. This is also the sharp Lipschitz constant from the
supremum distance between complete lists of readings to absolute
error in that mass.

**Proof.** Both upper bounds follow from the shorter formula. For
the lower bounds, the map on total-zero profiles takes values in the
total-zero hyperplane of readings. It maps onto that hyperplane by
injectivity and equality of finite dimensions. Consequently any
sufficiently small total-zero change of the readings is realized near
the uniform law. The inverse row is the indicator of the set $S$ of
$r$ stride positions, up to adding a constant row. With fewer than
$h$ observations, both $S$ and its complement contain an unread
entry. Transfer a small amount between these two entries. The observed
data stay fixed and the mass changes. This also defeats adaptive
choices by following the transcript of the uniform law. For the
Lipschitz lower bound put $+1$ on the smaller part and
$-h/(N-h)$ on the larger part. The perturbation has sum zero, norm one
and inverse mass change of absolute value $h$. Scale it down as above.
$\square$

The same constant holds for adversarial raw errors of size $\eta$
for sufficiently small $\eta$. The shorter formula works without
projecting noisy data back to the hyperplane. Taking the two opposite
scaled perturbations and reporting their common midpoint proves the
lower bound. The experiment uses a fixed calibrated interval across
all preparations. Raw accuracy in the joint experiment concerns a
different statistic.

**A marked mean after calibration.** A reconstructed law also gives
the mean squared chord from label zero in units of squared orbit
radius. This statistic uses label zero instead of the test site 1.
For the family of §2 it is
$$
 M_a=2-2\Re F_a=2-2\epsilon\cos((N-2a)\delta),
 \qquad \delta=\pi t/N.
$$
It identifies exactly the unit modulo sign. Indeed $M_a$ strictly
decreases on representatives $1\le a\le N/2$. For odd prime
$N\ge5$, consecutive representatives give differences
$4\epsilon\sin(2j\delta)\sin\delta$ with
$1\le j\le(N-3)/2$. Since $2j\delta$ lies in
$[2\delta,\pi-2\delta]$ and attains the lower endpoint, the minimum
gap is exactly $4\epsilon\sin(2\delta)\sin\delta$.

Suppose the measured mean has absolute error at most $\eta$, and
the gain and time estimates have errors at most $e$ and $s$.
For each candidate, replacing the gain first at the estimated time
costs at most $2e$, and changing the time at true gain costs at most
$2\pi\epsilon s$ by the derivative bound. Thus nearest predicted
mean recovers the class if
$\eta+2e+2\pi\epsilon s<2\epsilon\sin(2\delta)\sin\delta$.
For a mean computed from a normalized reconstructed law with maximum
site error $\gamma$, one may take $\eta=2N\gamma$ by subtracting the
constant part of the chord statistic. This estimate is sufficient.
Only the exact gap above is claimed sharp.

**Consequences for radius two.** Except at six there is always a
coprime shorter width. For odd order use $(N-1)/2$. For $4\mid N$
use $N/2-1$. For $N\equiv2\pmod4$, $N\ge10$, use $N/2-2$.
The last two widths are odd and any common divisor divides two or four,
respectively. All meet the lower width bound of Theorem 1. At six,
inside counts can only be two or three, both singular. Thus a single
translated flag can identify a unit in the special family at six
while failing to identify general laws.

Even the minimum $h$ over feasible invertible widths is unbounded.
For $N=M!$ with $M\ge4$, neither 1 nor $N-1$ is feasible. Every
integer from 2 to $M$ shares a factor with $N$, so none can be the
least absolute inverse of any width. In contrast, odd $N\ge7$ have
optimal $h=2$ from the half-cycle choice. Two flags on the same draw
need just one probability per desired site at all orders.

**From masses to continuation.** Knowing the physical law gives
every fixed linear reading, including
$\sum_j\chi(j)p_j$ for a multiplicative character extended by zero
off the units. Undo the clockwise coordinate convention first.
At integer interpolation times $n$ the Fourier inversion yields
the uniform law plus
$\epsilon(-1)^n(\delta_{-n}-\mathbf1/N)$. Thus for a nonprincipal
character the reading is $\epsilon(-1)^n\chi(-n)$ and multiplication
of labels by $a$ scales it by $\chi(a)$. These samples give a periodic
coefficient list for [periodic continuation](holonomy-periodic-series.md).
The [spin germ](holonomy-spin-germ.md) uses a different list to read a
residue from one sample. For $d(k)=N^{-1}\sum_j\chi(j)\zeta^{-jk}$,
the coefficients $\zeta^{-nk}d(k)$ have mean $\chi(-n)/N$, equal to
the sample at $n$ divided by $N\epsilon(-1)^n$. One fixed time
recovers its law. The time family or its calibrated model is an
additional input to continuation.

## 5. Formal coverage and reproducibility

* [Geometry](../../TDCSG/Walls/MarkedMeanGeometry.lean) proves
  `singleton_placement`, `two_placement` and `exists_placement`,
  including injectivity, all physical left iterates and strict rim
  clearance. The converse width count and impossibility below contact
  are written arguments.
* [Flags and weights](../../TDCSG/Walls/MarkedMean.lean) proves
  `Placement.both_iff`, `Placement.shift_iff`, `reading_eq`,
  `weight_gap`, `half_mem_laws`, `reading_gap` and `exists_reading`.
  The cotangent array is the starting definition here. The
  [joint check](../../scripts/continuation/SpinMeasurement.lean) identifies it
  with the [signed interpolation](holonomy-spin-germ.md) at
  nonintegral real times, so its general normalization and positivity
  in §2 also follow from Lean results. The general optical model,
  sampling estimates and §3 use written proofs.
* [Translated windows](../../TDCSG/Walls/MarkedMeanWindow.lean)
  proves `Placement.window_eq`, `window_step`, `stride_sum`,
  `eq_of_window`, `window_injOn_iff`, `prime_window` and
  `exists_coprime_two`. The kernel dimension, Theorem 4, the
  factorial obstruction, marked chord bounds and character consequences
  are written proofs.

Run the targeted build and [finite experiment](../../scripts/walls/MarkedMean.lean)
from the repository root.

```sh
lake build TDCSG.Walls.MarkedMean
lake env lean --run scripts/walls/MarkedMean.lean
```

The integer sweep checks the overlap formula, the chosen interval's
unit stabilizer and the joint event for all 12,719 order-width pairs
at orders 3 through 160. It counts both orientations of each new
pair as an interval grows. Separately, through order 320 the script
enumerates the feasible inside widths and all inverses. Six alone
fails. The largest optimal cost is 37, first seen at order 276.

At every order 3 through 320 it also constructs the physical interval
in §3, checks the two-dimensional squared distances, sums the indicated
weights at $\epsilon=1/(2N)$ and compares the sorted probabilities.
It checks all four order-twelve values at zero separately. For the
one-flag ratio, subtracting close probabilities loses precision. The
script also computes $8N^3\sin(\pi t)$ times the smallest gap of
the reduced sums $K_a(t)$. The common background and the zero site
have cancelled before subtraction. The smallest sampled ratios to the
one-flag and joint bounds were approximately 4.867087 at 305 and
1.570847 at 319, respectively. The [independent check](referee-report-spin-blind-mark.md)
gives the high-precision controls and tolerance for this floating-point
experiment. Neither sampled minimum enters the proof.

**Open tests.** How large can the optimal inverse cost at radius two
grow below a given order? For the one-flag multiplier test, can one
obtain the joint experiment's order of resolution at half time by
optimizing the placement? The small-time perturbation argument gives
no such guarantee. A separate question concerns geometric robustness.
First optimize the minimum distance of any site to either rim, then
compare that clearance at fixed probability resolution. Exact
probability bounds alone do not control angular drift.
