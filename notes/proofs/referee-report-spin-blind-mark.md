# Independent review of spin readings, coherent spectra and disk tests

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A regular pentagon admits two strictly positive algebraic laws with
identical spectra for every choice of mode masses. A single calibrated
test of the second disk separates them **at every common radius above
one**, including two. The datum is a probability under repeated
preparations. One draw need not distinguish the laws.

The [joint Lean check](../../scripts/continuation/SpinMeasurement.lean) uses only
`import TDCSG`. It identifies the [cotangent weights](walls-marked-mean.md)
with the [entire interpolation](holonomy-spin-germ.md) at nonintegral real
times, locates the [pentagon law](physics-blind-spectrum.md) in that
interpolation and proves the separation with simultaneous equality of
characteristic polynomials. Here are the conventions and checks needed
to use the three results together.

## Signs and continuation

Use $E(j)=e^{2\pi i j/N}$, with $j$ increasing counterclockwise.
In the spin array the mode $F^+_k$ uses $E(jk)$. Fourier synthesis
and the spectrum note's $F^-_k$ use $E(-jk)$. Thus $F^-_k=F^+_{-k}$.
Clockwise motion decreases $j$. Negating the deviation from the
uniform law at each step gives at integer $n$ a signed excess
$\epsilon(-1)^n(\delta_{-n}-\mathbf1/N)$. This also accounts for
negative $n$, the fixed middle mode at even order and the constant
law at order one. For a negative gain the sharp lower endpoint is
attained at time zero, and for a positive gain at time one.

At nonintegral $t$ set $w=\pi(j+t)/N$ and $z=e^{-2iw}$. The finite
sum in $Np_j$ includes mode zero, with a separate correction
$1-\epsilon e^{i\pi t}$. Multiplying $(1-z^N)/(1-z)$ by
$e^{i\pi t}$ gives $\sin(\pi t)(\cot w+i)$. Cancellation leaves
the real cotangent formula with a **plus** sign. In the lower
half-plane $x=e^{-2\pi i t/N}$ is inside the unit disk. For a centred
detector $a$, write $d(k)=N^{-1}\sum_j a(j)E(-jk)$. Its zero
coefficient vanishes, so clearing one period of the positive-index
kernel gives precisely the finite sum. At $t=-iu$, $u>0$, the
clearing factor including $e^{i\pi t}$ is $2\sinh(\pi u)$.
The cotangent side after division by $2\epsilon\sinh(\pi u)$
has prefactor $-i/(2N)$.

The sample $W_a(n)$ pairs with $a$ without conjugation. The
mean of the twisted dual table $E(-nm)d(m)$ is $a(-n)/N$,
hence $W_a(n)/(N\epsilon(-1)^n)$ for nonzero gain. These
coefficients differ from using the integer samples themselves as
a periodic sequence. For a path starting in $\Re s>1$ the
[series germ](../../TDCSG/Continuation/SpinGerm.lean) can pass
through one exactly when that mean vanishes. A single intermediate
visit counts. For example, the centred table $(1,-1,0,0)$ at four
obstructs passage for $n=0$ and allows it for $n=1$.

For a primitive character $\chi$ of conductor above one the factor
on $\chi^{-1}$ is $d(1)$, the **negative-exponent** Gauss sum divided by $N$.
I recomputed the six numerical controls at the end of the
[spin proof](holonomy-spin-germ.md), including the product at fifteen,
with direct finite Fourier sums, cotangents and 400 exponential terms.
The maximum discrepancy in the sample, mass, double-transform and
lower-ray comparisons was below $6\cdot10^{-16}$ in this run. With
$\chi(2)=i$ at five and $u=1/4$, the normalized reading was about
$0.06324446-0.25678613i$. Reversing the Gauss sign costs about
$0.528920$. A test with only even characters would miss this error.

I checked the written Mellin argument separately. Symmetric cutoffs
in each residue class leave $N-1$ excess terms on the right, tending
to zero at fixed $u$. Pairing then gives the even numerator $u$ and
odd numerator $-in$, both divided by $\pi(n^2+u^2)$. Bounded
character sums and variation of the weights give uniform bounds
$O_N(e^{-2\pi u/N})$ and $O_N((1+u)^{-1})$. Multiplication by
$u^{\Re s-1}$ is integrable in the open strip $0<\Re s<1$.
The beta parameters $s+1,s$ give respectively cosine and sine
denominators. Lean proves the finite cotangent identity and the
exponential series. Passage through partial fractions and the
Mellin integral remains a written argument.

## Two laws and two ways to see the difference

At $N=5$, $t=-5/2$, $\epsilon=1/10$, the positive modes off zero
are $-i(-1)^k/10$. Frequency reversal changes these to
$i(-1)^k/10$. Equivalently $p_j=1/5+\tan(\pi j/5)/50$ equals
the half-time array at index $2-j$. Doubling labels gives
$q_j=p_{3j}$ and doubles frequency. Distinct masses force this
specific alignment. Neither dihedral map fixing zero realizes it.

Diagonal conjugation by the alternating signs leaves constant
strict triangles. Sorting any principal subset retains their
order and size. Common row and column weights contribute only
a product on that subset. This explains both arbitrary weights
and zero rows in [the formal criterion](../../TDCSG/Physics/BlindSpectrumMatrix.lean).
In the physical application take nonnegative mode masses. Independently
I used traces of powers and Newton's recurrence on $10DH$ for all
four unit multipliers. The three arrays in the
[script](../../scripts/physics/BlindSpectrum.lean) gave its listed coefficients.
For $D=\operatorname{diag}(2,0,7,0,0)$ I obtained
$x^5-90x^4+1386x^3$, and the all-zero control gave $x^5$.

Number classes modulo five have disjoint supports. With the
negative phase convention their compressed outer products give the
stated Fourier Gram entries. The imaginary part of entry $(1,0)$
is $-\sqrt{d_0d_1}/10$ versus its negative, so a calibrated
phase observable works if both modes are populated. Number-only
observations agree. Site zero has mass $1/5$ and both symmetric
pairs have mass $2/5$ under either law, so a radial histogram
there fails as well. A disk test isolating label one instead reads
$p_1$ versus $p_3$, a gap of about $0.07608452$. The theorem
`marked_separation` uses the same test twice with zero intervening
turns, hence only one bit.

The optical compression and the inverse instability are written
arguments. The positive and negative parts of the mixture difference
give a common upper operator. Summing the two ordered eigenvalue
deficits bounds their sorted distance by the trace norm difference.
This is bounded by the sitewise $\ell^1$ perturbation uniformly in
intensity. Rounding $p$ to the nearest multiples of $1/B$ and
permuting the result preserves normalization here by opposite
deviations. The two approximation errors together bound the
distance of the spectral curves.

| $B$ | Dihedral distance | Upper bound on spectral distance |
|---:|---:|---:|
| 100 | 0.1400 | 0.024339 |
| 1000 | 0.1540 | 0.003662 |
| 10000 | 0.1522 | 0.000309 |

The limiting dihedral distance is $(\sqrt{5-2\sqrt5}+\sqrt{5+2\sqrt5})/25$.
These approximations rule out a uniformly continuous inverse.
They do not produce a rational exact collision. The prime-order
converse uses independence of the intensity exponents over the
rationals, then homogeneity on the normalized hyperplane. At a
single positive algebraic intensity the argument additionally
requires algebraic masses and Lindemann–Weierstrass. The no-cut
classification uses a separate matrix theorem. Neither external
input is needed for the pentagon counterexample.

## Placement and resolution

The clockwise coordinate $x=1-aj$ increases under the actual
left generator. The right disk supplies a bit without a turn.
For $1<R<2$ the flag means inside, for $R>2$ outside. At two
it means inside. With the placement of width $k$, the conditions
$x<k$ and $x+k-1<k$ in standard representatives isolate zero
because $2k\le N$ precludes wrap on the first event. Thus the
probability is $p_{a^{-1}}$. Two flags for $k>1$ must be observed
on the **same** draw. For five at two one can take $k=1$, $v=3/2$
and starting angle zero. The right-distance square is $1/4$ at
the accepted site and at least $25/4-6\cos(2\pi/5)>4$ elsewhere.

As an independent numerical test I iterated
$z\mapsto-1+(z+1)e^{-2\pi i/N}$ for a full cycle at orders
3 through 320 at $R=1.25,1.9,2,2.1,4$. Away from two take
$d=2-R$ and
$$
 v=d+\tfrac12\operatorname{sgn}(d)
 \min\{R-|d|,1,4|d|(1-\cos(2\pi/N))/(2R+1)\}.
$$
At two take $k=\lfloor N/2\rfloor$ and the midpoint of the
[open interval for $v/4$](walls-marked-mean.md). All 256,785
pre-letter tests were strict, the distance to either rim exceeded
$7\cdot10^{-6}$, and the actual bits and joint events agreed.
This is a finite check. There is no claimed uniform rim clearance.

At two the inside arc has length between $N/3$ and $N/2$ in
site spacings. Order six therefore permits widths two and three,
neither invertible. The sharp inverse for arbitrary laws with known
total uses $h=\min(r,N-r)$ windows where $rk\equiv1\pmod N$.
The stride formula covers whole periods plus one extra site.
For every width at orders 3 through 50 I checked the shifted
positive-law collision in all 452 singular cases. In the 772
invertible cases take the set $S$ of $r$ stride positions and
the reading perturbation $N\mathbf1_S-r$. Applying the stride
inverse and then all windows returned the perturbation exactly.
Its amplification was $h$, as in the written sharpness proof.
For the feasible widths through 320 the largest optimal cost
was 37, first at 276.

For the marked chord, neighbouring means differ by
$4\epsilon\sin(2j\delta)\sin\delta$ for $\delta=\pi t/N$
at odd primes. The smallest occurs at $j=1$. The error condition
in the note allows two candidate errors of size
$2e+2\pi\epsilon s$ plus twice the observation error. I checked
the gaps by direct evaluation at $t=0.01,0.2,0.5,0.7,0.98$ for
primes from five through 320. This statistic loses orientation.

## Numerical controls for the two flag designs

At $t=1/N$, cancelling a common phase in two equal-size subset
sums leaves a polynomial of degree below $N$ in a primitive
$N^2$th root over the $N$th cyclotomic field. The degree ratio
is $N$ even for composite $N$, so equality forces every nonzero
Fourier coefficient of the indicator difference to vanish.
The constant coefficient already vanishes. For the chosen
interval, the overlap loss for shift one forces a stabilizing
unit to be $\pm1$ at widths two through $N-2$. The selected
translation excludes reflection. This yields exact identification
without a quantitative estimate. Direct subset enumeration at
orders 5, 7, 8 and 12 gave positive gaps within each size.

The quantitative one-flag design at radius two uses $t=1/(16N^2)$. Cancelling
opposite pairs at zero leaves the specified unit cotangent, except
at twelve where the four values are $\pm(3\pm7\sqrt3/3)$.
After the common site zero drops out, each nonzero index in a
difference has coefficient of magnitude at most one. The derivative
bound $4\pi N$ permits drift at most $\pi/(4N)$, giving the
probability bound $\epsilon/(8N^4)$.

The [experiment](../../scripts/walls/MarkedMean.lean) checks full
probabilities and computes the ratio to that bound from reduced
sums. This avoids cancellation when subtracting close probabilities
near a half. For an independent check use 60-digit decimal arithmetic,
the first 60 Taylor terms for sine and cosine on $[0,\pi]$ and
representatives $1,\ldots,N-1$. For each order from 3 through 320
choose the unit $m$ nearest $N/4$ with feasible width $2m$, using
$\{1,2,3,4\}$ at twelve. For each inverse multiplier $b$ sum
$\cot(\pi((bj\bmod N)+t)/N)$ over nonzero $j$ in the specified
interval. Sort and multiply the smallest consecutive gap by
$8N^3\sin(\pi t)$.

| Order | Inverse multipliers | Ratio |
|---:|---:|---:|
| 305 | 14, 18 | 4.867086794938 |
| 307 | 297, 293 | 4.867873814498 |
| 319 | 14, 10 | 4.871481176120 |

The first two rows give the two smallest sampled ratios. The
script checks 305 and 319 within $2\cdot10^{-7}$. For scale, the
sum of absolute cotangents is bounded by
$N(1+\log 160)/(1-t)<2000$ at these orders by the sine chord
inequality. Summing 160 terms with binary64 unit roundoff
$2^{-53}$ and multiplying a difference by a factor below 503
suggests about $4\cdot10^{-8}$ for addition error alone. The
tolerance allows further trigonometric rounding and is far below
the observed separation of the two smallest ratios. This is a
numerical regression check, without certified floating-point bounds.

The joint design uses half time. For odd $N$ the closest two
cotangents on the half-step grid include its midpoint, since
$\csc^2$ increases away from $\pi/2$. The adjacent indices
$(N-1)/2,(N+1)/2$ are both units. The exact ratio to $N^{-3}$
is $N\tan(\pi/N)/2$, decreasing with $N$ by convexity of tangent.
For even $N$ units differ by at least two, so integrating
$\csc^2\ge1$ gives a ratio at least $\pi$. This explains the
sampled minimum $1.570847$ at 319. Whether one flag at half time
can achieve comparable resolution uniformly at radius two remains
a separate question.

## Replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/continuation/SpinGerm.lean
caffeinate -i lake env lean scripts/physics/BlindSpectrum.lean
caffeinate -i lake env lean --run scripts/walls/MarkedMean.lean
caffeinate -i lake env lean scripts/continuation/SpinMeasurement.lean
~~~

All 23 example modules built with the library in 10,998 jobs.
The 20 unused-tactic warnings were in CriticalRadius/Eight and
CriticalRadius/Twelve. The suite passed 4,654 self-tests and
16 animations with no labels closer than three pixels. All four
scripts passed. Fresh clients using [Continuation](../../TDCSG/Continuation.lean),
[Physics](../../TDCSG/Physics.lean), [Walls](../../TDCSG/Walls.lean)
and the [umbrella](../../TDCSG.lean) separately checked every
relevant root with `#check` and `#print axioms`. Additional cases
included order one, negative endpoint gain at six, zero mode
weights, width two at order six and width five at twelve.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) := ["TDCSG.Continuation.SpinGerm", "TDCSG.Physics.BlindSpectrum",
    "TDCSG.Walls.MarkedMean"].any (m.toString.startsWith ·)
~~~

| Family | Modules | Theorems | Definitions | Other | Total |
|---|---:|---:|---:|---:|---:|
| SpinGerm | 4 | 45 | 5 | 0 | 50 |
| BlindSpectrum | 2 | 19 | 8 | 0 | 27 |
| MarkedMean | 3 | 32 | 14 | 3 | 49 |

Every one of the 126 public roots matched by name and kind.
The three other roots are the placement type, constructor and
recursor. Lean's default kernel accepted the 347,114,382-byte
format 3.1.0 export from an empty environment. I decoded 39,691
distinct theorem names, 10,269 definitions, 963 inductive types,
1,060 constructors, 965 recursors and two opaque declarations.
The export and clients yielded only `propext`, `Classical.choice`
and `Quot.sound`. The downstream script is separate from the
public library export.

I checked local link targets and heading anchors in the affected
guides, proof notes and this report, parsed all eleven role files
and compared the portable goal with its version in git. I did
not verify the external links or reprove the cited general matrix
and transcendence theorems.
