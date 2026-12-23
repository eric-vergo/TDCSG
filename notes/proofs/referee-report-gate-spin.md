# Independent review of square gates and spin selectors

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The square gate minimax constants and the literal-word spin selector
theorems passed the Lean checks. I also verified the written
third-period rate and the two written spin noise calculations. The
third-period rate uses an absolute tolerance on unnormalized raw
counts. The spin error bounds use an absolute tolerance on attained
selector optima. [Square gate proof](physics-square-gate.md) ·
[Spin selector proof](walls-spin-selector.md)

## The square gate data and its minimax bound

Write $M=n+1$, and use zero-based bins. A transition from $x$ to
$i$ carries two side choices for $x+i<n$, one for $x+i=n$ and
zero for $x+i>n$. The width $b$ tests $x<b$, and the weight is
$w_i$. The first edge contributes $A_{xi}$, and the $2p-1$
remaining half-steps, including closure, contribute $(A^{2p-1})_{ix}$.
The parameter of `gatedCount` is $p-1$. Thus `readout` uses period
one at widths $1,\ldots,M-1$ and period two at width one.
`gatedMarkedCount_eq_gatedCount` counts the side records.
`sidePath_periodic_seed` gives their geometric interpretation under
the tangent subsystem's hypotheses. The selector retains only the
upper normalized source side at saturation. Physical sides are
reflected at odd half-steps. [Gate counts](../../TDCSG/Physics/GateRecovery.lean) ·
[Physical record bridge](../../TDCSG/Smoothing/TangentRecords.lean)

For period one the reversed row difference at index $k$ is exactly
$w_k+4\sum_{j<k}w_j$. Its two raw errors can be correlated across
differences. The anchor coefficient at the saturated last bin is
$4n+1$. The earlier coefficients are
$8(n^2+2n-i^2-i)$. To obtain these, put $B=A^2+I$.
Its entry at $j,0$ is $4(n-j)+2$. In row $i$,
$AB$ takes two copies of the preceding columns and one copy at
$j=n-i$. Subtracting $A$ leaves $(A^3)_{i0}$, and the marked
first edge supplies the remaining factor of two or one.

Writing $S_k=\sum_{j<k}w_j$, the terminal formula gives
$$
 |\Delta S_n|\le
 \frac{4n+2}{4n-1+(-1/3)^{n-1}}\varepsilon=C\varepsilon .
$$
The raw first-period coefficients in the terminal correction are
positive and sum to $4n+1$. Moving backward preserves the terminal
bound because $(2+C)/3\le C$. The last coordinate is $Y_1(1)-4S_n$.
Choosing every first-period error to be $+1$ and the anchor error
to be $-1$ attains $1+4C$ there. The error pattern is feasible on
the original readings. With four bins the corresponding inverse image
is
$$
 (-7/50, 14/25, -42/25, 151/25).
$$
For all widths at period one, the corresponding forward recurrence
has $|\Delta S_k|\le 3^k-1$ at unit tolerance. Alternating raw
errors attain $4\cdot3^{M-1}-3$ on the last coordinate. Varying only
the full-width reading by one gives $4\cdot3^{M-2}$ there.

The lower bound applies to arbitrary decoders. For a unit-data
perturbation with inverse image $w$, the two nonnegative inputs
$|w|+w$ and $|w|-w$ have a common admissible observation $Y(|w|)$.
In the extremal coordinate they are separated by exactly twice the
claimed loss. This directly checks `Sharp.lower_nonneg`. The same
argument scales at every positive absolute tolerance. The nonnegative
profiles are unrestricted in total mass. The dimension bound concerns
linear scalar readings. [Sharp gate theorems](../../TDCSG/Physics/SquareGate.lean) ·
[Arbitrary-decoder lower bound](../../TDCSG/Physics/SquareGateNoise.lean)

For an independent computation I enumerated closed winding and side
records at $M=2,3,4$ through three periods. I then propagated counts
by the allowed side lists at each step for every $2\le M\le40$
and solved the reversed differences by exact rational forward
substitution on each raw basis vector. For the mixed list I expressed
the anchor in the resulting raw coordinates and solved for the discarded
full-width reading. The cubic column, quintic entries, both sharp
norms and the one-coordinate control agreed throughout.
`lake env lean --run scripts/physics/SquareGate.lean` independently reproduced
the third-period inverse norms rounded after multiplication by $10^9$.

| Bins | First period | Mixed periods | Third period times $10^9$ |
| --- | ---: | ---: | ---: |
| 4 | 105 | $151/25$ | 107278461 |
| 10 | 78729 | $306727/57409$ | 21604920 |
| 20 | 4649045865 | $37482932311/7264134169$ | 6277047 |
| 40 | 16210220612075905065 | $265780075452161193511/52345504059828443449$ | 1786459 |

## The written third-period rate

I expanded the two-mark Green function in the squared hyperbolic
parameter. Its quotient is $2+M^2Rt^2+M^4Pt^4/12+O(t^6)$
in the notation of the proof. Substituting $t^2=-4z+8z^2/3+O(z^3)$
and expanding $(1+z)^{-1}$ gives the displayed quintic coefficient
with the unit subtraction at saturation. I checked it against the
propagated counts on all allowed edges through forty bins.
[Green function](physics-gate-recovery.md#a-green-function-for-the-two-marks) ·
[Third-period proof](physics-square-gate.md#all-widths-at-period-three)

For the upper bound put $t_i=(i+1/2)/M$ and $h=1/M$. After
rescaling the weight by $1-t_j$, the triangular matrix with diagonal
one and entries two below the diagonal has inverse obtained by
alternating its entries. On composing with that inverse, each
off-diagonal coefficient is an alternating sum of first differences
of the normalized quintic kernel. Its leading kernel has bounded
first and second derivatives. When $t_i\ge1/2$, divide
$$
 P=(1-x^2)(5-x^2-6y^2)+y^4
$$
by $t_i(1-x)$ and use $1-x\ge y=1-t_i$. For $t_i<1/2$
swap the roles of $x,y$ in the expansion so $1-y^2$ supplies
the factor $t_i$, and use $x\le t_i$. The lower-order part is
uniformly $O(h^2)$ in those normalized entries. Pairing first
differences of the leading kernel costs $O(h)$, as does adding
all differences of the lower-order part in one coefficient.
The leading diagonal is $32(1+t_i(1-t_i))/3$ and the exact
diagonal stays positive for large $M$. The resulting recursion
has forcing $O(M^{-4}/t_i)$ and amplification bounded by
$(1+Ch)^M$ for an absolute constant $C$. Summing the forcing
over $i$ costs $O(M^{-3}\log M)$. Undoing the rescaling costs
a factor of order $M$.

For the lower bound write $H=P/(1-x)$. On $y=1-x$ the partial
logarithmic derivative of $H$ in $x$ is
$(1-x)/(1+x(1-x))$. This is the derivative with $y$ fixed.
The envelope in the proof cancels it. For
$f(x)=H(x,y)B(x)\phi(x/a)$, $a=h^{1/4}$, the alternating
primitive after row $i$ is
$$
 (-1)^i f(t_i)+2\sum_{j<i}(-1)^j f(t_j).
$$
Subtract $(-1)^i h f'(t_i)/2$. The increments of the difference
are signed trapezoidal errors for $f'$. Pair consecutive errors
at each fixed offset $s$ in the step. The differences of samples
of $f'''$ are then bounded by integrals of $|f^{(4)}|$ over
disjoint intervals. The kernel $s(h-s)/2$ has integral $h^3/12$.
An unpaired increment costs at most $h^3\|f'''\|_\infty/12$.
The derivatives of $H$ through three are bounded, and the potential
singularity in the fourth derivative has bounded integral because
$y^4\int_0^{t_i}(1-x)^{-5}\,dx\le 1/4$. The product rule bounds
the two remainder norms by $O(a^{-4}+\log M)$, leaving $O(h^2)$
per row. The diagonal derivative term has uniformly bounded total
variation since $s\phi'(s)$ is constant beyond two. Its alternating
sum on every suffix is bounded. The $R$ contribution has row
bound $O(h^3 a^{-2})$ after scaling by $M^4$, and the final terms
cost at most $O(h^2\log^2 M)$ on a suffix. Every raw reading is
a suffix sum of the reversed differences, so its magnitude is
$O(M^3)$. The last weight has magnitude of order $M\log M$.
Rescaling gives the matching lower bound for raw readings, including
for nonnegative profiles by the same translation. The rate and its
remainder estimates are written proofs. The leading constant remains
open.

## Spin comparisons and calibration

I checked chronological order in `wordLift_append` and the
reversal of both the letters and their order in `wordLift_reverse`.
The relative loop starts with the second arm and follows the inverse
of the first. The closed-disk rule makes a rim letter active and
an exterior letter inactive. `wordLift_fst` and `wordLift_snd`
connect these literal words with their planar and spin actions.
In the moving frames the action on the doublet is diagonal with
entries $s,\bar s$. The direct-sum transport acts on two path flags
in the counting-measure site space. At different endpoints the
site kets are orthogonal. At a common endpoint the overlap is
$\bar s_u s_v$. The endpoint frame phases cancel on that comparison.
An independent arm rephasing changes it by $\bar c d$ and must
be included in the calibrated setting.

For the balanced preparation the squared optimum is
$(3+x)^2/144$, with $x=\operatorname{Re}(\alpha B)$.
On $[-1,1]$ the derivative is at least $1/36$. This recovers the
two real quadratures with the stated absolute error constant. At
known $n$, the rotated $2n$-th roots for
$\alpha=e^{-\pi i/(4n)}$ cannot be distinct conjugates because
$\alpha^{4n}=-1$. For $c=\pi/(4n)$, their distinct quadratures
are $\cos((2j+1)c)$, $0\le j<2n$. Adjacent gaps have magnitude
$2\sin c\,\sin(2jc)$ for $1\le j<2n$, minimized at both ends.
The positive response factor $(6+x+x')/144$ is minimized at the
negative end, so half the bottom optimum gap is the exact
deterministic noise cutoff for the full root group. It is of order
$n^{-2}$. The endpoint midpoint yields ambiguity at equality.
A restricted return group can have a larger gap. Repeated turns at
the active left center attain the full group. The general exact
injection has a Lean proof. The gap computation is written.
[One calibrated setting](../../TDCSG/Walls/SpinSelectorFinite.lean)

The probe is a transported full turn with trivial planar action.
A known transport spelling gives the probe by concatenation with the
full turn and the inverse spelling. Prepending it before a reference
word cancels the common remaining phase. At the real setting the
two optima are $q^2/9$ and $1/9$, so their midpoint
$(1+q^2)/18$ works below half their separation. The intervals meet
at equality. Maximizing separation over $0\le q\le1$ gives $1/18$
at $q=0$. With $q=1/2$ it is $1/24$. For an unknown relative
offset bounded in magnitude by $\delta<\pi/2$, the nearest allowed
quadratures are $-\cos\delta,+\cos\delta$. Expanding the two
quadratic responses gives the written modified cutoff
$(1-q^2)\cos\delta/18$.
[Transport and probe bounds](../../TDCSG/Walls/SpinSelector.lean)

A normalized equal superposition of the two doublet polarizations
exposes an off-diagonal entry $s^2/2$. Both signs of $s$ give the
same density on all inputs. For the coherent spatial superposition
of distinct sites, the two probe signs add in the return amplitude.
An outside reference is fixed under both rotations and supplies
a known positive sign. The probability is zero on a disagreement
and one on agreement. An incoherent mixture gives identical input
and output densities. These results require counting-measure site kets
and access to their superpositions. The single-site density comparison
takes place in the moving frame at a known endpoint.

The fivefold critical chord has the claimed possibly open itinerary
phase, and both signs occur for literal loops at the negative
endpoint. The tenfold chord has phase one in its prescribed relative
frames. The tenfold left-center letter is a loop with nontrivial
squared phase. At radius two the full left turn hits the right center
on the rim and misses site $4$. This supplies a literal sign
comparison at both orders. The calibrated path experiment presupposes
coherent implementation of the specified lifts and access to selector
optima. Closed-loop data alone supply neither the apparatus nor an
optimum certification procedure. The unconditional spatial experiment
has different apparatus requirements and uses a coherent preparation
and a return projection. [Literal examples](../../TDCSG/Walls/SpinSelectorExamples.lean) ·
[Spatial reference](../../TDCSG/Walls/SpinSelectorReference.lean)

## Public builds and kernel replay

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 \
  lake build TDCSG TDCSG.Walls.SpinSelectorExamples
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 \
  lake env lean --run scripts/physics/SquareGate.lean
```

The aggregate build passed 10,408 jobs with the existing twenty
unused-tactic warnings in `CriticalRadius/Eight.lean` and
`CriticalRadius/Twelve.lean`. The test driver passed 4,654 checks
and 16 animation replays. Fresh clients of `TDCSG.Physics`,
`TDCSG.Walls` and `TDCSG` checked both four-bin losses, the
single raw change of size one, the connection to the marked counts,
the zero-width and full-width increments, the cubic anchor identity,
the nonnegative decoder lower bound, the two rim probes, the
fivefold negative loop, the tenfold center loop, the one-setting
injection, the binary midpoint ambiguity and the unconditional
outside-reference probability.

| Defining module | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| SquareGate | 3 | 1 | 0 | 0 | 0 |
| SquareGateAnchor | 13 | 5 | 0 | 0 | 0 |
| SquareGateCounts | 7 | 1 | 0 | 0 | 0 |
| SquareGateNoise | 5 | 3 | 1 | 1 | 1 |
| SquareGateRecovery | 4 | 1 | 0 | 0 | 0 |
| SpinSelector | 15 | 2 | 0 | 0 | 0 |
| SpinSelectorBasic | 20 | 8 | 0 | 0 | 0 |
| SpinSelectorExamples | 6 | 0 | 0 | 0 | 0 |
| SpinSelectorFinite | 5 | 1 | 0 | 0 | 0 |
| SpinSelectorReference | 9 | 2 | 0 | 0 | 0 |

All 114 public roots passed `#check` and `#print axioms`. Lean
warned about the stability of the generated `letterLift.match_1`
and `wordLift.match_1` auxiliaries. The printed axioms and export
axioms were exactly `propext`, `Classical.choice` and `Quot.sound`.
I confirmed the export contains each root with its required kind
among 27,701 theorems, 8,329 definitions, 831 inductives, 923
constructors and 833 recursors. Lean 4.36.0's default kernel accepted
the 240,923,448-byte stream from an empty environment.

For replay use the [export procedure](referee-report-physics-kernel.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay).
Select the ten defining modules in the table, with prefix
`TDCSG.Physics` for the square gate and `TDCSG.Walls` for the spin
selector. The public entry points are `TDCSG.Physics` and
`TDCSG.Walls`, both reexported by `TDCSG`.

## Next tests

The extra period improves the raw inverse by changing where the
difference recurrence takes its boundary data. The calibrated spin
comparison likewise changes what the same detector can distinguish
by changing the relative phase. For regional or temporal observers,
compare designs with an explicit model of measurement tolerance and
cost. For square gates, test candidate schedules through period
three under a common normalization and determine the sharp leading
constant. For spin, distinguish the number of settings from the
cost of certifying their optima and test a noise model for that
certification on a finite coherent site set.
