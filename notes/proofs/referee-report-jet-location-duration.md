# Independent review of real jets, hidden location and pulse duration

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

All three results pass within their stated scopes. The sharp count
for distributed real measurements, the optimization over erased-port
unitaries and the two-term duration formula have written proofs.
The formal results cover single-centre recovery, the finite channel
and rank arguments, the arbitrary-cutoff binary certificate and the
four/eight obstruction. The crop and sweep results are exact
computations. The sixfold root estimate and drawn positions are
numerical.
[Real measurements](holonomy-real-jet.md) ·
[Two loss disks](physics-hidden-location.md) ·
[Finite crossover](walls-edge-crossover.md)

## Samples on both sides of one

For periods $N,M$ the denominator of the exponential difference in
$x=e^t$ is the least common multiple of $x^N-1$ and $x^M-1$. Its
degree $D=N+M-\gcd(N,M)$ also counts the dimensions of the two
spaces together. Indeed after extension to integer indices the common
periods generate the subgroup of multiples of the gcd. The numerator
map is injective on differences by uniqueness of power series and
lands in degree below $D$. This also handles a period dividing the
other and the constant case $D=1$.

Write $t f(t)=P(x)/W(x)$ as in the
[weight proof](holonomy-real-jet.md#positivity-of-the-weight-derivatives).
The coefficient list of intervals is the convolution of $N$ ones
with the indicator of $0,g,\ldots,M-g$, for $g=\gcd(N,M)$.
Thus it has no gaps, unit end weights, reflection symmetry and
adjacent differences of magnitude at most one. For $k<D$, comparison
with term $k$ costs at most
$(1+1/(k-j))/(4\binom{k}{j})$ per lower term $j\le k-2$.
The sum is below one. At $k=D$, setting $n=D-1$, the odd interior
indices cost at most $2/n$ each before strict improvement by the
falling-factorial ratios. When $n$ is odd the opposite endpoint
is negative. Pairing it with the leading term works because
$a_j^*/a_{n-j}^*$ increases towards the centre. Dividing each
paired difference by the leading difference therefore only decreases
its relative cost. The empty interior at $n=0,1$ causes no loss.
I also checked 57,270 positive integrand sums with integer arithmetic,
for $1\le M\le N\le27$, all derivative orders from one through $D$,
$x=1.000001,1.5$ and $r=0.001,0.5,0.999$.

Differentiating $P-WP'/W'$ reduces the degree argument to $P'$ with
weight $W'$. The constant case uses $W'>0$. The resulting bound on
sign changes transfers to Mellin zeros by Rolle with multiplicity,
since each shifted logarithm removes one switch. The kernel
$-(tf)'$ is bounded at zero. All the required logarithmic powers
remain integrable locally uniformly on $\Re s>0$. Integration by
parts first uses $\Re s>1$. The factor $s-1$ is essential to
continuing across one. For complex data a nonzero coefficient
component suffices, since the real-axis derivatives of a vanishing
jet kill both components. This proves the upper bound $D$.
Fewer linear readings have a nontrivial kernel on differences.

I also tested mixed periods with a residue at one and ordinary
values at $1/2,2,3,\ldots,D-1$. After the residue fixes the
constant component, take the columns in increasing period $q$ and
then increasing $1\le j<q$. Each column is the indicator of
residue $j$ minus that of residue zero. With the displayed row
order the remaining determinant lies in $(-0.0022,-0.0021)$
for periods two and three and in $(1,7)\cdot10^{-10}$ for
periods three and four. I used interval arithmetic on the
permutation expansion. For reproducibility, sum
$f(i)=(qi+j)^{-s}-(qi+q)^{-s}$ over $0\le i<K$ with $K=2000$
and $160000$, respectively. For each power $u^{-s}$ use
$\lfloor\sqrt{\lfloor10^{60}/u^{2s}\rfloor}\rfloor$
in units of $10^{-30}$ and allow one unit upwards. Each $f$ is
decreasing and positive. The tail lies between
$(q-j)(Kq+q)^{-s}/q$ and $(q-j)(Kq+j)^{-s}/q+f(K)$ by comparing
with the integral from $K$ to infinity. This check crosses the
pole using a separate residue row. It gives no uniform noise bound.

I checked that [regular](../../TDCSG/Continuation/RealJetPole.lean)
uses the filled product, that a centered table chooses the entire
chart in [extension](../../TDCSG/Continuation/PeriodicSeriesPath.lean)
and that subtraction of two ordinary jets excludes the pole.
The original series with nonzero mean cannot lift along a path
that visits one, even at an intermediate time.
The single-centre proof gives $N$ readings above one or starting
with the residue at one, and $2N-1$ in the open strip. Projection
onto a real component uses real Mellin weights. No complex-centre
sign bound follows. Known equal sums save one reading from $N$
for the centered difference. Fixing the last coefficient also
lowers the degree before that cancellation.

For the anonymous entry, value one forces every character summand
to saturate at one. The resulting unit translation rules out a
nontrivial unit stabilizer at that index. The only possible extra
factor is a single two over an odd modulus, where the invertible
idempotent acts as identity. Descent preserves all entries, including
at levels two and one. At six the binary collision involves mixtures
of character lines. The one-switch numerator gives simplicity and
the estimates at two and three give opposite signs. An independent
100,000-block sum gave differences near $-4.86\cdot10^{-9}$ and
$5.69\cdot10^{-9}$ at $2.604654$ and $2.604655$. The integral tail
bound is below $8.4\cdot10^{-11}$ at both points. This computation
does not certify floating-point rounding.

## What the packed words preserve

I enumerated $q=\sum_{i=0}^3 c_i\zeta^i$ directly by integer
coefficients, independently of the two real quadratic coordinates
in the [crop module](../../TDCSG/Physics/HiddenLocationCrop.lean).
Fourier inversion with $c_4=0$ gives
$|c_i|\le4(|q|+|q^*|)/5\le8$ for the outer radius eight and
star radius two. I used the five parity classes, exact squared
distances and decagon support inequalities, comparing integer
multiples of $\sqrt5$ by sign and squaring. The outer counts were
275 and 277. On the inner 45 and 47 rows I obtained 873 and 887
offsets, 17 erased on each route and 90 and 94 distinct packed
words. Negation reverses the two lost lists. The common addressed
remainders of 839 and 853 bits identify all rows in each window.

The [packed entry identity](../../TDCSG/Physics/HiddenLocation.lean)
requires joint injectivity across routes. Separate injections suffice
for the coherent entry formula. With a fair independently prepared
route the packed records can be relabelled reversibly to recover
the classical flag. On the fixed qubit I found zero same-route
matches, one cross-route match in lexicographic order and none
after reflection. The histogram overlaps zero and one half give
optimal half diamond errors one half and one quarter respectively
for the flagged and coherent lexicographic channels.

The [support theorem](../../TDCSG/Physics/HiddenLocationBounds.lean)
uses nonnegative weights, a nonzero encoder matrix and scalar
compressions. In a mixed encoder one can choose any nonzero Kraus
branch and use its diagonal Knill–Laflamme equations. A row with
the same erased word twice contributes at most one to the rank.
I obtained cover bounds three, three and six for flagged,
lexicographic pooled and reflected pooled effects. The common
triple and its reflected extension attain the respective bounds.
At dimension seven every row in a marginal fibre of size at most
two must vanish, since the other fibre has size at most four.
On the remaining twelve
rows both marginal sizes are at most three, excluding the whole
remainder. For any relative erased-register unitary, multiplication
of the block identity by that unitary forces cancellation on every
nonzero entry. The determinant selects one matching that works for
all logical entries and all branch pairs. The argument uses the
full erased output, including off-diagonal entries. Separate
correctability of the two cuts would impose a stronger requirement
than pooled correction. The unit-preimage weighted bound applies
to the separate cuts and is loose on the full crops.

A coherent phase copy can be uncomputed from the packed word.
The only four opposite-route coincidences of phase strings are
same-row coincidences in each window. An announced phase thus
restricts every branch to one row, even after a relative erased-port
unitary. This gives the Bell-state lower bound under intermittent
announcement. Complete dephasing on the triple attains it. On six
rows the reflected decoder can condition on announcement.

I froze the 873 offsets before comparing windows. With and without
markers the old words gave zero hits. Adding only the two known
translated contacts gave 180 distinct dictionary keys across
versions. The 90 matches agreed in row, route and lost word, and
only the two new centres at both routes were rejected. This tests
a prescribed change of window. A future test on actual finite-depth
photographs must also control changes of available offsets.

I regenerated [plate 19](../figures/physics/19-hidden-location.svg)
in a separate directory and inspected the rasterized result. The
two disk outlines, restored sites, code triple, labels and channel
table agree with the calculations. Coincident centre and offset
marks overlap in the shared coordinates. The SVGs had identical
SHA-256 digest
`1300a53f99a52490d52fea6094cbfd3f95ae446917902fca33c9c0a829be7e2b`.

## How long the radius-two flag must be observed

The [certificate](../../TDCSG/Walls/EdgeCrossover.lean) checks
different orders, with phases reduced modulo their own orders.
In the strict aperture model the arc length in site spacings
lies strictly between $n/3$ and $n/2$. This gives precisely the
integer widths from $\lfloor n/3\rfloor$ to $\lceil n/2\rceil$.
A different placement is allowed for each candidate. The test is
vacuous below cutoff four. Otherwise distance zero allows ambiguity
even without errors, and positive minimum distance $D$ allows
exactly $\lfloor(D-1)/2\rfloor$ substitutions. The two candidate
bad sets can differ. The clearance test counts equality as unsafe.
I compared its residue count with a tick loop in 27,300 cases
including empty prefixes, zero clearances and exact ties.
For the clearance test I used orders 3 through 15, lengths 0
through 74, integer drift rates 1 through 7, tracking radii 1,
12, 66 and 1000, and synthetic clearances $(r^2+2r)\bmod16$.
A missing tick needs separate synchronization.

Write $q$ for the largest integer with $2\lfloor q^2/4\rfloor\le2t$
and $h=\lceil q/2\rceil$. Use $e$ for the excess length in the
corresponding [column estimate](walls-edge-crossover.md#adjacent-orders).
For adjacent orders, windows up to twice the shorter run contain
at most two internal edges. When there are two, both outer margins
belong to the minority. Suppose $q$ is odd, the longer order is
divisible by three and $0\le e<h$ in the first branch. Equality
in the augmented columns forces their two central bits into the
longest zero run. The duplicated column repeats a zero. The long
pulse then requires one more one than that majority row has.
For the other branch, after charging the duplicate column, two
positive savings are at least $h$ apart. The increasing and
decreasing slopes then bound their sum by $h-e$. This permits
skipping a run. Indeed on ticks one through four the seven/nine
control reads $0110$ versus $0000$.

With $m$ the larger order, I checked the length split at $0.52m^2$
for adjacent periods and $0.472m^2$ for larger gaps. At gap two,
pairing the first and last halves of $b$ full long blocks gives
the factor $2\lfloor b/2\rfloor$ even on phase wrap. For gaps
of at least three the first crossing of one third uses the
smaller step. In the shorter range with $0.3\le q/m\le0.486$,
the concave quadratic margin exceeds $0.0068m^2$ before a loss
below $1.5m$. At $m\ge600$ this is positive. At smaller periods
$6\max(m,8)^2$ is covered by both length hypotheses in the proof.
For $q<60$ the all-budget cutoff covers $24(H+1)^2$ because
$H<1800$. The previous [fixed-error and density bounds](walls-pulse-duration.md)
then apply in their respective ranges.

Thus the maximum of the adjacent duration and $8t+7$ is exact
for $K\ge3000$ with $1000t\ge59K^2$, and for every budget at
$K\ge77{,}760{,}000$. At $K=8,t=3$ the four/eight witness needs
31 ticks against the adjacent 29. For an independent check I
compared bit-packed prefixes directly, with no phase quotient,
on 765,257 distinct-order candidate pairs through order 24.
All 1,105 cases at $8\le K\le24$ and $0\le t\le64$ separated at
the proposed length and had a collision one tick earlier. I also
summed interval overlaps for 138 adjacent placements at cutoffs
3000–3002 and 5998–6000. Each went from $2t$ to $2t+1$ errors
on the predicted tick. Extending the expression to every $K\ge8$
remains open.

## Verification and replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/continuation/RealJet.lean
caffeinate -i lake env lean --run scripts/physics/HiddenLocation.lean
caffeinate -i lake env lean --run scripts/plates/HiddenLocationPlate.lean --check
caffeinate -i lake env lean --run scripts/walls/EdgeCrossover.lean
~~~

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with the [public root kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) :=
    m.toString.startsWith "TDCSG.Continuation.RealJet" ||
    m.toString.startsWith "TDCSG.Physics.HiddenLocation" ||
    m == `TDCSG.Walls.EdgeCrossover
~~~

The library and all 23 example modules built in 11,782 jobs. The
20 unused-tactic warnings came from the existing eightfold and
twelvefold critical-radius files. All 4,654 self-tests passed.
The engine checked 16 animations with zero errors and no labels
closer than three pixels. Fresh clients imported `TDCSG` and
the three topic modules separately. They tested recovery of a
period-one table from a residue and a period-three table from a
fixed mean, fixed last entry and one reading at a third. The
period-five test used nine readings at three quarters. The clients
also checked recovery of an off-diagonal entry between two of six
rows, the order-eight certificate at lengths 30 and 31, empty
prefixes and the skipped run.

All four scripts passed. The real-jet script checked 4,986
weighted sums and the two sixfold laws. The two occupation scripts
verified the crop and held-out totals and the stored SVG. The
duration sweep visited 551,017 phase representatives across 445
cutoff and budget combinations through order 64.

| Topic | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Continuation | 50 | 11 | 1 | 1 | 1 |
| Physics | 12 | 40 | 1 | 1 | 1 |
| Walls | 12 | 7 | 0 | 0 | 0 |

All 138 roots across eleven modules passed `#check` and
`#print axioms`. I matched each exported name and kind.
Lean 4.36.0 accepted the 351,019,267-byte export from an empty
environment using the default kernel. The closure contained
39,626 theorems, 10,373 definitions, 983 inductive types, 1,095
constructors, 985 recursors and five opaque constants. The only
axioms were `propext`, `Classical.choice` and `Quot.sound`.
The eleven modules and four scripts contain no proof placeholders,
native decision shortcuts or new axioms. I parsed the eleven project
roles, checked 966 local links including 61 anchors, and compared
the portable goal byte for byte.
