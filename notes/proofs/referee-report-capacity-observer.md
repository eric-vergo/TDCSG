# Independent review of the square capacity series and chord observers

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Both [natural boundaries](physics-square-boundary.md) hold for the
optimal projective dimensions. Lean proves the full-length estimate,
the two continuations and the obstruction to meromorphic germs at
every boundary point. The other three phase resolutions have written
analytic arguments. The [fivefold and sevenfold tests](walls-chord-observer.md)
in Lean accept repeated input sites and detect actual regular polygons.
The shorter-prefix counterexamples, consecutive-word criterion and
Mellin identification have written proofs.

## What is counted

[Readout](../../TDCSG/Physics/ActionReadoutQuotient.lean) tests all
pairs of words and all pairs of logical columns. The diagonal entries
of each cross Gram matrix agree and the off-diagonals vanish. Different
reported actions have orthogonal outputs and each word preserves the
input Gram matrix. Thus a single unknown word acts on all ordered
slots, without a protected side register. Erasure here concerns the
reported phase subgroup. Every physical slot arrives.

The [capacity formula](../../TDCSG/Physics/SquareCensusCapacity.lean)
divides each free rank by the restriction stabilizer order, takes
the minimum over all extensions and then the maximum over reference
strings. In the projective case the stabilizer has order 120 and
the extensions are all characters of the prescribed parity. Even
at a missing sector the minimum includes zero. In particular the
failed test at $C_k+1$ supplies a sector giving the lower estimate
on $C_k$. For the upper estimate the witness at a triangle vertex
is a full character. It need not be represented by any string.
[Identification](../../TDCSG/Physics/SquareCensus.lean) and the
optimum theorem give $C_k>0$ exactly for $k\ge9$.

I counted strings independently with state $(r,U)$. Here $r$ is the
vector of occurrence counts modulo four minus its first coordinate,
and $U$ is the set of sites used. Begin with a single empty string.
Appending site $i$ increments that coordinate, renormalizes $r$ and
adjoins $i$ to $U$. The total at step $k$ is $6^k$. Sum over
$|U|\ge3$ for each of the 512 characters of the matching parity,
retaining zeros. Group by the character on the erased subgroup,
compute the stabilizers by permuting with the two
[forward generators](../../TDCSG/Smoothing/SquareLiftWords.lean)
and their products, and apply the capacity formula. For signs use
$r\bmod2$, for order 64 use this vector and $\sum r_i\bmod4$.
The latter extra datum is evaluation on $(3,1,1,1,1,1)$ since
$r_0=0$. The 120 permutations act simply transitively on ordered
distinct triples. The counts through seventeen agree with the
[projective tests](../../TDCSG/Physics/SquareCensusSeries.lean)
and with the earlier [subgroup table](referee-report-census-correlation.md#four-allowed-label-resolutions)
where the ranges overlap.

| Slots | Projective | Signs | Order 64 | Planar |
|---:|---:|---:|---:|---:|
| 7 | 0 | 11 | 23 | 630 |
| 8 | 0 | 140 | 140 | 3360 |
| 9 | 52 | 720 | 1440 | 20160 |
| 10 | 402 | 6030 | 8280 | 117120 |
| 17 | 245313536 | 2453135360 | 4906270720 | 32479150080 |

## Two different continuations

Enumeration of the 1024 diagonals gives squared trace sizes
$0,4,8,16,20,36$ with multiplicities $200,450,240,72,60,2$.
For $2+4i$ the character in the inverse transform contributes
$i^{r_a+r_b-\sum r_j}$ at the two zero entries. Negation conjugates
and the scalar shift by two cancels against parity. This yields
$2\cdot6^k+4\Re(A(2+4i)^k)$ before division by 1024. The other
traces contribute at most $4^k$ after division. The short strings
cost at most $15\cdot2^k$ even at zero slots. Division by 120 and
integer rounding give the [uniform estimate](../../TDCSG/Physics/SquareBoundaryCapacity.lean)
with error $2\cdot4^k$. The minimizing directional forms use
$-\lvert\sin t\rvert$ on conjugate vertices. This sign matters when
the observer direction changes.

Write $\rho=\sqrt{20}$, $b=\rho/6$ and $\theta=\arg(2+4i)$.
For the angular series at $t e^{-2in\theta}$ each parity has
geometric weight tending to $1/2$ after multiplying by $1-t$.
In the odd progression the factor $e^{-2in\theta}$ is absorbed by
translating the angular variable. The normalized Fourier coefficient
of $|\sin x|$ at $2n$ is $-2/(\pi(4n^2-1))$ for $n\ge1$.
The two oblique phase factors at frequency two are
$(-21+20i)/29$ and $(-12+35i)/37$. Their powers have rational real
parts. Thus the constant 36 from the two vertical edges survives
in [every tested mode](../../TDCSG/Physics/SquareBoundaryObstruction.lean).
Since $e^{-2i\theta}=(-3-4i)/5$ has infinite order, every arc
contains a tested direction distinct from its center. A meromorphic
germ is analytic at sufficiently close distinct points. Its
normalized radial limit there must vanish. This is where the proof
excludes a pole at the target as well as analytic continuation.

The ordinary series agrees with its chart for $6|z|<1$.
The residual after subtracting both leading terms is analytic for
$4|z|<1$. The sole pole before $|z|=1/\rho$ comes from
$1/(61440(1-6z))$ and has residue $-1/368640$.
For the inverse powers the real logarithm applies to positive
dimensions from nine onward. Extending the summands by zero before
nine adds only finite corrections to the regular part. With $v=6^{-s}$
the error majorant uses $(2/3)|v|<1$, valid locally even at $|bv|=1$.
The factor $61440^s$ never vanishes. At $s_j=2\pi i j/\log6$ the
derivative of $1-v$ is $\log6$, giving residue $61440^{s_j}/\log6$.
Both tests concern punctured limits, independent of the convention
for division by zero. On the natural line the real part is negative,
so the multiplier $-2s$ cannot vanish. The local logarithm in
[the inversion](../../TDCSG/Physics/SquareBoundaryDirichlet.lean)
is taken near one. It takes interior points of the unit disk near
the marked direction to the right side of the line.

## Phase resolution changes the answer

Direct grouping of all normalized characters by restriction gives
15 and 10 minimizing-stabilizer restrictions for signs, and 30 and
20 for order 64, in even and odd parity respectively. Their scores
agree with the [envelope table](physics-square-boundary.md#other-erased-phase-groups).
At order 64 the two even families each contain 15 restrictions.
As $x=\cos t$ increases relative to $y=|\sin t|$, the four active
forms are $3x,-5x-8y,7x,-x-4y$. The change at $x=-2y/3$ is an
upward derivative jump of $4\sqrt{13}$. The changes at $x=-y,-y/2$
are downward by $8\sqrt2,4\sqrt5$. The cusp at positive $x$ has
downward jump 8. For signs that last jump is 16. The shared odd
envelope has downward jump 8 at negative $x$. At even frequencies
the rational cusp contribution survives the irrational oblique terms
even after weighting by the reciprocal stabilizers. This gives the
same natural circle. Both poles of the parity-dependent geometric
part survive since the stabilizers differ.

For inverse powers the geometric numerator at $\pi i j/\log6$ is
$(512K_0)^s+(-1)^j(512K_1)^s$. At zero it is two. Elsewhere
cancellation would require a rational logarithmic ratio, excluded
by the prime exponents of $3/2$ or $3/4$ against six. On the left
line the odd coefficient has a nonzero rational cusp term and an
irrational multiple of a rational number. In particular it is
nonzero. The two real Fourier coefficients cannot cancel after
scaling away from the discrete heights with real scale ratio.
The radial tests lift densely to every open height interval.
For planar readout the 120 free characters of each parity form
one orbit, all with amplitude $-1$. A short string admits a
nonidentity planar permutation fixing every site used, excluding
these characters. Eventually an order-one stabilizer wins uniformly.
The exact finite exponential formula on each parity then yields a
rational ordinary series. For the inverse series, truncating the
binomial expansion at degree $m$ gives a normally convergent
remainder where $b^{m+1}|v|<1$. Increasing $m$ covers the plane.

## Distance, signs and consecutive words

In the [finite recognition proof](../../TDCSG/Walls/ChordObserverRegular.lean)
normalization imposes centroid zero and mean squared radius one.
Vanishing $f_2$ forces every radius to be one and $\mu_2=0$.
At seven $f_3=0$ then kills $\mu_3$. The complementary elementary
symmetric sums vanish because all sites have unit modulus. The
binomial has nonzero constant term and simple roots, excluding
collisions in the conclusion. The [script](../../scripts/walls/ChordObserver.lean)
tests regular inputs and also tuples containing zero and repeated
pairs $\pm\sqrt{5/4}$ or $\pm\sqrt{7/6}$. They satisfy normalization
and fail recognition. In the heptagon prefix test, independence
of $1,\omega$ over the reals forces $f_4,f_5,f_3,f_2$ successively
to vanish. At five the squared polynomial penalty is nonnegative
even beyond squared diameter four.

Two normalizations are important. The centered Mellin integrand
uses **half** the weighted Poisson average after subtracting its
constant at $x=0$. Its limiting value at $u=0$ is $-a(0)/2$.
Zero-distance pairs vanish for both folded weights. Taylor subtraction
and exponential decay apply even for $D>4$, but then the series in
positive powers of $x$ can have radius less than one. Identification
with an absolutely convergent Dirichlet series for $\Re s>1$ uses
$D\le4$ on the contributing pairs. On a fivefold exterior orbit
the anchor sum is divided by ten. Multiplication by $0,1,2,3,4$
on the five indices gives determinant signs $0,+,-,-,+$.
The signed Fourier sum is $+\sqrt5$ at either physical orientation
$e^{\pm2\pi i/5}$ and $-\sqrt5$ at its square. The sign changes
when the star projection interchanges side and diagonal.
This comparison does not select a rhomb or constrain hidden turns.

I recomputed the [prefix counterexamples](walls-chord-observer.md#exact-first-coefficient-counterexamples)
using rational polynomials in the two seed coordinates and
$t=2\cos(2\pi/N)$. For the five-site collinear triple the two
dominant coefficients are $12739345593750$ and
$-1423196590568750000$, with residual norms $3479223468750$
and $281165291139062500$. For the seven-site circle the cubic
has roots in $(-2,-1),(-1,0),(0,2)$. The resulting power sums
through four are $0,8/3,8/3,0$. Neither configuration is regular.

For the actual paths, expanding the fivefold second equation directly
gives $550R^4-29R^2S_2+10RS_3-S_4$. At seven, the constant term in
$49R^4 f_4$ after substituting $S_1=49R$ is $-735R^4$.
Reduction by the quadratic and cubic relations and evaluation at
the lower endpoints of the stated rational brackets reproduced all
six coefficient bounds. In the article's row order the bounds rounded
up to seven decimals are $2.6383416,0.0001678,0.1921825$ and
$0.2911714,0.1298863,0.0003605$. These force existence of the
continuous root curve and a sign change along it. The argument
certifies an exact match without requiring a rounded seed to match.

I also evaluated $4((p-c)^2+t(p-c)q+q^2)$ **before** each turn,
using every seed in the box. The entries are strict upper bounds
in the physical chart with centers $-1,1$.

| Order | Chronological centers | Squared tests | Squared radius |
|---|---|---|---:|
| 5 | $1,-1,1,-1$ | $2.03916,10.14411,14.18097,3.58112$ | 14.2129 |
| 7 | $1,1,-1,1,-1,-1$ | $1.27390,1.27390,7.38796,8.20078,1.07316,1.07316$ | 8.2369 |

The raw squared RMS intervals before doubling lie inside
$(1.67147,1.67150)$ and $(1.01422,1.01425)$. All ten or 21 raw
pairs are distinct-site pairs with positive lengths. The extreme
squared-length ratios exceed eight and twenty. Only the second
path requires a normalized squared distance above four. At its largest
distance, $T_n(1-D/2)=(-1)^n\cosh(nh)$ with $\cosh h=D/2-1>1$.
All copies have the same nonzero weight, so this term dominates
every smaller distance. The associated ordinary Dirichlet series
diverges everywhere despite the well-defined Mellin integral.
The examples prove sharpness for consecutive prefixes starting
at one. They leave the minimum feasible radii open.

For a regular path of $N\ge5$ distinct consecutive sites the
ideal rotation permutes them cyclically. Each nonzero translation
of its targets can meet the ideal circle at most twice and at most
once for odd $N$, since two contacts give crossed antipodes.
Thus at least one center gives the ideal rotation. The changed
targets translate by the same nonzero vector. They must form one
chain ending at the unused ideal successor of the last vertex,
because there is only one such spare target and a translation has
no finite cycle. A line meets the circle at most twice, leaving
only one possible changed edge. It would close a cycle before
the last site. This excludes switching. At fixed interior radius
the mixed all-active seed sets are compact. Radius zero in the
normalization would require both centers to coincide. The finite
tests exclude even collided limits, giving a positive gap whenever
such paths exist. A next question is to bound this gap directly
in the measured coefficients.

## Replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/physics/SquareBoundary.lean
caffeinate -i lake env lean scripts/walls/ChordObserver.lean
~~~

The build completed 10,968 jobs including all 23 example modules.
The 20 unused-tactic warnings came from the existing order-eight
and order-twelve modules. Both scripts passed. All 4,654 self-tests
and 16 animation checks passed, with no label pairs below the
three-pixel threshold.
Fresh clients checked each type and its axioms through the
[physics](../../TDCSG/Physics.lean) or [walls](../../TDCSG/Walls.lean)
import and separately through [TDCSG](../../TDCSG.lean).
Direct inspection of the generated matcher for the diagonal base
produces Lean's auxiliary-declaration warning. The checker includes
that declaration. The clients also tested both sides of the
identification threshold, nonanalyticity at the ordinary pole and
the entire Dirichlet pole lattice, the residue at zero and analytic
germs at the positive real circle point and real line point.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) :=
    m.toString.startsWith "TDCSG.Physics.SquareBoundary" ||
    m.toString.startsWith "TDCSG.Walls.ChordObserver"
~~~

The 15 square modules contributed 123 theorems and 52 definitions.
The four observer modules contributed 43 theorems and 12 definitions.
All 230 public roots matched by name and kind in the 433,427,847-byte
export in format 3.1.0. The default Lean kernel accepted it from an
empty environment. It contained 46,907 distinct theorem names,
12,365 definitions, 1,167 inductive types, 1,273 constructors and
1,169 recursors. Both the printed dependencies and the decoded export
gave exactly `propext`, `Classical.choice` and `Quot.sound`.
