# Recognizing fivefold and sevenfold circles from pair distances

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a finite tuple of complex sites, an average is uniform over its
indices. A pair average uses all ordered pairs, including the diagonal.
Center the tuple and scale it to RMS radius one. Write
$D=|Z-W|^2$, $f_k=\mathbb E T_k(1-D/2)$, $\mu_k=\mathbb E Z^k$ and
$V=\mathbb E(|Z|^2-1)^2$. A regular tuple is a reindexing of all powers
of a primitive $N$th root multiplied by one unit complex number.

Here RMS means root mean square about the centroid. The original
radius must be positive to perform this normalization. The finite
statements allow repeated sites. For a folded weight $w$ put
$a(n)=\mathbb E[w(D)T_n(1-D/2)]$.

1. $\mathbb E D=2$ and $f_2=V+|\mu_2|^2$. On the unit circle,
   $f_k=|\mu_k|^2$ for every $k$.
2. At five, $f_2=0$ characterizes the regular pentagon. At seven,
   $f_2=f_3=0$ characterizes the regular heptagon. The canonical
   continued value corresponds to the finite readings $f_2$ and
   $-\omega f_2-\omega^2 f_3$, respectively.
3. For the folded fivefold weight $D(3-D)$, the coefficients at
   positive indices satisfy $1+a(1)+a(2)+a(3)=\mathbb E[D(D^2-5D+5)^2]/2+2 f_2\ge0$,
   with equality exactly on the regular pentagon.
4. For the folded sevenfold weight $2(T_1+\omega T_2+\omega^2 T_3)$,
   where $\omega$ is a primitive cube root, the first two coefficients
   agree with $(1,\omega)$ exactly on the regular heptagon.

## Finite proof

[ChordObserverBasic.lean](../../TDCSG/Walls/ChordObserverBasic.lean)
expands the squared chord using $r_i=|Z_i|^2$, $s_i=r_i-1$ and
$A=Z_i\overline{Z_j}$. The Chebyshev argument is
$(A+\overline A-s_i-s_j)/2$. In twice its second Chebyshev mode,
the linear-in-$s_i$ cross terms have a centered factor, the mixed
quadratic radius term has mean zero, and the two pure radius terms
contribute $2V$. The conjugate squares contribute $2|\mu_2|^2$,
while $2\mathbb E|A|^2-2=0$. On the unit circle $A^{-1}=\overline A$
and the reciprocal-power Chebyshev identity gives every $f_k$.

[ChordObserverRegular.lean](../../TDCSG/Walls/ChordObserverRegular.lean)
uses Newton's identities for the first $\lfloor N/2\rfloor$ elementary
symmetric functions. Conjugating the product of the sites in a subset
and multiplying by the full product yields the product on its
complement. All intermediate coefficients of the root polynomial
therefore vanish. The remaining binomial $X^N-b$ has $b\ne0$ and
simple roots, so the resulting tuple is a reindexing of a rotated root
system. No separate distinctness premise is needed for these finite
recognition results.

[ChordObserver.lean](../../TDCSG/Walls/ChordObserver.lean) uses the same
`chordMode`, `reading` and `chordWeight` as §7's multiplicative spectrum.
For the pentagon, Chebyshev product-to-sum gives
$1+a(1)+a(2)+a(3)=1-f_5+2f_2$. The fifth mode satisfies the pointwise
identity $1-T_5(1-D/2)=D(D^2-5D+5)^2/2$. For the heptagon, the
coordinates in the basis $1,\omega$ are

| Coefficient | Real coordinate | Coordinate of $\omega$ |
| --- | --- | --- |
| $a(1)$ | $1-f_4$ | $f_3-f_2-f_4$ |
| $a(2)$ | $f_3-f_5$ | $1+f_4-f_5$ |

The zero statistic in Lean is the finite value $-a(0)/2$.
Its analytic identification is a written argument. Set $x=e^{-u}$
for $u>0$ and take the **half** average
$$
 H(u)=\tfrac12\mathbb E[w(D)(P_x(D)-1)],\qquad
 P_x(D)=\frac{1-x^2}{(1-x)^2+xD}
       =\frac{\sinh u}{\cosh u-1+D/2}.
$$
Omit every zero-distance pair since both weights vanish there,
including at repeated sites. Each remaining denominator is positive
for real $u$ and the kernel is odd analytic near zero. Thus
$H(u)=-a(0)/2+O(u)$ there, and $H(u)=O(e^{-u})$ at infinity.
The integral of $u^{s-1}H(u)$ over $(0,\infty)$ converges for
$\Re s>0$. Taylor subtraction on $(0,1)$ continues it meromorphically,
with residue $-a(0)/2$ at zero, allowing a removable singularity.
Division by $\Gamma(s)$ leaves this value at zero.

For $0\le D\le4$ the Poisson expansion gives
$(P_x(D)-1)/2=\sum_{n\ge1}T_n(1-D/2)x^n$. If all contributing
pairs satisfy this bound, absolute convergence permits termwise
Mellin integration for $\Re s>1$, giving $\sum_{n\ge1}a(n)n^{-s}$
after division by $\Gamma(s)$.

If a contributing squared distance exceeds four, take the largest
such $D$ and write $D/2-1=\cosh h$ with $h>0$. Its mode is
$(-1)^n\cosh(nh)$. All pairs at that distance have the same
nonzero weight and every smaller distance contributes at a strictly
lower growth rate. Thus $a(n)n^{-s}$ fails to tend to zero for
every $s$. Both displayed weights are nonzero for $D>4$. At seven,
vanishing would require $T_1=T_2=T_3$, whereas $T_1<0<T_2$.
The rational kernel still defines the integral and the finite
coefficients refer to its expansion at $x=0$.
Neither the Mellin argument nor the stability estimates are Lean results.

## Exact first-coefficient counterexamples

For the five-site example with a collinear triple, take $(0,0),(0,\pm\sqrt{x}),(1,\pm\sqrt{y})$
with $x=(3110+10u)/10000$ and $y=(337+v)/10000$ for $|u|,|v|\le1$.
The unordered squared distances are $x,x,4x,1+y,1+y,4y$ and two
copies each of $1+x+y\pm2\sqrt{xy}$. Their powers sum as polynomials.
Substituting these sums in the fivefold $F,G$ below, exact expansion
of $250000^3 F$ gives coefficient $12739345593750$ at $v$, with
remaining coefficient one-norm $3479223468750$ and derivative
residual norm $46727406250$. The coefficient at $u$ in $250000^4 G$
is $-1423196590568750000$, with residual norm $281165291139062500$.
A continuous $v$-root of $F$ followed by a root of $G$ matches the
first two coefficients. The collinear triple excludes regularity.

For the seven-site circle example use the polynomial

$$
(z-1)z^3\big((z+z^{-1})^3+(z+z^{-1})^2
 -10(z+z^{-1})/3-29/9\big).
$$

The cubic takes the values $-5/9,1/9,-29/9,19/9$ at $-2,-1,0,2$.
It has one real root in each intervening interval. Each gives two
unit complex roots through $z+z^{-1}$, so together with $z=1$ there
are seven distinct sites. Expansion gives
$z^7-4z^5/3-8z^4/9+8z^3/9+4z^2/3-1$. Newton's identities give the
first four power sums $0,8/3,8/3,0$. The sites are centered and
RMS-one, $f_4=0$ and $f_2=f_3=(8/21)^2>0$. The first complex
coefficient is $1$ and the snapshot is irregular.

The following lower bounds concern consecutive positive coefficients,
starting at one. Both examples are legal words in closed interior disks
and in fact have strict slack at the stated radii. The computations use
centers $0,1$ before mapping by $z\mapsto2z-1$. Let
$a=e^{-2\pi i/N}$ and $t=a+a^{-1}$. A positive turn at $c$ takes the
coordinates $p+aq$ to $(c-q)+a(p+tq-c)$. For $|u|,|v|\le1$, use
these seeds and schedules.

| Order | $10^6p$ | $10^6q$ | Centers | Common radius at centers $-1,1$ |
| --- | --- | --- | --- | --- |
| Five | $1739456+5u$ | $-351795+5v$ | $1,0,1,0$ | $3.77$ |
| Seven | $1721272+5u$ | $-471439+5v$ | $1,1,0,1,0,0$ | $2.87$ |

For all unordered pairs, put $d_{ij}=\Delta p^2+t\Delta p\Delta q+\Delta q^2$,
$S_k=\sum_{i<j}d_{ij}^k$, $R=S_1/N^2$ and $L=N^2\cdot10^{12}$.
Here $R$ is the squared RMS radius before normalization and doubling.
The observed squared distances are $d_{ij}/R$. At five set

$$
 F=S_3-5RS_2+125R^3,\qquad G=4RF+50R^4-S_4+6RS_3-9R^2S_2.
$$

These equal $25R^3(a(1)-1)$ and $25R^4(3(a(1)-1)+a(2)+1)$.
At seven set

$$
 F=S_3-5RS_2+245R^3,\qquad G=S_4-8RS_3+20R^2S_2-735R^4.
$$

These equal $49R^3(f_2-f_3)$ and $49R^4 f_4$. To reproduce the
bounds, use rational coefficient arithmetic in $u,v$ and reduce the
coefficients by $t^2=1-t$ or $t^3=1+2t-t^2$. At five the positive
quadratic root lies in $(T,T+10^{-18})$ for
$T=0.618033988749894848$. At seven $t>1$, and the cubic is increasing
there. Opposite signs at $T$ and $T+10^{-26}$ bracket the root for
$T=1.24697960371746706105000976$. For every coefficient evaluate at
$T$ and add $|B|10^{-18}$ at five and $(|B|+3|C|)10^{-26}$ at seven
for $A+Bt+Ct^2$. For a coefficient one-norm, sum absolute values
including the error bounds. For a range on the box, keep the signed
constant and use the absolute sum of the nonconstant terms plus all
errors as radius.

Write $f=L^3F/10^{36}$ and $H=(8\cdot10^{13}L^3F-L^4G)/10^{50}$
at five. At seven write $f=L^3F/10^{37}$, $g=L^4G/10^{51}$,
$U=5(f-g)$ and $V=5g-4f$. Exact rational evaluation gives the
following outward-rounded bounds.

| Order | Residual | Coefficient one-norm less than |
| --- | --- | --- |
| Five | $f-4.415v$ | $2.638342$ |
| Five | $\partial_v f-4.415$ | $0.000168$ |
| Five | $H-1.192u$ | $0.192183$ |
| Seven | $U-1.889u$ | $0.291172$ |
| Seven | $V-2.094v$ | $0.129887$ |
| Seven | $\partial_v V-2.094$ | $0.000361$ |

At five, solve $f=0$ uniquely for $v$ at each $u$, using the strict
signs at $v=\pm1$ and strict monotonicity. At seven, solve $V=0$
in the same way. Each root is continuous as a function of $u$, by
compactness of the parameter interval and uniqueness. Along these
curves $H$ and $U$ respectively have opposite signs at $u=\pm1$.
An interior zero yields the proposed coefficient matches. The linear
changes of $(F,G)$ are invertible at both orders.

At five the squared distances lie in $(0.70,6.39)$ with $d_{01}<0.71$
and $d_{24}>6.38$. The squared RMS radius is greater than $1.67$ and
all adjacent squared distances are below $4.899402$. At seven the
squared distances lie in $(0.20,4.31)$ with $d_{56}<0.21$ and
$d_{15}>4.29$. The squared RMS radius lies in $(1.014,1.015)$ and
all adjacent squared distances are below $1.543838$. For a turn, the
adjacent squared distance divided by $2-t$ is the squared distance
from its center, so doubling the chart multiplies this test by four.
The maximum strict squared-radius bounds are below $3.77^2$ and
$2.87^2$ respectively. The ratios of longest to shortest squared
chords exceed eight and twenty respectively. Regular polygons at
these orders have ratio $(1+t)^2$, below three and six respectively.
All sites are distinct. Normalized squared chords are below four at
five, while at least one exceeds four at seven. The sevenfold witness
uses the polynomial extension. These certificates establish prefix
lower bounds at the given radii and every larger interior radius.
They do not determine the smallest radius admitting such a witness.

## Reading actual circles and rhomb directions

Fix a single order-five disk with exterior cutoff $R_0$ and seed at
radius $r>R_0$ about its center. Every iteration of its positive
letter fires and preserves $r$. From any anchor, the normalized
squared chord multiset is $0,d_s,d_s,d_l,d_l$, with
$d_s=3-\varphi$ and $d_l=2+\varphi$. Reversing the letter gives the
same multiset. The raw second moment recovers $r^2$ by dividing the
sum of its five raw anchor squared chords by ten. Using all unordered
pairs instead, divide the raw sum by twenty-five. The two weights are
$d_s(3-d_s)=\sqrt5$ and $d_l(3-d_l)=-\sqrt5$. For an independent real
odds parameter $x=e^{-u}\in(0,1)$ half the weighted anchor average is

$$
 \frac{\sqrt5}{5}\big(P_x(d_s)-P_x(d_l)\big)
 =\frac{x-x^2-x^3+x^4}{1-x^5}.
$$

The denominator product on the left is $1+x+x^2+x^3+x^4$. The
geometric series therefore has the even quadratic character at five
as its strictly positive coefficients. Mellin integration divided by
$\Gamma(s)$ gives $L(s,\chi_5)$ for $\operatorname{Re}s>1$ with this
calibration. One can obtain $u$ from a separate smooth disk odds
measurement at the seed, using $u=a(r^2-R_0^2)$ with slope $a>0$.
A thermal odds control and the Poisson readout are inputs to the
protocol. The actual hard orbit supplies the histogram.
[ChordObserverOrbit.lean](../../TDCSG/Walls/ChordObserverOrbit.lean)
checks the exterior iteration, the normalized histogram, the rational
identity, the step signs and the physical-to-internal squared lengths.

For the ordered orbit, step multiplication by $j$ is the permutation
of exponents $k\mapsto jk\bmod5$ when $j\ne0$. At $j=1$ it is the
identity, at $j=2,3$ it is a four-cycle, and at $j=4$ it is two
transpositions. The determinant at $j=0$ is zero from repeated
columns. The signs therefore coincide with $d_j(3-d_j)/\sqrt5$ on the
five sites, in either orientation. With the physical letter
$a=e^{\pm2\pi i/5}$, the signed Fourier first coefficient is
$a+a^{-1}-a^2-a^{-2}=\sqrt5$. Replacing the letter by its square
changes the first coefficient to $-\sqrt5$. In either case the
ratio of the coefficient at each positive power to the first is
the same periodic character. This comparison
uses the signed step lists only on the circular orbit.

The physical and internal projections use $\zeta^j$ and $\zeta^{2j}$.
In this star map the side and diagonal squares exchange, so the
weight flips sign. The induced map on length values is an involution,
while applying the underlying cyclotomic map twice conjugates the
complex coordinates. The golden length ratio and its two projections
are checked in [GoldenStep.lean](../../TDCSG/Walls/GoldenStep.lean).
The same substitution takes the direction $-\zeta^3=e^{i\pi/5}$ to
$-\zeta$, interchanging the acute $36^\circ$ and $72^\circ$ rhomb
angles. This relates the two distance classes to the Penrose direction
set. Tiling selection still uses windows and corner tests. A histogram
of circular chords supplies neither rhomb incidence nor markings.

## When a snapshot rules out switching

The written word application assumes $N\ge5$ consecutive, distinct
sites from $N-1$ actual positive equal-order letters at two distinct
centers. Every step fires. If all letters use the same center, their
snapshot is regular. Conversely, suppose it is regular with center
$C$ and normalize by its circumradius. Relative to the ideal rotation,
the error for each letter is one fixed translation. A nonzero shift
can connect at most two ideal sources to the circle, since it
intersects two unit circles. Two such contacts would have crossed
antipodal endpoints. At odd $N$ this makes at most one contact per
nonzero shift. At least one shift must vanish, since the path has
$N-1$ arrows. The changed arrows therefore have a common nonzero
translation. All targets outside their ideal successors are already
used except for the ideal successor of the final site. Translation
creates no finite cycles, so the changed ideal successors and that
extra target form one chain. Three distinct collinear circle points
are impossible, leaving at most one changed arrow. That change
would close a shorter cycle in the ideal cycle cut open at the final
site. A simple path through all vertices cannot do this.

At five or seven, the finite zero tests therefore recognize a pure
word under these hypotheses. The same is true of the sharp positive
prefix tests, with the mixed paths above witnessing the lower bounds.
This says which center labels can occur together in this consecutive
record. Sparse samples, hidden turns, inverses and arbitrary powers
fall outside the argument. Matching errors approaching zero exist for
mixed words when the seed and the allowed radius go to infinity.
For the closed interior model there is a positive separation in the
finite tests at any fixed common radius supporting mixed words. The
all-active seed sets are compact. A mixed affine schedule cannot have
zero RMS radius even in a limit, since a coincident tuple would have
to lie at both rotation centers. Each normalization therefore extends
continuously over that schedule's compact all-active set. The finite
criteria permit repeated sites and exclude vanishing readings even at
a collided tuple. Take minima over the finitely many mixed schedules.
This gives existence of a gap. For a quantitative version at matched
scale, the normalized RMS matching error $\delta$ satisfies the
written bound

$$
\delta\ge\frac{1}{4\sqrt N}
 \min\left(4\sin^2\frac{\pi}{2N},\frac{|1-a||A-B|}{R_{\rm rms}}\right).
$$

To see the separation of ideal directed chords, put $h=\pi/(2N)$.
Their lengths are $2\sin(2jh)$ for $0\le j\le\lfloor N/2\rfloor$.
Successive gaps $4\sin h\cos((2j+1)h)$ are at least $4\sin^2 h$.
Directions of nonzero chords are multiples of $\pi/N$ up to a common
offset by the difference formula for two roots. Equal lengths with
distinct directions are thus separated by at least
$4\sin(2h)\sin h$. A best matching changes each
normalized point by at most $\sqrt N\,\delta$, so each letter's
ideal displacement is constant if $4\sqrt N\,\delta$ is below
that term. The translation argument then forces all the ideal arrows.
The two actual displacements differ by $|1-a||A-B|/R_{\rm rms}$,
which bounds the remaining error. The next test is to make the gap
explicit directly in the measured coefficients at a given radius.

See the [independent review](referee-report-capacity-observer.md).
Run `lake env lean scripts/walls/ChordObserver.lean` for downstream examples
and axiom checks on the public imports.
