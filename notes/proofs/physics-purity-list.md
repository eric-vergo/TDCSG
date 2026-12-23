# The size of a finite classical preparation at the purity edge

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Fix physical coherent-state amplitudes in $\mathbb C=\mathbb R^2$ and
write $t$ for mean photon number, $T=3t$ and $R=\sqrt T$. For a finite law
$\mu=\sum_{i=1}^N w_i\delta_{z_i}$ assume $w_i>0$, $\sum_iw_i=1$ and
$\sum_iw_i|z_i|^2=t$. Its purity is
$$
 E(\mu)=\iint e^{-|z-w|^2}\,d\mu(z)d\mu(w).
$$
Write $Q_t$ for the least purity at that photon mean among all quantum
states. A family of finite classical laws with
$E(\mu)-Q_t=O(T^{-5/2})$ requires $\Omega(T\log T)$ entries with freely
chosen weights and $\Omega(T^{3/2})$ with equal weights. The two bounds
are attainable in order, with an absolute constant in the gap estimate
in each construction. In a lower bound that assumes
$E(\mu)-Q_t\le M T^{-5/2}$, the large-$T$ threshold and the equal-list
constant may depend on $M$. For a numerical tolerance coefficient fixed
in advance, feasibility depends on its relation to the optimum. The
[continuous edge problem](physics-heat-records.md#what-purity-alone-can-certify)
gives that coefficient for unrestricted classical mixtures.

The proof below covers all real sufficiently large $T$, includes
repeated entries in the lower estimates, and gives distinct sites in
the constructions. All assertions are for free planar sites.
[Lean entry point](../../TDCSG/Physics/PurityList.lean) ·
[Reproduction](../../scripts/physics/PurityList.lean)

## Reference trial and the energy norm

Write $\nu$ for the law of density
$p_+(z)=2(R^2-|z|^2)_+/(\pi R^4)$ and set $p(z)=2(R^2-|z|^2)/(\pi R^4)$.
In polar coordinates the radial density is
$$
 f(r)=4r(R^2-r^2)/R^4,\qquad 0\le r\le R.
$$
Equivalently $|z|^2$ has density $2(T-u)/T^2$ on $0\le u\le T$.
This gives mass one, mean squared radius $t$ and
$\|p_+\|_2^2=4/(3\pi T)$. Put $G(z)=e^{-|z|^2}$ and
$H_a(z)=a e^{-a|z|^2}/\pi$. Completion of the square gives
$H_2*H_2=H_1$. For a finite signed real measure $\delta$, Fubini
therefore gives $E(\delta)=\pi\|H_2*\delta\|_2^2$. Alternatively, with
$\widehat\delta(\xi)=\int e^{-i\xi\cdot z}\,d\delta(z)$, one has
$$
 E(\delta)=\frac1{4\pi}\int e^{-|\xi|^2/4}
                 |\widehat\delta(\xi)|^2\,d\xi.
$$

Convolving the full quadratic gives
$q(z)=G*p(z)=2(R^2-1-|z|^2)/R^4$. On the disk, for $d(z)=R-|z|\ge0$,
$$
 0\le G*\nu(z)-q(z)\le C R^{-3}e^{-c d(z)^2}.                 \tag{1}
$$
The difference integrates the negative part of $p$ over $|y|>R$.
There $|y-z|\ge d(z)$ and
$|y|^2-R^2\le |y-z|(2R+|y-z|)$. Gaussian tail integration gives (1).
Also $\int e^{-c d^2}d\nu=O(R^{-2})$ since
$f(r)\le 8(R-r)/R^2$. Integration of $q$ gives
$$
 E(\nu)=\frac4{3T}-\frac2{T^2}+O(T^{-5/2}).                  \tag{2}
$$

For completeness, the photon optimum has the same first two terms.
Dephasing in the number basis cannot increase the squared
Hilbert–Schmidt norm, and preserves the photon mean. The diagonal
optimum has $q_k=b(u-k)_+$ with mass one and mean $t$. At a given $u>1$
normalization fixes $b$. The mean varies continuously and strictly
increases on successive integer intervals by the formulas below,
from zero to infinity. Expanding the square against any other
probability sequence $r_k$ of mean $t$ gives the exact excess
$\sum_k(r_k-q_k)^2+2b\sum_k(k-u)_+r_k$, proving optimality.
Choose $u=n+\theta$, $n\in\mathbb N$ and $0<\theta\le1$. Summing
powers of the integers over $0,\ldots,n$ gives
$$
 T=\frac{n(n+3\theta-1)}{n+2\theta}
   =u-1+\frac{2\theta(1-\theta)}{n+2\theta},
 \qquad
 b=\frac2{(n+1)(2u-n)}.
$$
Thus $u=T+1+O(T^{-1})$, $b=2T^{-2}-6T^{-3}+O(T^{-4})$ and
$Q_t=b(u-t)=4/(3T)-2/T^2+O(T^{-3})$. This supplies the reference estimate
$E(\nu)-Q_t=O(R^{-5})$ directly.

For any two classical laws of mean $t$ their average is also classical.
In particular $E((\mu+\nu)/2)\ge Q_t$. The quadratic midpoint identity
then gives
$$
 E(\mu-\nu)
 =2E(\mu)+2E(\nu)-4E((\mu+\nu)/2)=O(R^{-5})                 \tag{3}
$$
whenever $E(\mu)-Q_t=O(R^{-5})$. This implication also holds when
$\mu$ has mass outside the reference disk.

## Adjustable weights

### Lower bound

Take $K^2=6\log T-4\log\log T$. By (3),
$\int_{|\xi|\le K}|\widehat{\mu-\nu}|^2\,d\xi=o(T^{-1})$.
Plancherel gives $\|\widehat\nu\|_2^2=16\pi/(3T)$, so
$$
 \int_{|\xi|\le K} |\widehat\mu|^2\,d\xi
 \ \le\ \frac{16\pi}{3T}+o(T^{-1}).
$$
Let $B$ be the frequency disk of radius $K/2$ and
$A=\mathbf 1_B*\mathbf 1_B/|B|$. Then $0\le A\le\mathbf 1_{|\xi|\le K}$,
$\int A=|B|$, and
$$
 \int A(\xi)e^{-i\xi\cdot z}\,d\xi
   =\frac1{|B|}\left|\int_B e^{-i\xi\cdot z}\,d\xi\right|^2\ge0
$$
by symmetry of $B$. In the finite pair expansion all weighted entries
contribute nonnegatively. Keeping the diagonal gives
$$
 |B|\sum_iw_i^2\le\frac{16\pi}{3T}+o(T^{-1}),\qquad
 N\ge (9/32-o(1))\,T\log T.
$$
The second inequality uses $1\le N\sum_iw_i^2$. The first also
bounds individual weights and applies to the representation with any
coincident sites merged.

### Upper bound

Match the real planar moments of $\nu$ up to total degree
$m=\lceil C R\sqrt{\log T}\rceil$, with $C$ an absolute large constant.
The evaluation vector of the nonconstant monomials has compact image on
the disk. Its $\nu$-mean lies in the convex hull, by approximation by
finite averages and compactness of the convex hull in finite
dimension. Carathéodory gives at most $(m+1)(m+2)/2$ sites with positive
weights after discarding zeros and merging coincidences. This is the
compact-support case of
[Tchakaloff's cubature theorem](https://arxiv.org/abs/math/0502473).
The matched moments include mass, the center and $|z|^2$.

There is also an explicit tensor construction. Put $u=r^2/T$ so
the radial probability is $2(1-u)\,du$ on $[0,1]$. On each radius
use the same regular $(m+1)$-gon. Its angular average is exact on
the restrictions of all monomials of degree at most $m$, including
the vanishing odd degrees. For an even degree $2k$ its angular
average is a constant times $u^k$. Apply the $n$-node Gauss–Legendre
rule on $[0,1]$ to $2(1-u)u^k$ with
$2n-1\ge\lfloor m/2\rfloor+1$, absorbing $2(1-u)$ in the weights.
All nodes are interior and all weights are positive. This gives the
same order of support and the same Fourier estimate.
[NIST on Gaussian quadrature](https://dlmf.nist.gov/3.5.v)

On $|\xi|\le 5\sqrt{\log T}$, the Taylor error for $e^{-i\xi\cdot z}$
through degree $m$ is at most $(|\xi|R)^{m+1}/(m+1)!$ by the integral
remainder on the real parameter. Taking $C$ large bounds the
discrepancy of characteristic functions by $O(T^{-4})$ on this disk.
Outside it the two functions are bounded by one individually and
$\int_{|\xi|>5\sqrt{\log T}} e^{-|\xi|^2/4}\,d\xi
=4\pi T^{-25/4}$. The Fourier formula gives
$|E(\mu)-E(\nu)|=o(T^{-5/2})$ directly. The construction uses
$O(T\log T)$ sites without needing a density or a shell bound for the
continuous classical optimizer.

## Equal weights

### The diagonal in an annulus

Suppose (3) holds and
$\|H_2*(\mu-\nu)\|_2\le M_1 R^{-5/2}$. By convolution with $H_2$
the same bound holds for $H_1$ in place of $H_2$. Fix a large constant
$D>4$ depending on $M_1$ and use strips parameterized by $d(z)=R-|z|$,
extended to negative values outside the disk. Put
$$
 A=\{D\le d\le2D\},\quad B=\{D/2\le d\le5D/2\},\quad
 B'=\{D/2-1\le d\le5D/2+1\}.
$$
For $R\ge10D$, $\operatorname{area}(A)\asymp DR$. On $A$,
$H_2*\nu\ge cD/R^3$ by integrating over a unit disk about the
evaluation point. Both $H_1*\nu$ and $H_2*\nu$ are $O(D/R^3)$ on
$B'$ since $p_+(y)\le C R^{-3}(d(z)+|y-z|)_+$ there. Cauchy–Schwarz
bounds the smoothed discrepancy integrated on $A$ by
$O(M_1\sqrt D/R^2)$. Hence
$\int_A H_2*\mu\ge c'D^2/R^2$ for large enough $D$, and
$\int_A H_1*\mu=O((D^2+M_1\sqrt D)/R^2)$.

For $x\in A$ and $y\notin B$, $|x-y|\ge D/2$ by the Lipschitz bound for
$d$. Therefore $H_2(x-y)\le2e^{-D^2/4}H_1(x-y)$.
The part of $\int_A H_2*\mu$ due to centers outside $B$ is at most
$2e^{-D^2/4}\int_A H_1*\mu$, and the contribution from inside $B$ is
at most $\mu(B)$. Consequently $\mu(B)\ge c''D^2/R^2$.
On the other hand,
$$
 c_0\sum_{i:z_i\in B}w_i^2
 \le\int_{B'}(H_2*\mu)^2
 \le 2\|H_2*(\mu-\nu)\|_2^2+2\int_{B'}(H_2*\nu)^2
 \le C_{D,M_1}R^{-5}.
$$
The lower estimate keeps the positive diagonal terms on the unit disk
about each listed center in $B$, with
$c_0=\int_{|x|\le1}H_2(x)^2\,dx>0$. In an equal list the sum is
$\mu(B)/N$. Thus $N\ge c_{M_1} R^3$. Globally $E(\mu)\ge1/N$ would
only give $N\gtrsim R^2$. The stronger estimate depends on localizing
where the reference density is small and retaining the diagonal
there.

### Exact masses and cubic radial moments

Take $L=\lceil R^3\rceil$. Fix a small positive $\epsilon<1$, a large
positive integer $j\ge3$ and a fixed $D\ge2$. The constants are
independent of $R$. Let $F(r)=\int_0^r f(s)\,ds=1-(1-r^2/R^2)^2$.
The core radius $a_0$ is determined by $F(a_0)=j/L$, so
$a_0\asymp\sqrt{j/R}$. Replace this core by its mass on one regular
$j$-gon at radius the square root of the mean of $r^2$ over the core.
Each node has weight $1/L$.

Build bands from inside out. At the current endpoint $a\ge a_0$,
write $d_a=R-a$. While $d_a\ge D$, put
$$
 h_0=\frac{\epsilon}{\sqrt{1+d_a}},\qquad
 m=\left\lfloor\frac L3 \int_a^{a+h_0} f(r)\,dr\right\rfloor,
 \qquad \int_a^{a+h} f(r)\,dr=\frac{3m}{L}.
$$
On $[a,a+h_0]$ the density is comparable to $f(a)$ because
$h_0/a$ and $h_0/d_a$ are uniformly small. Indeed
$a\sqrt{1+d_a}\gtrsim\sqrt j$ if $a\le R/2$, and is at least
$R/2$ otherwise. The floor's argument is comparable, with fixed
factors, to
$\epsilon a\sqrt{1+d_a}$ since
$f(a)=4a\,d_a(R+a)/R^4$. Taking $j$ sufficiently large after fixing
$\epsilon$ makes that argument at least two, so $m\ge1$,
$m\asymp a\sqrt{1+d_a}$ and $h\asymp h_0$. All comparisons allow
constants depending on the fixed choices. Each step consumes an
integer number of entries and has positive width. It must stop, with
a remaining width between $D-\epsilon$ and $D$, since each band starts
at inward distance at least $D$ and has width at most $\epsilon$.
The remaining mass is an integer multiple of $1/L$ of order $R^{-2}$.
Put that mass on one regular polygon of the remaining number of
entries, at the root mean square radius of this outer band.

On an ordinary band let $r$ have the conditional radial law and
normalize by its own mean and the geometric half-width:
$u=2(r-\mathbb E r)/h$. The logarithmic derivative of $f$ has absolute
value at most $1/a+2/(d_a-h_0)$ on the band. Hence the normalized
density in midpoint coordinates differs uniformly from the uniform
density by as small a fixed relative error as desired by taking
$\epsilon$ small and $j$ large. The mean shift in half-width units is
then small, and the second and third moments of $u$ are close to
$1/3$ and zero. Call them $v$ and $s$.

For any $3/10\le v\le2/5$ and $|s|\le1/20$, the polynomial
$u^3-3vu/2-s$ has signs $-,+,-,+$ at $-7/8,-1/2,1/2,7/8$.
It has three distinct real roots. Newton's identities give mean zero,
mean square $v$ and mean cube $s$, as checked in
[Lean](../../TDCSG/Physics/PurityListMoments.lean). For the uniform
moments the roots are $0,\pm1/\sqrt 2$, strictly in the interval.
The sign test leaves a margin of $1/8$ to the endpoints. This
margin absorbs the small shift from midpoint to mean coordinates, so the
three physical radii are strictly inside their band. Each radius
carries a regular $m$-gon, for $3m$ sites per band. The radial
quadrature preserves every polynomial of degree at most three.
Together the bands and the two exceptional polygons give exactly
$L$ sites and the second moment is exactly $t$. The count $m$ can
be kept at least two throughout by the choice of $j$. Then every
polygon is centered, as is the entire list.

### Error of the equal list

All estimates below use normalized Gaussians. Constants may change
when a wider Gaussian is used. For the smoothed discrepancy use
$H_2*(\mu-\nu)$. On each ordinary band first discretize the radial
law with continuous uniform angle, then use each polygon. In the
radial step Taylor's theorem to degree three gives an error kernel
bounded by $C h^4$ times the angular mean of a wider Gaussian. In
fact, the fourth radial derivative is a polynomial of degree at most
four in the displacement times a Gaussian, so it is bounded by a
wider Gaussian. All radii in the band are within one, and the
resulting bound can be integrated against the original radius and
angle. This uses $|x-r_1\theta|^2\ge |x-r_2\theta|^2/2-1$ for
$|r_1-r_2|\le1$ and $|\theta|=1$.

For the angular step let $b(\theta)=H_2(x-r(\cos\theta,\sin\theta))$.
Integration by parts bounds its $k$-th Fourier coefficient by
$|k|^{-4}$ times the mean absolute fourth derivative. The regular
$m$-gon keeps only modes divisible by $m$, so its error is at most
$2\sum_{\ell\ge1}\ell^{-4}$ times $m^{-4}$ times that derivative
mean. This is the Fourier argument for the periodic trapezoidal rule.
See [Trefethen and Weideman](https://doi.org/10.1137/130932132).
Chain differentiation gives the pointwise bound
$C(r+r^4)$ times a wider Gaussian, since each derivative of the
circle parametrization contributes a factor $r$, and the Gaussian
derivatives can be bounded by a wider Gaussian. Consequently for
bands starting at $a\ge1$ the angular error has the same bound as
the radial error, using $(r/m)^4=O((1+d_a)^{-2})$.
The radial contribution on all ordinary bands has the same bound
since $h^4=O((1+d_a)^{-2})$.

Multiplying these bounds by the original masses and summing, the
pointwise error from these terms is bounded by
$C H_c*\rho(x)$ for some $c>0$, where
$\rho(y)=R^{-3}(1+d(y))^{-1}\mathbf 1_{|y|\le R}$.
Indeed $p_+(y)\le C(1+d(y))R^{-3}$ there. Since
$$
 \|\rho\|_2^2\le C R^{-6}R\int_0^R(1+d)^{-2}\,dd
 \le C R^{-5},
$$
Young's inequality bounds their squared $L^2$ error by $C R^{-5}$.

On bands starting at $a<1$, their radii $r$ are comparable to $a$ and
are bounded by two, and $m\asymp a\sqrt R$. The angular error per unit
band mass is at most $C R^{-2} a^{-3}e^{-c|x|^2}$ by the derivative
bound. Integrating against $f(r)\le C r/R^2$ from $a_0$ to two bounds
the aggregate by
$C R^{-4}a_0^{-1}e^{-c|x|^2}=O(R^{-7/2})e^{-c|x|^2}$.
The core mass itself is $O(R^{-3})$, so its discrepancy has $L^2$
norm $O(R^{-3})$ by convolution with the Gaussian.

For the outer band, each point of the continuous band within any
unit square has density $O(R^{-3})$. The polygon has
$\Theta(R)$ sites on a circle of radius $R-O(1)$, so adjacent sites
have chord length bounded below. In any unit square it puts mass
$O(R^{-3})$ by this separation. For either band measure $\sigma$,
summing the Gaussian upper bounds over unit squares gives
$\|H_2*\sigma\|_\infty=O(R^{-3})$. Its $L^1$ norm is
$\Theta(R^{-2})$ by mass preservation. These bounds give squared
$L^2$ error $O(R^{-5})$ also for the exceptional outer band. Thus
$$
 E(\mu-\nu)=\pi\|H_2*(\mu-\nu)\|_2^2=O(R^{-5}).
$$

The cross term requires a separate estimate. Because mass and second
moment agree, $\int q\,d(\mu-\nu)=0$. By (1) the absolute cross term
is bounded by $C R^{-3}\int e^{-cd^2}\,d(\mu+\nu)$. Each band
replacement stays within a fixed radial displacement of its original
radii, including the core and the final band. Thus its integral of
$e^{-cd^2}$ is bounded by a fixed multiple of the integral of
$e^{-c d^2/2}$ over the original band. Summing gives $O(R^{-2})$.
Expanding the energy around $\nu$ now gives
$E(\mu)-E(\nu)=O(R^{-5})$ and completes the upper bound.

This construction uses low-degree local equal-weight rules.
General equal-weight polynomial quadratures are studied by
[Gilboa and Peled](https://arxiv.org/abs/1507.01505). Here the degree
three rule gives the needed local cancellation without requiring
global polynomial exactness for equal lists.

## Scope, checks and next tests

A list with weights $w_i$ corresponds to the coherent density matrix
$\rho=\sum_i w_i|z_i\rangle\langle z_i|$. The Gram matrix of the
columns $\sqrt{w_i}|z_i\rangle$ has the same positive spectrum as
$\rho$ by the two products of the column map and its adjoint.
The overlap product is $e^{-|z_i-z_j|^2}$, and the mean photon
number of a coherent state is $|z_i|^2$. In number coordinates
the probabilities are Poisson with that mean. Thus the physical
normalization is exact. A calibrated equal disk list with unit
mean squared radius uses $z_i=\sqrt t\,Z_i$, producing its heat
reading at intensity $t$ and mean photon number $t$.

The Lean modules verify the moment rule, the pointwise and integrated
Gaussian square completion, preservation of the positive diagonal,
finite local Cauchy–Schwarz, and the weighted Gram and heat-list
identities.
The signed-measure convolution, asymptotic estimates and annulus
construction above are written proofs. The script checks the
finite statements, shows their axioms, and exercises the rounded
band construction. It uses $8R^3$ equal entries, $j=64$, $D=2$
and $\epsilon=0.4$. Its floating point scaled gaps $R^5(E-Q_t)$
are $3.173507$, $2.376018$ and $2.398385$ at $R=8,12,16$. The script
rounds the band counts down in floating point and checks the total
entry count exactly. It tests the first three centered radial moments
and the global photon mean numerically. The angular
average uses the least common multiple of the two polygon sizes
with a cap at 256. For $R\le16$ each discarded Fourier coefficient
is at most $\exp(512(\cosh(1/4)-1)-|k|/4)$ by a shift of the
analytic integrand through imaginary angle $1/4$. For $|k|\ge256$
this makes the cap negligible at displayed precision.

As a separate calculation at $R=8$, integrate the cubic radial
density symbolically in each band's midpoint coordinates, solve
the Newton cubic by its trigonometric formula and directly sum the
8,386,560 unordered Cartesian pairs. The photon mean is
$21.333333333333332$ and the scaled gap is $3.1735071884$.
The sparser choice $L=R^3$ with $j=12$ gave a scaled gap around
$610$ at $R=8$. An absolute multiplier in the equal-list budget can
matter considerably for the gap at moderate energy.

A separate weighted calculation uses $M=\lceil6R\sqrt{\log T}\rceil$
angles and $\lceil M/4\rceil+1$ Gauss–Legendre radii, with
$|z|=R\sqrt u$ at each radial node $u$. It gives respectively
$2548$, $6762$ and $13166$ sites with scaled gaps $1.094821$,
$1.228197$ and $1.296525$ at the same three radii. Doubling both
quadrature orders changes each scaled gap by less than
$2\times10^{-11}$ in this computation. These tests diagnose the
construction and its normalization at finite energy.

The lower bounds constrain the size of a preparation family at one
calibrated energy and gap scale. They do not reconstruct its spatial
law or angle distribution from purity. Identical pair histograms
of normalized coherent lists can persist at all intensities while
other cyclic traces or the vacuum probability distinguish the
mixtures. Repetition also changes the nominal count without
changing the law. For distinct equal sites the entire pair histogram
already gives their count from its zero mass.
[Heat record ambiguities](physics-heat-records.md)

The uniform-density radius rule needs the middle node and
$\pm1/\sqrt 2$ in half-width units. A two-point equal-weight rule would leave
only one degree of freedom after centering and cannot treat a
nonzero third moment near the uniform law. Global energy or
bare frequency-diagonal estimates alone miss the stronger
equal-list obstruction because they allow their error budget to be
spent near the rim. For the equal upper bound a bare
$L^2$ discrepancy estimate is also insufficient for the cross
term. The quadratic subtraction and explicit edge decay in (1)
supply the missing order. The number of strictly active disk
visits needed to realize a preparation and the number of
radial shells of an exact continuous optimizer are separate questions.

A next test is to repeat the approximation around the compact
perturbations of the triangular edge proposed for the sharp constant.
In the equal case, the edge itself then competes with mass quantization
and angular discreteness. The present upper estimate gives no
near-optimal constant or bound on the excess over $J_*$. A second
test is to compare the lower constants with a numerical optimization
of finite positive weights and of the edge polygons at a fixed photon
mean. The most direct Lean extension is the positive diagonal under
restriction to a measurable strip and the convolution identity for
finite signed measures.
