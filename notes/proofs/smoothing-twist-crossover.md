# Random twists through the change of rates

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

When the two decay rates approach one another, a single positive integral
interpolates between the two passage clocks. The signed gap that controls
the transition is a difference of **squared** radii at the near tangency.
At finite levels a correction for both tangencies improves the relative
error in the flux from order $1/R$ to order $1/R^3$ for pure exponential
tails. The clock based on enclosed area also gives a uniform first-passage
law for compact families of positive logistic twists. The moving cloud
interpolates between a stadium and a disk.

These are written results. [Lean](../../TDCSG/Smoothing/TwistCrossover.lean)
proves the signed Jacobian, the angular integral substitution given
the contour derivatives and signs, strict monotonicity and positivity,
the support bound and the two
geometric remainder bounds. The [kernel estimates](../../TDCSG/Smoothing/TwistCrossoverKernel.lean)
include a Gaussian squeeze and a varying-rate limit. The construction
of the actual contours, the uniform integral estimates and the random
path arguments below are written. The [downstream checks](../../TDCSG/Smoothing/TwistCrossoverCheck.lean)
include an exponential example and the axiom inventory.

## Exact flux

Use centers $0,1$, constant letter weights $p,q>0$ summing to one and
the [exterior conventions](smoothing-random-twist.md#hypotheses-and-exterior-coordinates).
Reflect to make both exterior angular speeds positive when their signs
agree. For squared distances $t,s$ write
$$
 P(t)=p\int_t^\infty\omega_0,\quad Q(s)=q\int_s^\infty\omega_1,\quad
 V=P+Q=e^{-\alpha u},\quad h=Q/V,\quad
 A=p\omega_0/V,\quad B=q\omega_1/V .
$$
Here $\alpha>0$, the angular speeds use radians and the area convention
is twice planar area. Assume continuous, strictly positive, integrable
speeds on a common exterior ray. At high levels the equations
$P(t)=(1-h)V$, $Q(s)=hV$ have unique exterior solutions for **every**
$0<h<1$, since $V$ is smaller than either tail at the cutoff.
Only realizable pairs contribute. Their abscissa and absolute ordinate are
$$
 x=(1+t-s)/2,\qquad y=\sqrt{(t-x^2)_+},\qquad v_+=\max(v,0).
$$
Both radii tend uniformly to infinity. For $t$ sufficiently large,
$s=t+1-2\sqrt t\cos\theta$ is increasing in $t$ at each angle.
The exterior contour is a single radial graph. Indeed start beyond a
common radius where both tails apply, then take $V$ below the minimum
of their sum there. Any realizable inverse pair lies on this graph by
the lower bound on $t$. Interior extensions of $u$ are bounded below
the thresholds used here.

The signed determinant of $(t,s)\mapsto(u,h)$ is $-AB/\alpha$.
In particular the absolute inverse Jacobian is $\alpha/(AB)$.
On the upper half plane the determinant from Cartesian coordinates
to squared radii is $4y$. The two halves together and the doubled
area give $dt\,d\theta=dt\,ds/y$ after folding. The second field
$Y=\omega_1(s)J(z-1)$ with $Jz=iz$ satisfies
$Yu=-2yABV/(\alpha q)$ on the upper half. Thus for $\rho=t_u$
at fixed angle and $\lambda_i=\omega_i/\int^\infty\omega_i$
with the appropriate lower endpoint,
$$
 \boxed{D(u)=\int_0^{2\pi}\rho\frac q{2p}(Yu)^2\,d\theta
 =\frac{2V^2}{\alpha pq}\int_0^1
       \lambda_0(t)\lambda_1(s)h(1-h)y\,dh.}                 \tag{1}
$$
The singular factor at either tangency cancels. To check (1) on
**each** level directly, put $k=1-\cos\theta/\sqrt t$. On its upper half
$$
 \rho=\frac{\alpha}{A+kB},\qquad
 -h'=-At',\qquad h'=-B(kt'+2y),\qquad
 h'=-\frac{2yAB}{A+kB}.
$$
Here primes differentiate in angle. Hence $h$ strictly decreases on
$(0,\pi)$, and substitution there gives (1) between $h(\pi)$ and
$h(0)$. Off that interval $y=0$. The integrand is positive in the
interior, so $D>0$. These are the derivative and sign inputs of
`diffusion_eq`, with $A=\lambda_0(1-h)$ and $B=\lambda_1 h$ regarded
as functions of $h$. The proof only requires the input derivatives
away from the two real rays.

The doubled enclosed area $S_{\rm area}(u)=\int_0^{2\pi}t\,d\theta$
also needs just one integral. Integration by parts gives
$$
 S_{\rm area}=2\pi t(h(\pi))+2\int_{h(\pi)}^{h(0)}
 \frac{\arccos(x/\sqrt t)}{\lambda_0(t)(1-h)}\,dh.           \tag{2}
$$
This uses $dt/dh=1/A$ and counts the full interior, including the core.

## One uniform approximation and a sharper correction

Let $0<\alpha\le\beta$ vary in a compact positive interval, with
$p,q,c_0,c_1$ bounded above and bounded away from zero. Assume
$\omega_i(v)=c_i e^{-\alpha_i v}(1+o(1))$ uniformly, where
$(\alpha_0,\alpha_1)=(\alpha,\beta)$. Define
$$
 a=\frac{\log(pc_0/\alpha)}{\alpha},\quad
 b=\frac{\log(qc_1/\beta)}{\beta},\quad
 R=\sqrt{u+a},\quad S=\alpha u/\beta+b,\quad
 d=S-(R-1)^2 .
$$
Thus $d$ is the gap $\Delta$ of the two-radius question. Put
$\eta(u)$ equal to the supremum of the absolute relative speed
errors for $v\ge c u$ with a fixed sufficiently small $c>0$,
for example one quarter of the ratio of the lower rate bound to
the upper. Integration preserves this bound on the relative tail
errors. Comparing the tails at $cu$ with $V$ first puts both
inverses above $cu$. Taking logarithms now gives
$$
 t=R^2+H/\alpha+O(\eta),\qquad
 s=S-\log h/\beta+O(\eta),\quad H=-\log(1-h),\qquad
 \lambda_i=\alpha_i(1+O(\eta)).
$$
For a positive logistic or cubic logistic family on compact parameter
ranges these errors are exponentially small in $u$.

Write $I=pqD/(2\beta V^2)$. Let
$$
 K_\beta(d)=\int_0^1 h(1-h)
  \sqrt{\left(d+\frac1\beta\log\frac{1-h}h\right)_+}\,dh.
$$
The following relative bounds are uniform as $u\to\infty$, including
when $I$ is exponentially small.
$$
 \begin{aligned}
 I&=\sqrt{R-d_+/4}\ K_\beta(d)\,[1+O(R^{-1}+\eta)],\\
 I&=\tfrac12\int_0^1 h(1-h)\sqrt{L_+ U_+}\,dh\ [1+O(R^{-3}+\eta)],\\
 X&=H/\alpha,\qquad
 L=d-\log h/\beta-(1-1/R)X,\qquad U=4R+2X/R-L .
 \end{aligned}                                               \tag{3}
$$
The second expression retains the fraction dependence of both
circle tangencies. In particular the two limits of integration
where it is positive can be found by monotone scalar solves.
Using the exact exponential radii $R^2+X,S-\log h/\beta$ in (1)
instead has relative error $O(\eta)$.

### A kernel with a Gaussian bound

Integrate the length of the interval $0<r<\sqrt{(d+\beta^{-1}
\log((1-h)/h))_+}$ first in $h$. Its upper fraction is $w/(1+w)$
where $w=\exp(\beta(d-r^2))$. Tonelli's theorem gives
$$
 K_\beta(d)=\int_0^\infty \frac{w^2(3+w)}{6(1+w)^3}\,dr,\qquad
 \frac{G}{(1+e^{\beta d})^3}\le K_\beta(d)\le G,\qquad
 G=\frac14\sqrt{\frac{\pi}{2\beta}}e^{2\beta d}.
$$
Indeed the primitive is $h^2/2-h^3/3$ and the integrand lies
between $w^2/[2(1+e^{\beta d})^3]$ and $w^2/2$. This is the
representation used by Lean. In the other direction
$K_\beta(d)=\sqrt d\, [1+O(d^{-2})]/6$ for $d\to+\infty$.
To see it write $\xi=\beta^{-1}\log((1-h)/h)$. The weight
$h(1-h)|dh|=\beta h^2(1-h)^2\,d\xi$ is even in $\xi$, has
mass $1/6$ and uniformly exponential tails. Expand the square
root for $|\xi|\le d/2$ through its odd first-order term and
bound the remainder by $C\xi^2/d^{3/2}$. The complement contributes
exponentially little. Continuity in $(\beta,d)$ on compact subsets
of the positive-rate domain follows by the same domination.

### Control near both moving endpoints

Here are details of the uniform errors in (3). With $r=\sqrt t$ put
$z=s-(r-1)^2$, $g=(r+1)^2-s=4r-z$. Then $y=\sqrt{z_+g_+}/2$.
Use subscripts $e$ for the pure exponential radii
$r_e=\sqrt{R^2+X}$ and $s_e=S-\log h/\beta$. Uniformly
$$
 |z-z_e|+|g-g_e|\le C\eta,\qquad
 0\le L-z_e=U-g_e=2(R+X/(2R)-r_e)\le X^2/(4R^3).
$$
The equality is exact. The remainder follows by rationalizing the
square root, as in `height_remainders`. Both $z_e$ and $L$
are strictly increasing in $\xi$, with derivatives
$1-h+(\beta/\alpha)h(1-1/r_e)$ and
$1-h+(\beta/\alpha)h(1-1/R)$. Each is at least $1/2$ for large $R$.
The complementary factors $g_e,U$ decrease with derivative at most
$-1/2$. This proves uniqueness of the two zeros for each pair
using their opposite infinite endpoint limits.

Put $m=\min(d,0)$, $v=\xi+m$, $W=e^{2\beta m}$. On the union
of the regions where any of $z,z_e,L,d+\xi$ is positive,
the weight in $v$ is at most $CW e^{-c_1'|v|}\,dv$ for a uniform
$c_1'>0$. Indeed for $d<-2$ each of these regions requires
$-\log h/\beta\ge -d-O(\eta)$ since $r_e\ge R$ and $1-1/R\ge0$.
Thus $h\le C e^{\beta d}$ there and $v$ is bounded below.
For bounded negative $d$ and all $d\ge0$ use the original even
weight. In all cases $H\le C(1+|v|)$ on the union. This argument
keeps the small factor $W$ in the estimate.

The rate gap satisfies
$0\le1/\alpha-1/\beta\le C(R+|m|)/R^2$ by the formula for $d$.
For $d<-2$, $H\le C e^{\beta d}$ on the union. Consequently
$$
 |z_e-(d+\xi)|\le C(1+|v|)/R,\qquad
 |g_e-(4R-d_+)|\le C(1+|v|).
$$
For the first bound expand $z_e=d+\xi+(1/\beta-1/\alpha)H+
2(r_e-R)$ and use $r_e-R\le X/(2R)$. Also $d\le2R+O(1)$,
so $4R-d_+\ge R$. All positive square roots of factors in the
comparisons are bounded by $C\sqrt R(1+|v|)$.

For a nonzero reference factor $f$ use
$|\sqrt{(f+\epsilon)_+}-\sqrt{f_+}|\le|\epsilon|/\sqrt{|f|}$.
For $f=z_e,g_e$ or $d+\xi$ the integral of $1/\sqrt{|f|}$
against an exponential times any fixed polynomial in $|v|$ is
uniformly bounded. On $|f|\le1$ change variables using the derivative
bound, and on its complement discard that denominator. Single zeros
have zero weight. Applying the inequality to each factor in turn
shows that replacing the true factors by the exponential ones costs
$O(\eta W\sqrt R)$ in the integral, then replacing those by $L,U$
costs $O(W\sqrt R/R^3)$. The error in the hazard multipliers
$\lambda_i/\alpha_i$ is relative $O(\eta)$ by positivity.

For the first line of (3), replacing $z_e$ alone by $d+\xi$ costs
$O(W\sqrt R/R)$ in the integral. Replacing $g_e$ by $4R-d_+$
afterwards costs $O(W\sqrt{1+d_+}/\sqrt R)$, since
$\sqrt{(d+\xi)_+}\le C\sqrt{1+d_+}(1+|v|)$.
The reference integral is comparable to $W\sqrt R\sqrt{1+d_+}$
by the kernel bounds. This proves all the relative estimates,
without a lower bound on either individual fraction.

### The four regimes

Along any sequence with $(1-\alpha/\beta)\sqrt u/2\to\ell<1$,
$d/(2R)\to1-\ell$. Therefore $I/\sqrt u\to\sqrt{1-\ell^2}/6$.
In particular equal rates give $D\sim\beta\sqrt u\,e^{-2\beta u}/(3pq)$.
For $d\to+\infty$ with $d=o(R)$ one gets $I\sim\sqrt{Rd}/6$.
At $d\to d_0$ finite and $\beta\to\gamma>0$,
$I/\sqrt R\to K_\gamma(d_0)$. Finally, for $d\to-\infty$,
$I\sim \sqrt R\,G$. Compactness of the rate range allows sequences
without a limiting $\beta$ in (3).

The last regime admits a simple curvature correction
$$
 \frac{I}{\sqrt R\,G}
 =1-\frac{3}{32\beta R}+O(R^{-2}+e^{\beta d}+\eta).             \tag{4}
$$
Use the exponential contour with relative cost $O(\eta)$.
Its support is in $h\le e^{\beta d}$ by the inner tangency.
Substitute $h=e^{\beta d-\beta w}$ for $w\ge0$. Then
$z_e=w+O(e^{\beta d-\beta w})$, $g_e=4R-w+O(e^{\beta d-\beta w})$.
After removal of the common factor $\sqrt R\,e^{2\beta d}$ the
measure is $\beta e^{-2\beta w}(1-h)\,dw$. On $w\le2R$ replace
the square roots by $\sqrt w$ and $\sqrt{1-w/(4R)}$ with integrated
cost $O(e^{\beta d})$, using the integrable $w^{-1/2}$ singularity.
The remaining tail is exponentially small in $R$. Expand the second
root as $1-w/(8R)+O(w^2/R^2)$. The mean of $w$ under the weight
$\sqrt w\,e^{-2\beta w}$ is $3/(4\beta)$ by parts. The leading
integral equals $G e^{-2\beta d}$ by the Gaussian integral.
This also explains why retaining $u+a$ in a fixed-gap estimate
can still be inaccurate when $d$ is near zero.

## A uniform passage clock

The next statement involves the actual random walk. In each row keep the
parameters fixed, use independent letters, and let the threshold $b_0$
tend to infinity across rows. In addition to the uniform positive tail
conditions above assume the following.

1. The exterior profiles are smooth with the derivative bounds of the
   [drift construction](smoothing-random-twist.md#the-corrected-drift)
   uniform at every fixed order. Their logarithmic derivatives tend
   uniformly to $-\alpha_i$.
2. The globally continuous maps belong to a compact family depending
   jointly continuously on the parameters and starting point. Every
   member has dense forward orbits from every point. Use the common
   exterior cutoff and a uniformly bounded extension to the core.
   Initial states range over a fixed compact.

In particular this covers any compact positive-width, bounded-radius
family of positive squared-radius logistic or cubic logistic turns
of bounded integer orders at least two, allowing either type at each
center. The leading rates are $1/h_i$ and $2/h_i$ respectively for
width $h_i$. Order the centers by rate and rescale to separation one.
The hypotheses follow from the [profile bounds and minimality](smoothing-random-twist.md#the-corrected-drift).
Both negative signs are equivalent by reflection.

Use $\sigma=\inf\{j\ge0:u(Z_j)\ge b_0\}$, $B_*=1/D$, and
$$
 C(b_0)=\int_{U_0}^{b_0} S_{\rm area}(v)B_*(v)\,dv,\qquad
 T(b_0)=\pi b_0 B_*(b_0)/\beta .
$$
Take a fixed common exterior baseline $U_0$. Uniformly,
$$
 C(b_0)\sim T(b_0),\qquad
 \mathbb E\sigma=C(b_0)[1+O(1/b_0)],\qquad
 \mathbb E e^{-s_0\sigma/C(b_0)}=\frac1{1+s_0}+O_{s_0}(1/b_0)
 \quad(s_0>0).                                                \tag{5}
$$
Thus the normalized first passage converges in law and every positive
moment to a mean-one exponential with either clock. The error estimate
uses the **integral** clock. It does not bound the relative error at a
particular small level without constants. The explicit flux (3) can be
inserted into $T$ for an asymptotically equivalent clock.

### Uniform drift and growth

Here are the uniformity checks needed in addition to the
[fixed-system proof](smoothing-random-extremes.md#passage-and-the-maximum).
On a common exterior, $t=u+O(\sqrt u)$ and $s=t+O(\sqrt t)$
by positive tail comparison. In particular $V$ dominates both weighted
tails and $-V_t/V$ is bounded above and below by positive constants.
Coordinate derivatives are uniformly polynomial by repeated implicit
differentiation. With $s_t=1+O(1/\sqrt t)$ the slow term of $-V_t$
is asymptotic to $\alpha P$ and the fast one to $\beta Q$.
Uniformly $(\beta-\alpha)Q/V=o(1)$. Indeed for gap at most $t^{-1/4}$
use positivity and otherwise use $Q/P\le C e^{-t^{3/4}+C\sqrt t}$.
This argument also controls the difference of squared rates in $V_{tt}$.
Consequently $u_t\to1$ and $u_{tt}\to0$ uniformly. Therefore
$\rho\to1$, $S_{\rm area}\sim2\pi u$ and $S_{\rm area}'=M=\int\rho\,d\theta$.

From $Yu=-2\sqrt t\sin\theta\,\omega_1(s)p\omega_0(t)/(\alpha V)$,
the logarithmic derivative of $|Yu/\sin\theta|$ in $u$ is
$\rho/(2t)+\rho s_t\omega_1'/\omega_1+\rho\omega_0'/\omega_0+\alpha
=-\beta+o(1)$ uniformly. Thus $(\log B_*)'=2\beta+o(1)$.
In particular $B_*$ grows at least geometrically on unit intervals
above a common cutoff. Integrating backwards from $b_0$ and dominating
by a uniform exponential proves $C\sim T$, even for moving rates.
Also $\log B_*(u)=2\beta u+O(\sqrt u)$ from the velocity formula,
using $|\sin\theta|\ge1/2$ for the lower bound on $D$.

Use the guide's corrected tests $T_g$ with principal part $F'=gB_*$,
lower limit $U_0$, expectation operator $\mathcal P$ and drift
$\mathcal L=\mathcal P-I$. For inputs with uniform polynomial
derivative bounds, including $S_{\rm area}$, they satisfy
$$
 T_g-F=O(e^{\beta u+C_1\sqrt u}),\qquad
 \mathcal L T_g=g'/M+O(e^{-\alpha u+C_1\sqrt u}).               \tag{6}
$$
The constants in the guide work uniformly. The two fields are bounded
with derivatives by $e^{-\alpha u+C_1\sqrt u}$ and
$e^{-\beta u+C_1\sqrt u}$, and both radial coefficients satisfy
the latter bound by cancellation. The lower bound just obtained
controls $B_*$ and its derivatives. Choose one truncation degree
$K$ with $K\inf\alpha\ge\sup\beta$ in the guide's Taylor cancellation.
The reciprocal of the angular drift is $\rho/(\alpha V)$, and every
time-one evaluation stays in the unit collar at large levels uniformly.
This checks all exponential losses in (6). Extend the tests boundedly
on the core with uniformly bounded collar errors. The bounds on fixed
compact sets hold uniformly because the derivatives on the common
exterior are uniform and fixed-length images of a compact are bounded.

### Occupation before the first crossing

Use $g=S_{\rm area}$ in (6), subtract a fixed constant, take the
positive part and extend by zero on the core as in the guide.
Choose the constant to kill a common lower collar where the drift
sign is uncontrolled. The resulting $f$ has nonnegative bounded drift,
at least $1/2$ outside a common compact, and there
$$
 f=C(u)+O(e^{\beta u+C_1\sqrt u}),\qquad
 |\mathcal L f-1|\le C_2 e^{-\alpha u/2}.
$$
Minimality and compactness give a common block length with uniformly
positive block drift. Indeed cover the product of the parameter set
and compact of starts by open sets with a fixed word landing beyond a
common large Euclidean radius. Take one extra step to count the drift
at the endpoint and use the positive lower bound on letter weights.
Fixed-length overshoot in $u$ near $b_0$ is at most
$e^{-\beta b_0+C_3\sqrt{b_0}}$ up to a constant by the radial
coefficient bound. As in the fixed proof, stopping the block chain
gives $\mathbb E_z\sigma\le C_4 C(b_0)$ for **all** sublevel starts.
Restarting gives uniform exponential tails for $\sigma/C(b_0)$.
At the one-letter crossing,
$f(Z_\sigma)=C(b_0)+o(B_*(b_0))$ uniformly.

We need a bound on visits before hitting, with no deterministic time
cutoff. Below write $b=b_0$, $B=B_*(b)$ just in this argument.

* Use $g=(1-e^{-\alpha u/2})\chi(u/b)$ with a smooth cutoff equal
  to one through $1/4$ and zero from $1/2$. The positive-part test
  in the [compact occupation argument](smoothing-random-twist.md#empirical-occupation-in-probability)
  has drift at least $c\,\mathbf 1_A-C_5/b$ for a fixed sufficiently
  far open Euclidean annulus $A$. Choose the clipping constant for
  the lower collar first, then $A$ so the test there is strictly
  positive throughout the family, using the last unit of the integral.
  Its supremum is at most $e^{\beta b+C_6\sqrt b}=o(B)$.
  Telescoping to $\sigma$ bounds expected visits to $A$ by $O(B)$.
  Every fixed compact then has $O(B)$ expected visits by steering
  with a finite menu as above. All intermediate images of the compact
  in this menu remain below $b$ for large $b$, so the chosen path
  reaches $A$ before stopping. Each visit is counted at most the
  maximal word length plus one times.
* The test from $g=1+e^{-\alpha u/2}$ can be made nonnegative by
  adding a uniform constant. Its drift outside a fixed compact is
  bounded above by $-c e^{-\alpha u/2}$. Stopping it at $\sigma$
  shows that the expected sum of $e^{-\alpha u/2}$ in the exterior
  before hitting is $O(B)$, using the compact estimate for its positive
  drift. Thus $\mathbb E\sum_{j<\sigma}|\mathcal L f(Z_j)-1|=O(B)$.
* For a nonnegative smooth compactly supported bump $\psi\ge1$ on
  $[0,1]$, use $g(u)=\int_{u-k}^\infty\psi(v)\,dv$ for high $k$.
  The test is uniformly bounded below. Before the transition use the
  last unit of the positive integral for $F$, throughout the transition
  use a full unit just below it, and beyond use the constant value.
  Its start is uniformly bounded. Stopping (6) now bounds expected
  visits to every $[k,k+1]$ before hitting by $O(B)$, since the drift
  is $-\psi(u-k)/M$ plus the already controlled errors. Low bands
  are covered by the compact bound. Summing against the supremum
  of $f$ on each band gives
  $\mathbb E\sum_{j<\sigma} f(Z_j)=O(B\,C(b))$, by geometric
  growth of $B_*$.

All these stopping calculations follow by bounded deadlines and
dominated convergence for fixed $b$, since the stopped tests and
drifts are bounded there and $\mathbb E\sigma<\infty$.
Telescoping $f$ gives the mean in (5). For $a_0=e^{-s_0/C(b)}$,
$L_0=\mathbb E a_0^\sigma$, use the
[discounted identity](smoothing-random-extremes.md#passage-and-the-maximum).
Replacing the drift by one costs $O(B)$ and the term
$(1-a_0)\mathbb E\sum_{j<\sigma} a_0^j f(Z_j)$ also costs $O_{s_0}(B)$.
Hence $C(b)L_0=a_0(1-L_0)/(1-a_0)+O_{s_0}(B)$. This proves (5)
since $B/C(b)=O(1/b)$. Laplace uniqueness and the uniform tail
give the limit and moments. If $C(b_n)=n$ within each system, then
$2\beta(\max_{j\le n}u(Z_j)-b_n)$ has the standard Gumbel limit.
Indeed a shift $x/(2\beta)$ multiplies the clock by $e^x(1+o(1))$.
Use strict survival through $n$ and squeeze equality by nearby shifts.

## Physical radius and the whole cloud

For physical radius $r$ from zero use the level
$u_r=-\log(P(r^2)+Q((r-1)^2))/\alpha$ and $h_r=Q((r-1)^2)e^{\alpha u_r}$.
The first hit of radius at least $r$, divided by $T(u_r)$, has the
same exponential limit. At high radii the potential is largest
on the near ray for a given radius, and there it decreases strictly
with radius. Thus the level must be reached first. To get the other
bound, hit $u_r+\epsilon$ and complete an angular turn, then let
$\epsilon\downarrow0$. The extra time is negligible in probability.

Here is the uniform check on completed turns, also used for the cloud.
Stop in the unit collar about a level $m$ entered from below.
Each step has size $O(e^{-\alpha m+C\sqrt m})$ in both coordinates,
the level drift is $O(e^{-2\alpha m+C\sqrt m})$ by cancellation,
and the unwrapped angular drift is $\alpha V/\rho+O(e^{-2\alpha m+C\sqrt m})$.
Over $\lceil C' e^{\alpha m}\rceil$ steps the summed drift error
and quadratic variations are $O(e^{-\alpha m+C''\sqrt m})$.
The second moment maximal inequality at tolerance $1/m$ therefore
gives a summable uniform failure bound for integer $m$.
On success the level stays within $O(1/m)$, including overshoot,
and the unwrapped drift completes a turn for $C'$ fixed sufficiently
large. The angular mesh is exponentially small and the spatial
derivatives polynomial. At fixed positive excess $\epsilon$ this
samples the near ray to sufficient accuracy since $t_u$ stays
bounded below. This proves the radius claim by (5) and the clock shift.
In particular one uniform physical clock, with $R,d$ evaluated
at $u_r$, is
$$
 \frac{\pi p\,u_r}{2q c_1^2}\ e^{2\beta(r-1)^2}
 \frac{h_r^2}{\sqrt{R-d_+/4}\,K_\beta(d)} .
$$
This follows by substituting $V=Q((r-1)^2)/h_r$ in (3) and (5).
For fixed unequal rates $h_r\sim e^{\beta d}$ by the support bound
with the $O(\eta)$ error and the real-ray equality $z=0$. For equal
rates $h_r\to1$. Both recover the [fixed physical constants](smoothing-random-extremes.md#the-point-cloud-and-the-centers).

There is also a geometric interpolation. Let $C(b_n)=n$,
$R_n=\sqrt{\log n/(2\beta)}$ and
$\tau_n=\min(1,(1-\alpha/\beta)\sqrt{b_n}/2)$. In the original
units of center separation one, the cloud of positions through
step $n$ has Hausdorff distance tending to zero **in probability**
from
$$
 \overline B(0,R_n+\tau_n)\ \cup\ \overline B(1,R_n).
                                                               \tag{7}
$$
Consequently its support in any unit direction $v$ minus $R_n$ is
$\max(\tau_n,v\cdot(1,0))+o_{\mathbb P}(1)$ uniformly in direction.
For a limit of $\tau_n$ strictly between zero and one both endpoints
are visible and the limiting support also reads the scaled rate gap.

To prove (7), first compare with the filled level at $b_n$.
By the Gumbel limit the highest level lies within $\log b_n$ of
$b_n$ with probability tending to one. The mean bound and geometric
growth show that all integer levels from a sufficiently high fixed
$m_0$ to $b_n-\log b_n$ are hit before time $n/2$ with probability
tending to one. One may just hit the largest such level since
overshoots become smaller than one. The additional duration for
any of their completed turns is $o(n)$ uniformly. The sum of failure
probabilities over $m\ge m_0$ tends to zero as $m_0$ increases,
by the preceding stopped estimate and the strong Markov property.
Radial mesh is $O(1/\sqrt{m_0})$ by bounded $t_u$ and the omitted
outer collar costs $O(\log b_n/\sqrt{b_n})$. A fixed compact core
has a vanishing mesh in probability uniformly. Indeed use a finite
open net, almost sure visits for each member and start by the
[recurrence proof](smoothing-random-twist.md#recurrence-and-extremes),
and a finite subcover of the joint parameter and start space.
The probability of visiting all balls by a fixed time is lower
semicontinuous since the letters act continuously and their
probabilities vary continuously. Include the weights as parameters.
This proves the filled-level comparison.

At $u=b_n$ that filled level is within $O(1/R)$ of the union of
disks of radii $R,\sqrt S$ about the respective centers. At its
boundary both tails are at most $V$ and one at least $V/2$,
giving the two disk sandwiches with bounded changes in squared
radii. The kernel bounds give
$$
 R_n^2=\alpha b_n/\beta-\min(d,0)+O(\log b_n).
$$
If $d<0$, the fast disk is contained in the slow disk and
$R_n=R-1+o(1)$. Also $\tau_n=1+o(1)$. If $d\ge0$, then
$R_n=\sqrt S+o(1)$ and
$R-\sqrt S=(1-\alpha/\beta)\sqrt{b_n}/2+o(1)$, since necessarily
$1-\alpha/\beta=O(1/R)$ there. This proves (7). There is no coupling
assumption across rows and no almost-sure assertion about the array.

### The forward cap at tangency

There is a finer signal even when (7) gives just a disk. Let $H_n(\theta)$
be the support of the cloud in direction $(\cos\theta,\sin\theta)$.
Suppose $d(b_n)\to d_0\in\mathbb R$ and $\beta\to\gamma>0$,
so also $\alpha\to\gamma$. Put $R=\sqrt{b_n+a}$ and measure angles
from the fast-center ray. Then uniformly on $-\pi\le\theta\le\pi$,
$$
 2R[H_n(\theta)-H_n(\pi)]
 =\frac1\gamma\log(1+\exp(\gamma(d_0-R\theta^2)))+o_{\mathbb P}(1).
                                                               \tag{8}
$$
The minimum observed support can replace $H_n(\pi)$ since the
right side is nonnegative and vanishes asymptotically at $\pi$.
Centered at the slower center, any direction maximizing support
thus estimates the fast direction with angular error
$o_{\mathbb P}(R^{-1/2})$. The peak height also determines $d_0$
at known rate. An origin error generally contributes a first harmonic,
so this inference presumes a known slower center.

To check sampling at this precision, write $M_n$ for the highest
observed level and $M_n'$ for the maximum through $n-\lfloor n^{3/4}\rfloor$,
within the same row. Both centered maxima have the same Gumbel
limit by (5), since the two horizons have ratio tending to one.
As $M_n'\le M_n$, their difference tends to zero in probability.
For instance, on a bounded window around $b_n$ sum the probabilities
of crossing any fixed finite grid level between the horizons.
Each is a difference of survival probabilities tending to zero.
Increase the window and refine the grid after taking the limit.
For a fixed grid, any grid threshold below $M_n'$ in this window
is reached with at least $n^{3/4}$ steps to spare. The completed-turn
estimate applies simultaneously to these finitely many first hits,
since $e^{\alpha b_n}=n^{\alpha/(2\beta)+o(1)}$. Thus the cloud
samples a whole contour arbitrarily close in level to $M_n$, with
level variation $o_{\mathbb P}(1)$ and exponentially small angular
mesh. Monotonicity and $t_u=O(1)$ bound its support difference from
the filled level of $M_n$ by $o_{\mathbb P}(1/R)$ uniformly.
The cloud is itself contained in that filled level.

Now use any level $m=b_n+O(1)$ and write $r=\sqrt{m+a}$.
Then $r/R\to1$ and $d(m)=d_0+o(1)$ uniformly on bounded windows,
because $d'(m)=\alpha/\beta-1+1/r=o(1)$. At polar angle $\phi$
write $t=r^2+v$. The inverse equation gives
$$
 1=(1+o(1))e^{-\alpha v}
 +(1+o(1))\exp\big(\beta[d(m)-v+2(\sqrt t-r)\cos\phi
                                 -2r(1-\cos\phi)]\big).
$$
The term $v$ is bounded uniformly by testing fixed large positive and
negative values and using radial monotonicity. On bounded
$\sqrt R\phi$ intervals the equation therefore gives
$v=F(\sqrt R\phi)+o(1)$, with
$F(w)=\gamma^{-1}\log(1+e^{\gamma(d_0-w^2)})$.
Outside such intervals the fast term is bounded by
$C e^{-c R\phi^2}$, so the approximation is uniform on $[-\pi,\pi]$.
For a support maximizer at direction $\theta$ the circular distance
$|\phi-\theta|$ must be $O(1/R)$ since all radial deviations from
$r$ are $O(1/R)$. At such angles the corresponding $F$ values
differ by $o(1)$ uniformly, by uniform continuity and decay also at
the seam. Testing the ray itself for the lower bound and dropping the
cosine loss for the upper proves support $r+F(\sqrt R\theta)/(2R)+o(1/R)$.
Apply this to the tight random level $M_n$, then subtract the
opposite support to obtain (8).

## Sign and uniformity tests

* With opposite signs and fixed distinct rates, keep the positive
  slower sign. The [fixed-rate result](smoothing-random-extremes.md#the-explicit-constants)
  still applies by uniform slower dominance at infinity. The positive
  fraction inversion (1) is unavailable since $Q/V<0$.
* At equal opposite rates $V$ changes sign on every sufficiently
  large circle. For pure exponential tails the absolute ratio of
  fast to slow contributions on the near ray of radius $r$ is
  $\exp[\beta d]$ at $u=r^2-a$. The far ray ratio is smaller by
  $\exp(-4\beta r)$. This exhibits failure already in strictly
  unequal moving families if $d$ stays positive and bounded away
  from zero. With identical leading amplitudes, equal weights and
  equal rates, identical profiles with opposite signs even give
  $V=0$ on the whole perpendicular bisector. These tests obstruct
  this chart and say nothing about existence of another passage law.
* Uniform tail control alone cannot imply the passage statement.
  For example keep two positive exterior speeds but set both to
  zero at the two seed radii, trapping that seed. This violates
  minimality. A separate limiting obstruction is allowing letter
  weight zero, when one squared radius is preserved exactly.
  The compactness and steering hypotheses in (5) are sufficient
  conditions. No claim of necessity is made.

## Reproduction against plate 16

Run the following from the repository root.

~~~sh
lake build TDCSG.Smoothing.TwistCrossoverCheck
lake env lean --run scripts/smoothing/TwistCrossover.lean
lake env lean --run scripts/smoothing/RandomExtremes.lean --check
~~~

For the last command one can also use the [native flags](smoothing-random-extremes.md#finite-test-and-plate-16)
given under the plate. The native replay with
separate sine and cosine calls reproduced the stored plate, including
the survival counts at one plate integral of $99,105,97$ and $99,89,99$
out of 256. The [new script](../../scripts/smoothing/TwistCrossover.lean)
uses (1) and (2) independently of the angular bisection in plate 16.
For a logistic profile of bare turn $c$, rate $\gamma$, radius $R_0$
and weight $p_i$, set $z=\gamma V\,\mathrm{fraction}/(p_i c)$.
Compute $C_z=(e^z-1)/z$ by a series at small $z$. The inverse
squared radius is $R_0^2-(\log z+\log C_z)/\gamma$ and
$\lambda=\gamma C_z/(1+z C_z)$. Retain $\log z$ directly.
Integrate in $\log(h/(1-h))$ between the two real-ray roots, using
a transformed midpoint rule with vanishing endpoint derivatives.
For the tested levels $u\ge3$ the pure slow inverse already exceeds
one in squared radius, so the near and far roots are unique. The
chosen level-3 baseline is the one in the experiment.

The entries below divide the logistic flux by the named estimate.
The old and unequal-rate shifted columns reproduce the [angular benchmarks](referee-report-random-extremes.md#a-test-beyond-the-simulated-levels).
At equality the shifted column uses $R$ in place of $\sqrt u$.
The uniform and corrected columns are the first and second expressions
in (3). The last column uses the full exponential radii.

| $\beta$ | $u$ | Old | Shifted | Uniform | Corrected | Exponential |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0.50 | 8 | 1.186399 | 0.979837 | 1.036837 | 0.989981 | 0.994423 |
| 0.50 | 32 | 1.052647 | 0.996208 | 1.011447 | 0.999566 | 1.000000 |
| 0.50 | 64 | 1.026766 | 0.998104 | 1.005720 | 0.999882 | 1.000000 |
| 0.50 | 256 | 1.006777 | 0.999525 | 1.001412 | 0.999992 | 1.000000 |
| 0.75 | 8 | 0.232822 | 0.035369 | 0.954700 | 0.984640 | 0.992553 |
| 0.75 | 32 | 1.112076 | 0.413637 | 0.890903 | 0.999655 | 1.000000 |
| 0.75 | 64 | 1.966929 | 0.973472 | 0.982435 | 1.000000 | 1.000000 |
| 0.75 | 256 | 1.410668 | 0.992193 | 0.992193 | 1.000000 | 1.000000 |

At $\alpha=0.5$ and $d=0$ the solved rates for $u=64,256,1024$
are $0.643733,0.567194,0.532428$. The respective uniform ratios
are $0.915088,0.954512,0.976439$ and the corrected ratios are
$0.999714,0.999965,0.999996$. The script tests both sides at
$d=\pm4$ as well. It checks the change from 256 to 512 nodes
for both flux approximations and the exact flux and area.

Simpson quadrature with 128 subintervals from 3 to levels 6, 7, 8
gives $13708.24,39613.06,112284.05$ at equal rates and
$12287.16,36638.89,107533.18$ at unequal rates. All six differ by
less than $0.00008$ in relative terms from the published plate
midpoint values. Halving the subinterval count changes them by
less than $0.000001$ in relative terms. These are numerical
refinement checks without certified roundoff or sampling errors.

A separate radial solve tests (8) on **deterministic contours** at
$d=0$. At angular offsets $w/\sqrt R$ with $w=0,1,2$ the scaled support
excesses are as follows.

| $u$ | $w=0$ | $w=1$ | $w=2$ |
| ---: | ---: | ---: | ---: |
| 64 | 1.296129 | 0.826996 | 0.163950 |
| 256 | 1.341966 | 0.888290 | 0.207067 |
| 1024 | 1.364359 | 0.918479 | 0.230109 |
| Limit | 1.386294 | 0.948154 | 0.253856 |

Halving the angular resolution from 8192 intervals changes each
entry by less than $0.001$. The script also checks the signed
potential at radius $R$ on both real rays for equal rates and for
$d=\pm4$. With the fast sign reversed it is positive on the far
ray in all three tests and negative on the near ray at equality
and at $d=4$. The $d=-4$ near-ray value is positive. The numerics
do not test the moving-family probability limit itself.

For [boundary recovery](smoothing-edge-recovery.md) the next
discriminator is the range $d\to-\infty$ with $\beta-\alpha\to0$.
The forward cap shrinks in amplitude as $e^{\beta d}/R$ there.
The $o_{\mathbb P}(1/R)$ sampling error in (8) is insufficient.
A quantitative estimate of level gains over the last turn could
bridge the two resolutions.
