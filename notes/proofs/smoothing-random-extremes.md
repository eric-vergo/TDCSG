# First passage, the moving edge and occupation for random twists

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For two smooth twists with exponentially decaying angular speeds, the
first passage to a high level has a mean-one exponential limit on its
natural time scale. The maximum has a Gumbel limit. On the scale of
ordinary distances, a single path fills a growing disk when the rates
differ and a growing stadium when they agree. The rescaled occupation
converges in probability to uniform area, but almost surely its cluster
set also includes uniform rim measure and every mixture in between.

The limit laws below are written proofs from the exterior drift construction
and occupation estimates in the [random twist guide](smoothing-random-twist.md).
[RandomExtremes.lean](../../TDCSG/Smoothing/RandomExtremes.lean) proves the
discounted finite-word identity, its geometric-sum specialization, and
a convergence theorem from separate terminal, starting, drift and occupation
errors to the exponential Laplace reading.
It uses the same weighted letter average as
[RandomTwistWords.lean](../../TDCSG/Smoothing/RandomTwistWords.lean).
The exterior estimates and their passage to infinite paths are written.

## Setup

Start at any fixed deterministic point. Choose the two time-one maps by
independent letters of probabilities $p,q>0$, with $p+q=1$. Assume every
forward orbit is dense, globally continuous maps, and exterior squared-radius
profiles satisfying the guide's fixed-sign, smoothness and derivative
bounds of every fixed order. Strengthen tail comparability to
$$
 \omega_0(t) \sim c_0 e^{-\alpha t},\qquad
 \omega_1(s) \sim c_1 e^{-\beta s},\qquad
 \frac{\omega'_0}{\omega_0}\longrightarrow-\alpha,\qquad
 \frac{\omega'_1}{\omega_1}\longrightarrow-\beta.
$$
At separation one the centers are $0,1$, the slower rate is $\alpha\le\beta$,
and reflection makes $c_0>0$. When the rates agree assume $c_1>0$. With
distinct rates either sign of $c_1\ne0$ works. For positive logistic
twists of order $m\ge2$, parameter $R$ and width $h>0$, the speed in
radians is $\omega(t)=(2\pi/m)/(1+e^{(t-R^2)/h})$, so the rate is $1/h$
and the amplitude is $(2\pi/m)e^{R^2/h}$. The shared minimality
hypothesis follows for these profiles from the small, continuous,
injective turns criterion used in
[RandomTwist.lean](../../TDCSG/Smoothing/RandomTwist.lean). At general
separation $d$, divide lengths by $d$ before applying the exterior
coordinates. The dimensionless rates then equal the physical
squared-radius rates times $d^2$.

Use $t=|z|^2$, $s=|z-1|^2$, $V=p\int_t^\infty\omega_0+q\int_s^\infty\omega_1$,
and $u=-\alpha^{-1}\log V$ on the exterior. Extend $u$ nonnegatively and
boundedly over the core. Every comparison below uses levels above this
extension. The radial derivative $u_t$ is at fixed polar angle, so
the area density for $dt\,d\theta$ is $\rho=1/u_t$. Let
$$
 M(u)=\int_0^{2\pi}\rho\,d\theta,\qquad
 Y=\omega_1(s)J(z-1),\qquad
 D(u)=\int_0^{2\pi}\rho\,\frac q{2p}(Yu)^2\,d\theta.
$$
The factor $1/2$ from planar area is omitted from both $D$ and $M$.
Here $u=t+O(\sqrt t)$, $\rho\to1$ uniformly, and $M\to2\pi$.
In what follows $O_*(e^{cu})$ allows a factor $C e^{C\sqrt u}$.
The corrected drift construction of the guide takes $F'=g/D$ to
a test $T_g$ with $T_g-F=O_*(e^{\beta u})$ and
$$
 (P-I)T_g=\frac{g'}{M}+O_*(e^{-\alpha u}).
 \tag{1}
$$
The bounds apply uniformly to the smooth cutoffs below. When $g$ and
all derivatives vanish above a level, the correction vanishes there and
the test is constant. We use the guide's recurrence, zero compact
occupation almost surely, and uniform-in-band expected count
$\sup_b\mathbb E_z\#\{j<n:b\le u(Z_j)\le b+1\}=O_z(n/\log n)$.

For later use, $D'/D\to-2\beta$. To see this, the two exact leading
tails and their logarithmic derivatives give $u_{tt}\to0$ uniformly:
differentiate the ratio $-V_t/(\alpha V)$, using
$s_t=1+O(t^{-1/2})$, $s_{tt}=O(t^{-3/2})$, and either dominance of
the slower tail or a positive weighted average at equal rates.
Thus $\partial_u\log\rho=o(1)$. The formula
$$
 Yu=-2\sqrt t\sin\theta\,\omega_1(s)\frac{p\omega_0(t)}{\alpha V}
$$
gives $\partial_u\log|Yu/\sin\theta|=-\beta+o(1)$ uniformly, including the
continuous quotients on the real rays. In particular the logarithmic
derivative of $\omega_0(t)/V$ tends to zero. Differentiating the angular
integral gives the claim, since the derivative of the positive integrand
divided by that integrand converges uniformly off its two zeros.
Put $B_*(u)=1/D(u)$. It is eventually increasing, satisfies
$\log B_*(u)=2\beta u+O(\sqrt u)$ and is comparable across any
fixed-width band. Integration or l'Hôpital's rule gives
$\int^b B_*(v)\,dv\sim B_*(b)/(2\beta)$ and
$\int^b v B_*(v)\,dv\sim b B_*(b)/(2\beta)$.

## Passage and the maximum

Let $\sigma_b=\inf\{j\ge0:u(Z_j)\ge b\}$ and
$$
 T(b)=\frac{\pi b}{\beta D(b)}.
$$
Then $\sigma_b/T(b)\Rightarrow\mathrm{Exp}(1)$, with convergence of
every positive moment. If $T(b_n)=n$ for the eventual inverse of $T$,
$$
 2\beta\left(\max_{j\le n}u(Z_j)-b_n\right)\Rightarrow G,qquad
 \mathbb P(G\le x)=\exp(-e^{-x}).
$$

Use $g=u$ in (1). After the guide's subtraction and positive part
we have a nonnegative test $f$ of nonnegative bounded drift with
$(P-I)f\to1/(2\pi)$, and
$f\sim u/(2\beta D(u))$ uniformly on a level. Minimality and
compactness give a fixed $L$ with $(P^L-I)f\ge\delta>0$ everywhere.
Stopping the block chain at its first sampled upper visit bounds
$\mathbb E_z\sigma_b$ by $C T(b)$ uniformly for $u(z)<b$. Indeed the
$L$-step overshoot is $o(1)$ at infinity and bounded on compact sets.
The stopped $f$ is therefore at most $C' T(b)$, and the stopped drift
is at least $\delta$ per block until the hit. The one-letter overshoot
is likewise $o(1)$ uniformly, giving $f(Z_{\sigma_b})/T(b)\to1/(2\pi)$.
Using the uniform mean bound, Markov's inequality and restarts over
blocks of $\lceil 2CT(b)\rceil$ steps give an exponential upper tail
for $\sigma_b/T(b)$, with constants uniform in large $b$.

Fix $s_0>0$, set $T=T(b)$ and $h=e^{-s_0/T}$. For a finite deadline
$n_0$ set $\tau=\sigma_b\wedge n_0$. Conditional expectation and
telescoping give
$$
 \mathbb E[h^\tau f(Z_\tau)]-f(z)
   =\mathbb E\sum_{j<\tau}h^j\left[h(P-I)f(Z_j)-(1-h)f(Z_j)\right].
 \tag{2}
$$
Stopped states have bounded $f$ at each fixed $b$, and the right side
is absolutely bounded by a geometric series at fixed $b$.
Let $n_0\to\infty$ and divide by $T$. The drift may be replaced by
$1/(2\pi)$ with error tending to zero. On a fixed compact the
expected count up to $\lfloor CT\rfloor$ is $o(T)$, and the discounted
tail contributes $O(e^{-s_0 C})$. Outside a sufficiently large compact
the uniform drift error is arbitrarily small. For the $(1-h)f$ term
the same tail bound applies since $f/T$ is bounded before hitting.
Below $b-H$ its supremum is $O(e^{-\beta H})$ for fixed $H$ and all
large $b$, by the logarithmic derivative of $B_*$. The expected number
of visits to $[b-H,b)$ before $\lfloor CT\rfloor$ is $o(T)$ by the
band bound. Take $b\to\infty$ first, then $H,C\to\infty$.

With $\ell_b=\mathbb E[h^{\sigma_b}]$ we obtain
$\ell_b-(1-\ell_b)h/[T(1-h)]\to0$. The Laplace limit is therefore $1/(1+s_0)$.
Laplace uniqueness on $[0,\infty)$ gives the weak limit, and the uniform
exponential tail gives all positive moments. For the maximum, the strict
event $\{\max_{j\le n}u(Z_j)<b\}$ equals $\{\sigma_b>n\}$ exactly.
Use $T(b_n+x/(2\beta))/T(b_n)\to e^x$ from the logarithmic
derivative and squeeze the non-strict event by shifting $x$.

The finite Lean bridge can also be applied before removing the deadline.
Use the test $2\pi f/T$, discount $h$, and deadline $\lceil T^2\rceil$.
Its starting value tends to zero. The normalized drift replacement gives
the drift-error hypothesis, and the thin-band estimate gives the
discount-loss times pre-hit occupation hypothesis. The overshoot gives the
terminal normalization error on hit paths, while the capped paths have
exponentially small discounted weight and bounded normalized test.
The rate $T(1-h)$ tends to $s_0$. Thus the separate estimates above are
the inputs to `tendsto_discountedMean_one_of_passage`.

### The explicit constants

If $\alpha<\beta$, put $a=\alpha^{-1}\log(pc_0/\alpha)$.
Then $t=u+a+o(1)$ uniformly since the ratio of the faster tail to the
slower is $e^{-(\beta-\alpha)t+O(\sqrt t)}$. Hence
$$
 D(u)\sim
 \frac{2q c_1^2\sqrt{2\pi}}{p(4\beta)^{3/2}}\,
 e^{-2\beta(a+1)}u^{1/4}\exp(-2\beta u+4\beta\sqrt u).
$$
In the formula for $Yu$, $p\omega_0(t)/(\alpha V)\to1$. Squaring the
faster speed leaves an angular integral of $\sin^2\theta\,e^{k\cos\theta}$
with $k=4\beta\sqrt{u+a}$. After factoring out $e^k$, the scale
$\theta=k^{-1/2}x$ converts the integrand and measure to
$k^{-3/2}x^2e^{-x^2/2}\,dx$. On $[-\pi,\pi]$ the bound
$1-\cos\theta\ge 2\theta^2/\pi^2$ justifies domination and gives
the factor $\sqrt{2\pi}$.

At equal rates let $y=t-s$ and
$w_1=qc_1e^{\beta y}/(pc_0+qc_1e^{\beta y})$. The relative errors in both
tail fractions tend to zero uniformly even when one fraction is
small. Thus
$$
 D(u)\sim\frac{2\beta^2}{pq}e^{-2\beta u}
   \int_0^{2\pi}\rho\,t\sin^2\theta\,w_1^2(1-w_1)^2\,d\theta
 \sim\frac{\beta}{3pq}\sqrt u\,e^{-2\beta u}.
$$
For the change of variables, view $u$ locally as a function of the
independent variables $t,s$. Their two partial derivatives sum to
$1+o(1)$ uniformly, so along the level
$dy/d\theta=-2\sqrt t\sin\theta\,\rho(1+o(1))$.
Each half circle covers a monotone $y$ range with endpoints going to
opposite infinities. For fixed $y$, $|\sin\theta|\to1$ on each half
and $t/u\to1$ uniformly. The two half circles cancel the $1/2$ in
the Jacobian, and the integrable weight has integral $1/(6\beta)$
by substituting $dw_1=\beta w_1(1-w_1)\,dy$.

### The physical reading

In the unequal case, the squared radius about the slower center
differs from $u+a$ by $o(1)$ uniformly at infinity. In the equal case
the radial envelope of level $u$ is attained on the ray toward the other
center, since for each radius the second positive tail increases as
its squared distance decreases. On this ray the second tail dominates.
For $a_1=\beta^{-1}\log(qc_1/\beta)$ its radius $r$ satisfies
$(r-1)^2=u+a_1+o(1)$.

The path samples this equal-rate envelope at Gumbel precision.
On a stopped unit collar around large $b$, the one-letter radial and
angular increments are $O_*(e^{-\alpha b})$. The radial conditional
drift is $O_*(e^{-2\alpha b})$, since the first-order mean field is
tangent to the levels. In the unwrapped angle the drift is
$(\alpha+o(1))e^{-\alpha u}$ since $\rho\to1$. Over
$N_b=\lceil C e^{\alpha b}\rceil$ steps the maximum martingale
deviations tend to zero in probability by the second moment bound
$O_*(e^{-\alpha b})$. At the first hit the overshoot is
$O_*(e^{-\alpha b})$. For large fixed $C$, stopping cannot occur in
this interval on the good event and a full turn is completed. The
angular mesh is $O_*(e^{-\alpha b})$. It follows by the radial
derivative bound and the formula on the preferred ray that the
maximal value of $(|Z_j|-1)^2-a_1$ observed in this interval is at
least $b-o(1)$. The entire additional interval is $o(T(b))$.
Compare first hits to $b+\varepsilon$ by $(1-\eta)n$ with hits
to $b-\varepsilon$ by $n$, then send $\eta,\varepsilon\downarrow0$.
This proves the same Gumbel limit with
$(\max_{j\le n}|Z_j|-1)^2-a_1$ replacing the maximum of $u$.

In physical units with separation $d$, write the target radius about
the chosen center as $r=d+h$. Here $\beta$ is in inverse physical
squared-radius units, and $c_1$ is the second angular amplitude in
radians per letter. The passage clock is asymptotic to
$$
 \frac{p}{q c_1^2}e^{2\beta h^2}
 \begin{cases}
  2\sqrt{2\pi\beta/d}\,h^{3/2},&\alpha<\beta,\\
  3\pi h/d,&\alpha=\beta.
 \end{cases}
$$
For distinct rates substitute the slow-center radius into the expression
for $D$ before taking its leading term, combining
$2\beta r^2-4\beta dr+2\beta d^2=2\beta h^2$.
For equal rates use the ray envelope and
$e^{-2\beta a_1}=(\beta/(qc_1))^2$ in dimensionless units.
The exponential limit carries over by the same threshold and extra-turn
comparison on times proportional to this clock. The coefficient identifies
$|c_1|$ from a passage law when the weights, $\beta$ and $d$ are given.

## The point cloud and the centers

Let $C_n=\{Z_0,\ldots,Z_n\}$ and
$R_n=\sqrt{\log n/(2\beta)}$ in physical units. Almost surely the
ordinary Hausdorff distance tends to zero between $C_n$ and
$$
 \begin{cases}
 \overline B(z_0,R_n+d),&\alpha<\beta,\\
 [z_0,z_1]+\overline B(0,R_n),&\alpha=\beta.
 \end{cases}
 \tag{3}
$$
The second line is a Minkowski sum, a stadium.

Use separation one. At integer $m$ the upper mean bound and the finite
stopping argument with the upper drift of $f$ give
$\mathbb P(\sigma_m\le t)\le C_z(1+t)/T(m)$. Markov's inequality on
the other side and Borel–Cantelli imply eventually
$T(m)/m^2\le\sigma_m\le m^2T(m)$ simultaneously for all integers.
The derivative of $\log T$ tends to $2\beta>0$. Thus the maximum
by time $n$ has level $b_n+O(\log b_n)$ almost surely, and every
large integer level up to $b_n-C'\log b_n$ has been hit by $n$,
with time to spare for $N_m$ further steps.

At each $\sigma_m$ the collar argument above works at tolerance $1/m$
for both rates. Failure probabilities are summable by the same
martingale bound, multiplied by $m^2$, and the estimates are uniform
over all starting overshoots. Strong Markov and Borel–Cantelli give
a complete turn on each high integer level, with uniform radial
level error $O(1/m)$ and exponentially small angular mesh. Since
$t_u$ is bounded and $t\asymp u$, adjacent levels are $O(1/\sqrt m)$
apart on each ray. Angular mesh times the level curve's speed tends to
zero by the polynomial coordinate bounds. On every fixed compact set
eventual density gives a vanishing mesh, using recurrence, minimality
and a finite net. Given any mesh tolerance, first move the fixed
compact boundary far enough to make the high-level spacing smaller
than that tolerance, then let $n$ grow. The untraced outer collar has
Euclidean thickness $O(\log b_n/\sqrt{b_n})$. This proves the filled
approximation by the $b_n$ sublevel itself.

For unequal rates the deterministic sublevel differs from the disk of
radius $\sqrt{b_n}$ about the slower center by $O(b_n^{-1/2})$,
and the term $4\beta\sqrt b$ in $\log D$ gives
$\sqrt{b_n}=R_n+1+o(1)$. For equal rates,
$u=\min(t,s)+O(1)$ uniformly. Up to $O(b_n^{-1/2})$ the sublevel
is the union of the two disks about the centers of radius $\sqrt{b_n}$.
The convex hull adds at most the chord sagitta
$\sqrt{b_n}-\sqrt{b_n-1/4}$, and $\sqrt{b_n}=R_n+o(1)$.
Rescale to general separation to obtain (3).

The unscaled radius growth identifies $\beta$ from its exact limit, since
a change of fixed observation center changes the radius by $O(1)$.
After using this limiting value to compute $R_n$, subtract it from
the directional support functions of the full cloud. The uniform
limit on unit vectors is $z_0\cdot v+d$ for unequal rates or
$\max(z_0\cdot v,z_1\cdot v)$ for equal rates. Its widths are
respectively constant $2d$ and $|(z_1-z_0)\cdot v|$. It determines
the slower center and separation in the first case and the unoriented
center segment in the second. This identification uses the limiting
leading rate before subtracting the diverging scale. A finite error
in that rate can dominate the constant-size boundary reading.

### A spin reading of the completed turn

There is an ordered counterpart to (3). Stop the high-level segment
at its first net positive polar turn of $2\pi$ about the slower
center. Accumulate the signed elementary angle of each letter and
exponentiate half that sum as in the
[six-site smooth lift](smoothing-square-lift.md). Each step about
center zero adds its exact polar angle. For the other field its
instantaneous polar speed is $\omega_1(s)(1-\cos\theta/\sqrt t)$,
so the difference between the elementary angle and the polar increment
is at most $O(e^{-\alpha m}/\sqrt m)$ on the collar. Here the bound
$|\omega_1|=O(e^{-\alpha m})$ follows from the positive weighted tails
at equal rates or uniform fast-tail negligibility at unequal rates.
Over $N_m$ steps the accumulated difference tends to zero.
The angular overshoot tends to zero, so the ordered half-angle reading
converges almost surely to $-1$ along the high integer levels.
The endpoints are Euclidean distance $o(1)$ apart by the collar
and angular mesh bounds. A completed turn here is a stopping event
on an actual path, with close endpoints.

## All subsequential occupation laws

Put $R=\log n/(2\beta)$ and
$\nu_n=n^{-1}\sum_{j<n}\delta_{Z_j/\sqrt R}$ at separation one.
For a fixed start the almost-sure cluster set of $\nu_n$ is exactly
$$
 \{(1-\lambda)U_{\rm disk}+\lambda U_{\rm circle}:0\le\lambda\le1\}.
 \tag{4}
$$

**The form of any cluster point.** Use $g(u)=R\phi(u/R)$ in
(1), with $\phi$ smooth on $[0,\infty)$, $\phi(0)=0$, and support
below $1-\delta$. The zero at the origin ensures $|g|\le Cu$ and
uniformly bounded values on the fixed inner collar. Extend the test on
the core with uniformly bounded values. Its supremum is $o(n)$ and
its one-step changes are at most $n^{(1-\delta)/2+o(1)}$, by the
radial displacement $O_*(e^{-\beta u})$, the bound on $F'$ and the
correction bound in (1). Azuma's inequality makes the probabilities
of a martingale deviation of size $\varepsilon n$ summable for
each $\varepsilon>0$. The drift errors off a fixed compact can be
made uniformly small, and the time fraction on that compact tends
to zero almost surely. Also $M\to2\pi$. Telescoping now gives that
every radial cluster law annihilates $\phi'$. Compact containment
and support in $[0,1]$ follow from the logarithmic maximum. The
identity for $\phi$ supported inside $(0,1)$ forces constant
Lebesgue density there by taking primitives of zero-integral tests.
Allowing $\phi'(0)\ne0$ then removes an atom at zero.

For the angular test use the guide's periodic primitive in $\theta$
of $\phi(u/R)(h(\theta)-\int\rho h/M)/w$, where $w$ is the mean
polar speed, $h$ is periodic and of zero angular mean, and now $\phi$
has support inside $(0,3/2)$. The primitive and its fixed-order
derivatives on that support are $O_*(e^{\alpha u})$, and its size is
$o(n)$. Its one-step changes cost only $O_*(1)$ because each flow
has coefficients $O_*(e^{-\alpha u})$. Its drift is the angular
test up to $o(1)$, by the first-order mean field and the Taylor
error $O_*(e^{-\alpha u})$. Azuma again gives summable deviations.
These tests include the rim $u/R=1$, so the angular factor there is
uniform as well. Taking a countable dense set of smooth tests
justifies these simultaneous statements; $C^1$ approximation is used
for the radial derivative tests. Push forward by
$(u/R,\theta)\mapsto\sqrt{u/R}\,e^{i\theta}$, since $u-|z|^2$
is sublinear on the compact rescaled support. This proves that every
cluster point is in (4). Convergence in probability to disk area
supplies a deterministic subsequence tending to that endpoint almost surely.

**The cost and duration of a trial.** Fix an exterior lower level
and let $K$ be its filled inner sublevel, large enough for the
negative-drift supermartingale from $g=1+e^{-\alpha u/2}$.
Stop at the first return to $K$ or first hit of $u\ge b$.
For starts in a fixed suitable compact subannulus $A$ above $K$,
the probability of the upper event $E_b$ is at least $c/B_*(b)$.
Indeed the uncut test from $g=1-e^{-\alpha u/2}$ can be subtracted
and clipped to vanish on $K$, to have nonnegative drift everywhere,
and to be at least one on $A$. Its value at the first upper
overshoot is at most $C B_*(b)$. The clipped supermartingale bound
in the other direction uses the nonnegative negative-drift test
with a positive constant added at the lower boundary. It gives
an upper success probability $C B_*(u)/B_*(b)$ from pre-stop states,
using a positive bounded extension of $B_*$ on the fixed low band.
The negative drift is needed only outside $K$.

Before returning to $K$ the expected occupation of each unit band
is bounded uniformly in the band and in starts in a fixed compact
set. This uniform upper bound follows directly from the guide's
return-band telescope: the negative drift gives a uniform bound on
the expected sum of $e^{-\alpha u/2}$ until entry, the terminal
collar is fixed, and both the starting value and that collar's
test values are bounded uniformly for the cutoff family. Apply
a nonnegative smooth bump at least one on a unit band. The same
estimates starting on a compact set, and the small probability of
reaching $u>(1+\varepsilon)R$ before entry, give the uniform bound
$\mathbb E(\tau_K\wedge n)\le C\log(2+n)$ for first entrance.
Indeed the number of bands up to that level is $O(\log n)$, and
the tail contribution is at most $n$ times the upper crossing
probability from the negative-drift test.

Write $\sigma$ for the two-boundary stopping time. By the Markov
property and Tonelli's theorem, for starts in $A$
$$
 \mathbb E[\sigma\,\mathbf 1_{E_b}]
 =\sum_{j\ge0}\mathbb E\!\left[\mathbf 1_{j<\sigma}
                  \mathbb P_{Z_j}(E_b)\right]
 \le C\sum_{k\le b} \frac{B_*(k)}{B_*(b)} \le C'.
$$
Sum here over the integer bands above $K$. The last bound follows
from $(\log B_*)'\to2\beta$. Markov's inequality on this event gives
a probability at least $c'/B_*(b)$ of a successful approach
of duration at most $C_0 B_*(b)$, for a fixed large $C_0$.

**A long stay at arrival.** Fix any $D_0>0$. The conditional
probability of staying in $|u-b|<2$ for $\lceil D_0 B_*(b)\rceil$
steps after the first upper hit is bounded below uniformly for large
$b$. For a proof take $F=B_*(b)h_0(u-b)$ on the collar, with $h_0$
smooth, positive inside $(-1,1)$, with simple zeros at $\pm1$ and
negative on the outer collars. Require $h_0''-2\beta h_0'>0$ near
both zeros. The polynomial $1-x^2+C(1-x^2)^2$ works near and
between the zeros for large $C$, extended smoothly and negatively
in the outer collars, then cut off beyond them. With $g=DF'$,
the corrected test satisfies $T_g/B_*(b)=h_0(u-b)+o(1)$ and
$$
 (P-I)T_g =
 \frac{D(u)B_*(b)}{M(u)}
 \left(h_0''(u-b)+\frac{D'(u)}{D(u)}h_0'(u-b)\right)+o(1).
$$
This follows from (1) on the fixed band, where all fixed-order bounds
for $F$, $g$ and the correctors are uniform in $b$ after the same
exponential factors as in the exterior construction. The drift
is bounded and strictly positive near the roots. Take the positive
part of the corrected test inside the band and zero outside. The
negativity of the outer collars and the vanishing step size validate
the positive-part inequality for the chain killed on leaving the band.
On the remaining positive region the test is bounded below by a
fixed positive multiple of $B_*(b)$. Thus the killed operator
applied to the clipped test is bounded below by
$(1-C/B_*(b))$ times the test. The value at arrival is at least a
fixed fraction of the supremum, so iteration gives the stated
survival probability.

**Trials occur often enough.** For a fixed steering budget $l$,
let $t_1\ge3$ be a visit to $K$ and let $t_{j+1}$ be the first
visit at least $l$ letters after $t_j$. They are almost surely finite.
Choose $l$ using minimality and the compactness of $K$, so from
each point of $K$ some word of length at most $l$ reaches $A$ with
uniformly positive probability. One can choose words measurably
by taking the first from a fixed finite list. Increase the constant
$C_0$ by a fixed amount if needed for this steering budget.
For the gaps $X_j=t_{j+1}-t_j$ the uniform bound above on the
compact set of $l$-step images gives
$\mathbb E[X_j\wedge n\mid\mathcal F_{t_j}]\le C\log(2+n)$.
It follows that $\sum_j 1/t_j=\infty$ almost surely. In detail, the
conditional mean of
$\log\log(t_j+X_j)-\log\log t_j$ is $O(1/t_j)$. Up to increments
of size $t_j$, use the derivative bound
$1/(t_j\log t_j)$ with the truncated mean. Above that, the
conditional tail bound $C\log(2+x)/x$ integrated against
$1/((t_j+x)\log(t_j+x))$ contributes $O(1/t_j)$.
If the sum of the conditional means were finite, the sum of the
nonnegative increments would be finite by stopping their
compensator at finite thresholds. This contradicts $t_j\to\infty$.

For a trial from $t_j$ set $B_*(b)=t_j$ using the eventual inverse.
Prescribe the steering word, an approach to the upper barrier before
returning to $K$ in at most $C_0 t_j$ letters, and the prescribed
stay of $\lceil D_0 t_j\rceil$ letters. A trial is decided by
$t_{j+1}$. Steering takes at most $l$ letters. After successful
steering, any return to $K$ before the end of the prescribed
approach and stay makes the trial fail. The approach deadline or a
premature band exit also makes it fail. Its conditional probability
at $t_j$ is at least $c_{D_0}/t_j$, by the uniform approach bound
and the strong Markov property at the upper crossing. Conditional
Borel–Cantelli gives infinitely many successes for each fixed
positive integer $D_0$. At the end of a successful stay, at least
$D_0/(1+C_0+D_0+o(1))$ of the empirical mass lies near the unit
circle, since $b\sim\log t_j/(2\beta)$ and the final index is of
order $t_j$. Taking $D_0\to\infty$ along these successes gives
uniform rim measure as a cluster point. The radial second moments
are bounded and their successive differences tend to zero, because
the support is eventually bounded and the scale changes by a
relative $o(1)$ per letter. Their cluster set therefore contains the
whole interval between the two endpoint moments $1/2$ and $1$.
Within (4) that moment determines $\lambda$, so all mixtures occur.

## Finite test and plate 16

[The paired plate](../figures/physics/16-random-twist.svg) plots every
29th point of one 39,611-letter path and compares the two passage
experiments to the exponential survival at one clock unit.
[The Lean script](../../scripts/smoothing/RandomExtremes.lean) uses the positive
logistic twists of orders 3 and 4, both with radius parameter $1.5$.
It compares $(\alpha,\beta)=(1/2,1/2)$ with $(1/2,3/4)$.
Each system uses the same 256 pseudorandom seeds and fair letter
selection from the high bit of xorshift64*. Half the paths start
at $(0.41,0.36)$ and half at $(-0.84,0.72)$. The plotted word
uses the first seed and first start. Each level is tested at every
letter independently of the plotting mesh. The first crossing time
includes the empty prefix. Runs stop once every required reading
is obtained or at a censoring deadline of four times the $b=8$
finite clock, rounded up. Capped means retain the deadline for
censored samples.

For each simulated level, the angular integral for $D$ uses the two
actual logistic velocities, the two exact logistic tail potentials,
and the computed inverse radial chart. At $v\ge3$ the radial
contour encloses the unit disk in both systems. Thus
$S(v)=\int_0^{2\pi}t(v,\theta)\,d\theta$ is the enclosed area in
the convention $dt\,d\theta$, and $S'=M$. The comparison clock is
the finite drift integral
$$
 T_{\rm quad}(b)=\int_3^b \frac{S(v)}{D(v)}\,dv .
$$
This is the principal part of the exterior test for unit drift
with the integration baseline chosen at level 3. In the proof
$S(v)\sim2\pi v$ and $T_{\rm quad}(b)\sim T(b)$. At finite levels
the starting state, integration baseline and exact correctors can
affect the first-hit mean. The script also reports the endpoint
estimate $\pi b/(\beta D(b))$ using the finite $D$ and the fully
asymptotic estimate substituting the explicit leading term for $D$.
It uses 128 midpoint radial slices and 96 periodic angular nodes,
then doubles both for the drift-integral control. The relative
change at the six tested levels is below $0.00006$.

| Rates | $b$ | Finite integral | Endpoint estimate | Fully asymptotic | Observed capped mean | Survival at one finite unit |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Equal | 6 | 13,708 | 7,569 | 9,314 | 14,762 | 99/256 |
| Equal | 7 | 39,611 | 22,667 | 27,345 | 39,378 | 105/256 |
| Equal | 8 | 112,276 | 66,979 | 79,464 | 117,985 | 97/256 |
| Unequal | 6 | 12,287 | 5,228 | 1,448 | 12,625 | 99/256 |
| Unequal | 7 | 36,637 | 16,216 | 4,044 | 37,717 | 89/256 |
| Unequal | 8 | 107,525 | 49,744 | 11,582 | 104,949 | 99/256 |

The uncensored exponential benchmark at one unit is $e^{-1}\approx0.368$.
Five equal-rate and three unequal-rate words are censored at $b=8$,
and none at $b=6,7$. At $b=8$ the two starting groups give survival
fractions about $0.352,0.406$ for equal rates and $0.320,0.453$ for
unequal rates. The split shows the sampling variability of these
finite batches and combines it with any finite-start dependence.
The common seeds let the systems be replayed without introducing
different letter sources. The half-unit and two-unit readings are
also printed.

For the maximum use the separate fixed horizon
$n=\lfloor T_{\rm quad}(7)\rfloor$ and score the CDF at
$7+x/(2\beta)$. The finite comparison is
$\exp[-n/T_{\rm quad}(7+x/(2\beta))]$. These rounded values use the
strict event with the corresponding first-hit convention.

| Rates | $x$ | Sample CDF | Finite clock comparison | Gumbel |
| --- | ---: | ---: | ---: | ---: |
| Equal | −1 | 0.078 | 0.056 | 0.066 |
| Equal | 0 | 0.410 | 0.368 | 0.368 |
| Equal | 1 | 0.734 | 0.703 | 0.692 |
| Unequal | −1 | 0.129 | 0.127 | 0.066 |
| Unequal | 0 | 0.348 | 0.368 | 0.368 |
| Unequal | 1 | 0.582 | 0.614 | 0.692 |

The unequal-rate asymptotic clock at level 8 is about a ninth of
the finite drift integral. The unequal-rate empirical CDF lies
above the Gumbel prediction at $x=-1$ and below it at $x=1$,
in the same directions as the finite quadrature corrections. This is a finite-level crossover in the drift
predictions. The deterministic words, numeric orbit and point
sampling provide a finite experiment. The almost-sure shape and
the occupation cluster set use the arguments above.

The canonical replay is
`lake env lean --run scripts/smoothing/RandomExtremes.lean --check`.
For faster native replay use a scratch directory under `.lake`:

```sh
mkdir -p .lake/random-extremes
lake env lean -c .lake/random-extremes/Main.c scripts/smoothing/RandomExtremes.lean
lake env leanc -O3 -ffp-contract=off -fno-builtin-sin -fno-builtin-cos \
  -o .lake/random-extremes/run .lake/random-extremes/Main.c
.lake/random-extremes/run --check
```

The flags keep the two separate trigonometric calls and the floating-point
operation boundaries of interpreted Lean on the tested machine. An
unrestricted native build can combine sine and cosine, which changes a
last-place bit in a trajectory despite the same letters. Its three
equal-rate survival counts were $103,85,94$ out of 256 instead of
$99,105,97$. Float sensitivity matters for individual orbit replay
even where aggregate readings agree at this resolution.

## Related results and next tests

Rare-set exponential laws are studied for stationary reversible chains
by Aldous and Brown and for certain infinite-measure Markov maps by
Pène, Saussol and Zweimüller. The proof here gets its normalization
from the planar drift and a thin-band occupation bound for the
killed chain at a fixed start. A different comparison is the divergence
operator $F\mapsto M^{-1}(DF')'$ from (1), which is a candidate
one-dimensional model for both passage and occupation. A precise
comparison of killed resolvents would give a way to test whether
additional transform readings determine coefficients beyond the two
leading clocks. [Aldous and Brown](https://stat-www.berkeley.edu/pub/users/aldous/RWG/Book_Ralph/Ch3.S5.html) ·
[Pène, Saussol and Zweimüller](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/return-and-hittingtime-limits-for-rare-events-of-nullrecurrent-markov-maps/60B6BDCBD23D4B161C6CB88B76CEC032) ·
[Kasahara and Kotani on Bessel-like diffusions](https://projecteuclid.org/journals/kyoto-journal-of-mathematics/volume-55/issue-4/Diffusions-with-Bessel-like-drifts/10.1215/21562261-3157739.pdf)

For a numerical discriminator, vary the rate gap near equality at
fixed high level and resolve the angular integrand of $D$ before
attempting longer word simulations. The terms
$(\beta-\alpha)u$ and $2\beta\sqrt u$ compete in the log ratio of
the two tail contributions near the fast-center ray. This predicts
a transition when $(\beta-\alpha)\sqrt u$ has constant size.
A uniform asymptotic in that regime could quantify the finite
normalization error. Finer directional recovery of the fast center
at unequal rates requires a new analysis at exponentially small
radial precision. The equal-rate, opposite-sign potential changes
sign at infinity, so the exterior coordinate used here does not
cover that case.
