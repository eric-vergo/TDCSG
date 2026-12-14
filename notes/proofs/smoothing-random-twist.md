# Random squared-radius twists

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Independently choose the two twists about 0 and 1 with fixed probabilities
$p,q>0$, $p+q=1$. For the exterior profiles below, every finite stationary
measure has bounded support. If every forward orbit is dense, there is no
stationary probability. The random orbit returns to a suitable disk infinitely
often. Under minimality it visits every nonempty open set infinitely often and
its greatest radius by step $n$ is
$$
 \max_{0\le j\le n}|Z_j|=\sqrt{\frac{\log n}{2\beta}}+O(1)
 \quad\text{almost surely}.
$$
Here $\beta$ is the faster of the two decay rates in squared radius. For a
sufficiently distant start, the first return to the inner region has infinite
mean. With exact leading exponential tails, its truncated mean is asymptotic
to a positive start-dependent multiple of $\log n$, and the empirical
occupation measures, rescaled in space by $\sqrt{\log n/(2\beta)}$, converge
in probability to uniform area on the unit disk under minimality.

The analytic construction and infinite-path arguments below are written proofs.
[RandomTwist.lean](../../TDCSG/Smoothing/RandomTwist.lean) checks the
finite-stationary-measure argument from bounded cutoff tests, including its
application to the actual squared-radius logistic maps through minimality.
[RandomTwistWords.lean](../../TDCSG/Smoothing/RandomTwistWords.lean) checks
the finite-word early- and late-hitting inequalities and the inner-return
limit from drift tests.
[RandomTwistProfiles.lean](../../TDCSG/Smoothing/RandomTwistProfiles.lean)
checks the signed logistic potential and its angular velocity at infinity.
See the [independent review](referee-report-random-strip.md) for
the scope of these checks and the change of length units.

## Hypotheses and exterior coordinates

Let $Jz=iz$, $t=|z|^2$, $s=|z-1|^2$. The generators are the time-one
maps of $X(z)=\omega_0(t)Jz$ and $Y(z)=\omega_1(s)J(z-1)$, with angles
measured in radians. The maps are continuous globally. On an exterior
the profiles are smooth and, for $i=0,1$, have a fixed nonzero sign and satisfy
$$
 |\omega_i(v)|\asymp e^{-\alpha_i v},\qquad
 |\omega_i^{(j)}(v)|\le C_j e^{-\alpha_i v}
 \quad(j\ge 1),
 \qquad \alpha_i>0.
$$
The eventual signs must agree if the rates are equal. Either sign is allowed
at each center when the rates differ. Exchange centers and conjugate the
plane if needed so that $\alpha=\alpha_0\le\alpha_1=\beta$ and
$\omega_0>0$ on the exterior. Exchanging centers changes the observed
radius by at most one.

The equal-rate case with opposite signs has a specific obstruction. On the
two real rays with $t$ large, $s=t+1\mp2\sqrt t$. The ratio of the two absolute
tail contributions tends to infinity on the positive ray and to zero on the
negative ray, since both exponents are $\alpha$. The potential therefore changes
sign on every sufficiently large circle. A test in that case would need to
control the drift through the zeros of the potential.

For $z=\sqrt t\,e^{i\theta}$ set
$$
 s=t+1-2\sqrt t\cos\theta,\qquad
 V=p\int_t^\infty\omega_0(v)\,dv+
   q\int_s^\infty\omega_1(v)\,dv,\qquad
 u=-\alpha^{-1}\log V.
$$
The signed tail integrals have the same exponential comparability as
the profiles. For unequal rates the ratio of their absolute sizes is
$O(e^{-(\beta-\alpha)t+C\sqrt t})$, uniformly in $\theta$, with the
slower profile in the denominator. When signs agree both terms contribute
positively. Thus $V>0$ and $u=t+O(\sqrt t)$. Since $s_t=1+O(t^{-1/2})$,
differentiation shows $u_t$ is bounded above and below by positive constants.
Each sufficiently far level gives a unique smooth function $t=t(u,\theta)$.
All positive-order mixed derivatives of both changes of coordinates grow
at most polynomially. For $u(t,\theta)$ differentiate $\log V$, using
that derivatives of $s$ are polynomially bounded and each absolute tail
is at most a constant times $V$. For the inverse differentiate
$u(t(u,\theta),\theta)=u$ repeatedly and divide by $u_t$.

Use area density $\rho=t_u$ relative to $du\,d\theta$ after multiplying
the usual area by two. Write $Z=pX+qY$. In real coordinates
$Z=-J\nabla V/2$, so $Zu=0$. In polar coordinates this gives angular
speed $w=-V_t$ and
$$
 Z=w\partial_\theta,\qquad \rho w=\alpha e^{-\alpha u}.
$$
The identities $Ys=0$ and $Yt=-2\sqrt t\sin\theta\,\omega_1(s)$ give
$$
 Yu=-2\sqrt t\sin\theta\,\omega_1(s)
       \frac{p\omega_0(t)}{\alpha V},\qquad Xu=-\frac qp Yu.
$$
Each field is divergence free since it rotates at a constant speed on
each of its own circles. Both coordinate vector fields remain divergence free
for $\rho\,du\,d\theta$.

Write $A=e^{-\alpha u}$, $B=e^{-\beta u}$. In the estimates below
$O_*(e^{cu})$ means an upper bound $C e^{cu+C\sqrt u}$. Whenever derivatives
are used this bound holds for each of a fixed finite number of orders with
order-dependent constants. Unless explicitly indicated, these constants
are uniform over the cutoff parameters. The coefficients of $X,Y$ are
$O_*(A),O_*(B)$ respectively. The displayed identity improves both radial
coefficients to $O_*(B)$, even when $\beta$ is much larger than $\alpha$.
On $|\sin\theta|\ge 1/2$, $|Yu|\ge B e^{-C\sqrt u}$ for sufficiently
large $u$. During time at most one in either direction under either flow,
the change in $u$ is $o(1)$ uniformly as $u\to\infty$. For example the
coefficients on the unit collar of the starting level are uniformly $o(1)$,
so the flow cannot leave that collar in time one.

## The corrected drift

Write $P=p e^X+q e^Y$ on tests, where $e^X$ denotes pullback by the
time-one flow. Fix an inner level $U$ in the exterior coordinate domain.
Given a smooth input $g(u)$ with polynomial bounds uniform in the desired
cutoffs, put
$$
 D(u)=\int_0^{2\pi}\rho\,\frac{q}{2p}(Yu)^2\,d\theta,\qquad
 F(U)=0,\quad F'=g/D,\qquad M(u)=\int_0^{2\pi}\rho\,d\theta.
$$
In particular $D>0$, $D=O_*(B^2)$ and $D^{-1}=O_*(B^{-2})$, also after
any fixed finite number of derivatives. The lower bound follows by
integrating on the fixed angular set where $|\sin\theta|\ge 1/2$.
Higher derivatives of the reciprocal follow from the product rule.
The function $M$ is bounded above and bounded away from zero.
The same bounds give $F=O_*(B^{-2})$ with all required derivatives.

Pick $K\ge 1$ with $K\alpha\ge\beta$. Let $S(x)$ be the polynomial through
degree $K$ of $x/(e^x-1)$, a power series at zero with linear term $-x/2$.
Taylor expansion of the flow pullbacks yields
$$
 (P-I)S(X)F=QF+O_*(A),\qquad
 QF=\tfrac q2Y(Y-X)F=\tfrac{q}{2p}Y((Yu)F').
$$
Here are the error bounds in order of application. Since $F$ is radial
in $u$, $XF=(Xu)F'=O_*(1/B)$, and for $j\ge1$,
$X^j F=O_*(A^{j-1}/B)$. For each monomial $X^jF$ with $0\le j\le K$,
expand $e^X-I$ through degree $K+1-j$. Its remainder uses $X^{K+2}F$
along the flow. The polynomial product cancels every resulting term of
degrees 2 through $K+1$, leaving $pXF$ and error
$O_*(A^{K+1}/B)=O_*(A)$. In the $Y$ summand expand the constant
monomial through degree two and the linear monomial through degree one.
Their remainders are $O_*(B)$ from $Y^3F$ and $Y^2 XF$.
For $j\ge2$ the first derivative bound $YX^j F=O_*(A^{j-1})$ suffices.
The two first-order terms on $F$ sum to $ZF=0$. These computations use
the pullback order $Y(XF)$ throughout.

The angular integral of $\rho QF$ is $(D F')'=g'$. To see this,
write $\rho Yh$ as a divergence with $h=(Yu)F'$ and integrate away the
periodic $\theta$ derivative. Define $H$ as the primitive starting at
$\theta=0$ of $(g'/M-QF)/w$. Its integral over a full period is zero
because $1/w=\rho/(\alpha A)$. It is smooth and periodic, with
$H=O_*(1/A)$, and satisfies $ZH=g'/M-QF$. By first-order Taylor
expansion, the bounds $X^2H=O_*(A)$ and $Y^2H=O_*(B^2/A)=O_*(A)$
give an $O_*(A)$ remainder. The corrected test is
$$
 T_g=S(X)F+H,\qquad
 (P-I)T_g=g'/M+O_*(A),\qquad T_g-F=O_*(1/B).
 \tag{1}
$$
All flow evaluations are made where the coordinates exist. A test
is constant where the input $g$ has been identically zero from
some cutoff onwards. The drift vanishes once both one-step images
also belong to that constant region. The construction is linear in $g$.

For the squared-radius logistic of radius $R_i$, width $h_i$,
order $n_i$ and sign $\sigma_i\in\{1,-1\}$,
$$
 \omega_i(v)=\frac{2\pi\sigma_i}{n_i}
        \frac{e^{R_i^2/h_i} e^{-v/h_i}}
             {1+e^{R_i^2/h_i}e^{-v/h_i}}.
$$
Its exterior potential is $h_i(2\pi\sigma_i/n_i)\log(1+e^{(R_i^2-v)/h_i})$.
The velocity gives $\alpha_i=1/h_i$ and a nonzero exponential leading
coefficient. Each successive derivative amounts to applying
$-(1/h_i)y\,d/dy$ with $y=e^{R_i^2/h_i}e^{-v/h_i}$ to a function smooth at
$y=0$ and vanishing there. Cubic activation $3s^2-2s^3$ of the
logistic value $s$ replaces this rate by $2/h_i$, since it has a
double zero at $s=0$ with positive quadratic coefficient. The signed
squared-radius logistic and cubic twists with orders at least two satisfy
minimality for all choices of positive widths and independent radii.
[Logistic profiles](../../TDCSG/Smoothing/Profiles.lean) ·
[Cubic profiles](../../TDCSG/Smoothing/SeparationProfiles.lean)

## Bounded tests and stationary mass

Fix a smooth cutoff $0\le\kappa\le 1$, identically one through zero and
zero from one onwards. Use $g_N=(1-e^{-\alpha u/2})\kappa(u-N)$ in
(1). For $u\le N$ above a fixed lower level the drift is at least
$c e^{-\alpha u/2}$, as the error is $o(e^{-\alpha u/2})$.
On $u\ge N$ the drift is at least $-C$ uniformly in $N$.

Take $U_1$ far enough above the chart's lower level that its upper side
has this drift bound and all one-step images there remain in the chart.
Subtract a constant $C_0$ dominating $T_{g_N}$ on $U\le u\le U_1$ for
all large $N$, take the positive part, and extend by zero inside. Call
the result $f_N$. At a positive point the drift of $f_N$ is at least
that of $T_{g_N}$, and at every zero point the drift is nonnegative.
For $U_2<u\le N$, with $U_2$ fixed sufficiently large, the test is
positive because the contribution to $F$ from $[u-1,u]$ is at least
$e^{2\beta u-C\sqrt u}$ and dominates the correction in (1) and $C_0$.
Increasing $C_0$ to cover any fixed larger inner region only increases
the necessary choice of $U_2$. The drift satisfies
$$
 (P-I)f_N\ge
 c e^{-\alpha u/2}\mathbf1_{U_2<u<N}-C\mathbf1_{u\ge N}.
 \tag{2}
$$
Choose a bounded measurable extension of $u$ below $U_2$ on the
inner region. Every $f_N$ is bounded individually. To obtain exactly
the `CutoffTests` hypotheses, set $d=c e^{-\alpha u/2}\mathbf1_{u>U_2}$
and use loss $C+\sup d$. This absorbs the weight also on $u\ge N$.
Take $U_2$ above the first valid cutoff index and use zero tests
for the finitely many earlier indices. Integrating (2) against
a finite stationary measure gives zero on the left and proves
$\mu\{u>U_2\}=0$ by convergence of the tails. The exterior is open, so
it is disjoint from the support. Positivity of the letter probabilities
and continuity of the maps make the support forward invariant. In the
minimal case the support of a nonzero finite law would contain a dense
orbit, which is impossible. If instead every orbit off a finite invariant
set is dense, the measure is supported on that set. The maps are
bijections of the finite set. A maximal atom has predecessors of the
same mass under both maps, so each maximal level is invariant. Repeating
on the smaller finite set shows that the measure is constant on each
joint orbit.

For the minimal case also extend the maps to the one-point compactification.
They fix infinity, and restricting any stationary probability from there to
the plane gives a finite stationary measure. All stationary probabilities
on the compactification are therefore concentrated at infinity. Cesàro
laws from arbitrary starting points have only stationary weak cluster
points, by telescoping against continuous functions. Consequently the
expected fraction of time in a fixed compact set tends to zero uniformly
over starts. At each fixed start the same conclusion holds almost surely
for empirical fractions. To see this take a countable dense collection
of continuous tests on the compactification. The difference between the
next test value and its conditional mean is a bounded martingale difference.
Its Cesàro average tends to zero almost surely (apply martingale convergence
to the series with weights $1/j$, then Kronecker's lemma). Thus every weak
cluster point of the empirical measures is stationary.

## Recurrence and extremes

For $g=1+e^{-\alpha u/2}$, the corrected test $V_-$ has drift at most
$-c e^{-\alpha u/2}$ near infinity. There it grows as
$e^{2\beta u+O(\sqrt u)}$, uniformly in angle, by the same last-unit
argument used for (2). Add a constant and extend over the inner region
so the test is globally nonnegative. Choose an inner compact region $K$
with boundary far enough out to protect all evaluations. Let $\tau$ be
first entry to $K$ and $\tau_R$ the first hit of $u\ge R$. Before either
hitting time the negative drift has a uniform magnitude bounded below
for fixed $R$. Stop at $\tau\wedge\tau_R\wedge n$ and telescope.
Nonnegativity gives finite expected time to either boundary and
$$
 \mathbb P_z(\tau_R<\tau)
 \le V_-(z)e^{-2\beta R+O(\sqrt R)}.
 \tag{3}
$$
Let $R\to\infty$ to obtain almost-sure entry to $K$. Restart after each
subsequent step to get infinitely many visits. A ball containing $K$
also has this property. Under minimality, from every point in $K$ some
word reaches a prescribed nonempty open set. Continuity and a finite
subcover give a uniform bound on word length and a positive uniform
probability of success. Repeated trials at returns to $K$ after the prior
trial ends give infinitely many visits to the open set, by conditional
geometric failure bounds. Apply this to a countable basis.

For infinite mean, choose the constant in (2) so that $f_N$ vanishes
on $K$. At a sufficiently distant $z$, $f_N(z)$ is constant and positive
for large $N$ because the construction and its flow evaluations there use
only values below $N$. If $\mathbb E_z\tau$ were finite, telescope at
$\tau\wedge n$ and let $n\to\infty$. For fixed $N$ the test is bounded
and the drift sum is absolutely integrable under this supposition.
The terminal value is zero. Thus
$$
 0<f_N(z)\le C\,\mathbb E_z \sum_{j<\tau}\mathbf1_{u(Z_j)\ge N}.
$$
The right side tends to zero by dominated convergence, a contradiction.

For the maximum, use a test $f$ built from $g=u$ at large $u$ and clipped
by a fixed positive part as in (2). It is nonnegative and grows as
$e^{2\beta u+O(\sqrt u)}$ uniformly. Its drift satisfies
$0\le(P-I)f\le C$ everywhere and is at least $c>0$ outside a compact
set. The upper bound after clipping follows from continuity on a
compact collar and equality with the unclipped test beyond it.
From each point of that compact set some word visits an open exterior
region. A finite subcover bounds their lengths by a common integer.
Counting the drift at the reached point gives $L\ge1$ and $\delta>0$
such that $(P^L-I)f\ge\delta$ everywhere under minimality. Include
the reached state in the sum $\sum_{j=0}^{L-1}P^j(P-I)f$, so $L$
can exceed the longest chosen word length by one.

For the $L$-step chain stopped when $u\ge R$, the overshoot is bounded
uniformly near large $R$. States in a fixed compact set have bounded
images under words of length at most $L$. In the exterior each
one-step level variation is $o(1)$, so the $L$-step variation tends
to zero there. At every bounded stopping time before or at that
exit the test is at most $e^{2\beta R+O(\sqrt R)}$ for fixed start
and sufficiently large $R$. Summing the positive conditional drift
bounds the mean block hitting time by $\delta^{-1}$ times this bound.
Since unrestricted hitting precedes or coincides with block hitting,
$$
 \mathbb E_z\tau_R\le e^{2\beta R+O(\sqrt R)},\qquad
 \mathbb P_z(\tau_R\le n)
  \le (f(z)+Cn)e^{-2\beta R+O(\sqrt R)}.
 \tag{4}
$$
Lean implements the block drift bound on the original word chain. Write
$F_L=\sum_{j=0}^{L-1}P^jf$. Then $(P-I)F_L=(P^L-I)f$, so the
one-step stopped-mean inequality applies to $F_L$. Its overshoot bound is
the same exponential order, since each mean uses finitely many fixed-length
words with bounded level variation.
[Block drift and survival](../../TDCSG/Smoothing/RandomTwistWords.lean)

The second bound follows by telescoping the one-step upper drift at
$\tau_R\wedge n$ and using the large terminal value when $\tau_R\le n$.
It also holds without minimality.

At integer levels $R$, use (4) and Markov's inequality with times
$\exp(2\beta R\pm C_1\sqrt R)$, rounded to nonnegative integers.
For large $C_1$ the two failure probabilities are summable over $R$.
Borel–Cantelli gives $\log\tau_R=2\beta R+O(\sqrt R)$ almost surely.
Monotone inversion through consecutive integer levels gives
$\max_{j\le n}u(Z_j)=\log n/(2\beta)+O(\sqrt{\log n})$.
Since $u=|z|^2+O(1+|z|)$ on the plane after bounded extension, taking
square roots proves the stated maximum law. Thus for logistic tails
the leading coefficient uses the smaller width. The coefficient is a
property of random letters under the fixed positive weights.

This use of stopped drift inequalities follows the general
semimartingale approach to passage times. The drift construction here
uses the full planar state and its circulating mean field.
[Menshikov, Popov and Wade, *Non-homogeneous Random Walks*](https://assets.cambridge.org/97811070/26698/excerpt/9781107026698_excerpt.pdf) ·
[Menshikov and Wade, *Excursions and path functionals for stochastic processes with asymptotically zero drifts*](https://arxiv.org/abs/1208.0620)

## Truncated mean of the first return

Assume now $\omega_i(v)=a_i e^{-\alpha_i v}(1+o(1))$ with $a_i\ne0$.
Then $\int_v^\infty\omega_i= (a_i/\alpha_i)e^{-\alpha_i v}(1+o(1))$,
by bounding the error uniformly for integration from $v$ onward.
It follows that $u_t\to1$ uniformly in angle. For unequal rates divide
both $-V_t$ and $\alpha V$ by the slower tail. At equal rates each
term in $-V_t$ is asymptotic to $\alpha$ times the corresponding
positive tail term in $V$, using $s_t\to1$. Hence $\rho\to1$ uniformly
and $M\to2\pi$.

Fix a sufficiently large inner level, let $K$ be the region on its
inner side, and start at $z$ as in the infinite-mean argument. The
negative drift of $V_-$, stopped at $\tau\wedge n$, gives
$$
 \mathbb E_z\sum_{j<\tau}e^{-\alpha u(Z_j)/2}<\infty .
 \tag{5}
$$
The stopped position $Z_\tau$ lies in a fixed collar in the chart.
The level change is bounded and tends to zero as the level grows,
so points immediately before entry have bounded excess level.
For $T=T_1$ from (1) define
$$
 C_z=T(z)-\mathbb E_z T(Z_\tau)
         +\mathbb E_z\sum_{j<\tau}(P-I)T(Z_j).
 \tag{6}
$$
The terminal term is bounded and the drift sum is absolutely integrable
by (1) and (5).

For a smooth compactly supported $\psi$ on $\mathbb R$ use
$g_b(u)=\int_{u-b}^\infty\psi(v)\,dv$. The drift is
$-\psi(u-b)/M(u)+E_b$, with $|E_b|\le C e^{-\alpha u+C\sqrt u}$,
uniformly in $b$. On each fixed bounded band and its one-step collar,
$T_{g_b}=(\int\psi)T$ for all large $b$. Indeed the inputs agree up to
that level and all tests use the same lower integration limit $U$.
For fixed $b$ the test is bounded and the absolute sum of the drift
before return is integrable by (5), which bounds both occupation
of the compact band supporting $\psi(u-b)$ and the total error.
Telescope at $\tau\wedge n$, let $n\to\infty$, and use dominated
convergence for the errors as $b\to\infty$. This gives
$$
 \lim_{b\to\infty}\mathbb E_z\sum_{j<\tau}
       \frac{\psi(u(Z_j)-b)}{M(u(Z_j))}
       =C_z\int\psi .
 \tag{7}
$$
Smooth upper and lower approximations and $M\to2\pi$ show that
the expected occupation of a unit band tends to $2\pi C_z$. Either
half-open or closed bands work by squeezing. For positivity, apply
stopped telescoping to (2), whose loss is supported in $[N,N+2]$ for
large $N$. Below $N$ the drift is nonnegative. Above $N+2$ the
test has the same constant value at the current state and both images. Thus the
expected occupation of $[N,N+2]$ is at least $f_N(z)/C$ for all large
$N$, and $C_z>0$ by (7) applied to this length-two band.

For the upper truncated mean bound, count every pre-return visit
below $R_+=(1+\varepsilon)\log n/(2\beta)$, then bound the remaining
visits up to $n$ by $n\mathbb P_z(\tau_{R_+}<\tau)$. The second
term tends to zero by (3). The first is $2\pi C_zR_++o(R_+)$ by
summing the unit-band limits and using (5) on fixed compact bands.
This also gives $\mathbb P_z(\tau>n)=O_z(\log n/n)$ since
$n\mathbb P_z(\tau>n)\le\mathbb E_z\min(\tau,n)$.

For the lower bound take $R_-=(1-\varepsilon)\log n/(2\beta)$ and
a fixed smooth function $0\le\psi\le1$ with support in $(0,1)$.
Use (7)'s telescoping identity for each integer band with upper
edge at most $R_-$. Replacing $\tau$ by $\tau\wedge n$ changes the
terminal term by at most
$$
 2\|T_{g_b}\|_\infty\mathbb P_z(\tau>n)
 \le e^{2\beta R_-+O(\sqrt{R_-})}O_z(\log n/n)=o(1)
$$
uniformly over these bands on the chart and terminal collar.
The omitted drift-error sum is uniformly $o(1)$ by (5). Since
$M$ is uniformly close to $2\pi$ on all sufficiently high bands and
the nonnegative test weights have disjoint support, the truncated mean
is at least $(2\pi C_z\int\psi-o(1))R_-$, with the error understood
after sending the fixed lower band to infinity. Improve the lower
approximation and send $\varepsilon\downarrow0$ in the two bounds to get
$$
 \mathbb E_z\min(\tau,n)\sim\frac{\pi C_z}{\beta}\log n .
$$
The tail bound above implies $\mathbb E_z\tau^r<\infty$ for $0<r<1$
by summation. The truncated mean gives a logarithmic asymptotic for
the sum of survival probabilities.

## Empirical occupation in probability

Under the same exact-tail hypotheses and minimality, put
$R=\log n/(2\beta)$, with $n\ge2$ and a fixed starting state $z$.
Use $g=(1-e^{-\alpha u/2})\chi(u/R)$ in the positive-part construction,
where $\chi$ is smooth, equals one through $1/4$, equals zero from
$1/2$ on, and is between zero and one. The drift has a fixed
positive lower bound on a fixed sufficiently far open annulus. Its
global lower bound elsewhere is $-C/R$ since the transition starts
at $R/4$ and the error there is exponentially small. The test has
supremum at most $e^{\beta R+O(\sqrt R)}=o(n/R)$. Telescoping yields
expected occupation $O(n/R)$ in the annulus. For any fixed compact
set, continuity and minimality give a bound $L$ and uniformly positive
conditional probability of reaching the annulus in at most $L$ steps.
Summing the conditional estimates at every time in the compact set
counts each visit to the annulus at most $L+1$ times and uses only a
bounded number of extra times. Hence the expected occupation of every
fixed compact set is $O(n/R)$.

Telescoping the nonnegative test $V_-$ at deterministic time $n$
extends this estimate to the expected sum of $e^{-\alpha u/2}$
over the exterior. Its positive drift on a fixed compact can only
contribute $O(n/R)$ and its drift is bounded above by
$-c e^{-\alpha u/2}$ elsewhere. All tests have finite means at a
fixed finite time since only finitely many words are used.
Next take $g_b$ as above with a fixed nonnegative bump $\psi\ge1$
throughout $[0,1]$. Uniformly in large $b$, $T_{g_b}$ is bounded below.
Below the transition the last unit of integration gives the usual
$e^{2\beta u-O(\sqrt u)}$ lower bound. Inside the transition, use a
full unit interval just before the transition that lies within a
bounded distance of $u$, which gives the same lower bound. Above the
transition the correction vanishes and $F$ is constant. Extend all
these tests on the inner compact by the same bounded values for
large $b$, using their common formula on the collar.
The drift error in (1) has expected total size $O(n/R)$, including
the bounded contribution from the collar. Since the starting value
is uniformly bounded, telescoping proves
$$
 \sup_b\mathbb E_z\#\{j<n:b\le u(Z_j)\le b+1\}=O_z(n/R).
 \tag{8}
$$
Bands with bounded $b$ are covered by the compact estimate. The
extension of $u$ in the inner region can be chosen nonnegative and
bounded. The maximum law and (8) control both ends of the rescaled
radial interval. More explicitly the expected fraction in either
$[0,\varepsilon]$ or $[1-\varepsilon,1+\varepsilon]$ for $u/R$
is $O(\varepsilon+1/R)$, and that beyond $1+\varepsilon$ tends to
zero by (4).

For smooth $\phi$ compactly supported in $(0,1)$, apply (1) to
$g(u)=R\phi(u/R)$. On its support $|g|\le C u$, and the derivatives
have uniform polynomial bounds. For some $\eta>0$ the test is
constant above $(1-\eta)R$, zero below its support, and bounded in
absolute value by $e^{2\beta(1-\eta)R+O(\sqrt R)}=o(n)$.
Its drift is $\phi'(u/R)/M(u)+o(1)$ uniformly. Both the input
derivative and the drift vanish off a one-step enlargement of
the support. Each step changes the test by at most
$e^{\beta(1-\eta)R+O(\sqrt R)}$ by $Xu,Yu=O_*(B)$, the bound on
$F'$ and the size of the correction in (1). Hence the sum of
martingale differences divided by $n$ tends to zero in $L^2$
because orthogonality bounds its variance by
$n^{-1} e^{2\beta(1-\eta)R+O(\sqrt R)}=o(1)$.
Telescoping and uniform convergence of $M$ on the support give
$$
 \frac1n\sum_{j<n}\phi'(u(Z_j)/R)\longrightarrow0
 \quad\text{in probability}.
$$
For any smooth compactly supported radial test subtract its integral
times a fixed smooth unit-integral bump and integrate that difference
to obtain such a $\phi$. Therefore the limiting radial occupation
on $(0,1)$ is a constant times Lebesgue measure. Approximate the
constant one by interior cutoffs and use the endpoint estimates to
identify that constant as one in probability.

For a smooth periodic $h$ of angular mean zero, put
$m(u)=\int\rho h\,d\theta/M(u)$, which tends to zero uniformly at
large levels. The periodic angular primitive starting at $\theta=0$ of
$\phi(u/R)(h(\theta)-m(u))/w$ has mean-field derivative
$\phi(u/R)(h-m)$. It has size and derivatives $O_*(1/A)$ and is
supported where $u\le(1-\eta)R$. Its single-step drift differs
from the mean-field derivative by $O_*(A)$ from Taylor expansion.
Its size and step differences are bounded by
$e^{\alpha(1-\eta)R+O(\sqrt R)}=o(\sqrt n)$. The same martingale
variance bound and telescoping now give zero limiting occupation
for $\phi(u/R)h(\theta)$. Separable approximation on compact
interior cylinders, together with the endpoint control, yields weak
convergence in probability to $dv\,d\theta/(2\pi)$ for $v=u/R$
on the unit cylinder. Finally $|z|^2=u+O(1+|z|)$, so the pushforward
by $(v,\theta)\mapsto\sqrt v\,e^{i\theta}$ gives uniform area on
the unit disk for the rescaled positions. Boundedness of the empirical
integrals also gives convergence in law at an independent uniform
observation time among the first $n$ positions.
