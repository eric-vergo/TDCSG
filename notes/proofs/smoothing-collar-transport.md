# Crossings before guarded entry and order recovery after detuning

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For opposing smooth twists, repeated crossings of a fixed part of the cancellation
circle can precede the first guarded hit with high probability. An area estimate
gives a quantitative bound even when the observation time is unrestricted.
A second estimate rules out early outer entry, including from a point mass.
In the single-circle experiment, the first detuned bit can occur before the
required reading length while the order is still recoverable.

**Scope.** Lean proves the finite-word [integrated estimates](../../TDCSG/Smoothing/CollarTransport.lean)
and [detuning and decoding bounds](../../TDCSG/Smoothing/CollarTransportPulse.lean).
The signed cutoff, compact transfer, angular correction and two-order collision
below are written proofs. The [experiment](../../scripts/smoothing/CollarTransport.lean)
uses rational arithmetic with the analytic error bounds in §6.

## 1. Two estimates at a regular outer level

Put the centres at $0,1$, write $t=|z|^2$, $s=|z-1|^2$ and use the potentials
$$
 P(t)=L(e^{-\alpha t}),\qquad Q(s)=L(e^{-s}),\qquad V=P-Q.
$$
Take either $L(v)=v$ or $L(v)=\log(1+v)$ throughout a row. Independently
at each step choose with equal probabilities the left and right rotations
$a,b$ with angles $-2P'(t),2Q'(s)$ in radians. Use $R\to\infty$ and set
$$
 d=\alpha R^2-(R-1)^2,\qquad
 D_R=-\alpha Rd-\log R\longrightarrow D>1,\qquad
 \eta=e^{-\alpha R^2}.
$$
Here $0<\alpha<1$ and $\alpha\to1$. For instance choose
$d=-(\log R+D)/R$ and solve the first equation for $\alpha$.
Then $1-\alpha=2/R+O(R^{-2})$. This family includes balanced logistic
twists with the zero circle given by
$$
 \ell(z)=\log(e^{-s}/e^{-\alpha t})=2x-1-(1-\alpha)t=0.
$$
The sign of $V$ is opposite the sign of $\ell$. Choose a fixed $c>1$
sufficiently close to one that $c-\log c<D$. Use the guard
$g^2=R^2-\log(R/c)/\alpha$ and let $T$ be the first sampled visit to
$$
 H=\{|z|\ge g,\quad 0<V\le L(\eta)\}.
$$
These choices keep $D$ strictly above the radial fold. They allow either
one or two forward supporting points. See the
[finite radial and angular tests](smoothing-signed-cap.md#the-radial-fold-and-the-first-finite-corrections).

**Theorem.** Fix a compact set $K$ of initial states. Constants may depend
on $K,D,c$. For all large rows and all integers $N\ge0$,
$$
 \sup_{z\in K}\Pr_z(T\le N)
 \le C R^3(\eta+N\eta^2).                                      \tag{1}
$$
For a law on $K$ of area density at most $M$ the bound is $CMNR^3\eta^2$.
There are two fixed open balls of positive area on which a left turn takes
$\ell>1/20$ to $\ell<-1/20$ and conversely. Count such left moves from
the respective balls before $T$, writing $C_+,C_-$ for the two counts.
For the density law and every integer $m\ge1$,
$$
 \Pr\{\min(C_+,C_-)<m\}\le CMmR^3\eta^2.                       \tag{2}
$$
In particular, $m=\lfloor\eta^{-2}R^{-4}\rfloor$ crossings in each
direction occur with probability tending to one. The counts record
two sampled endpoints on opposite sides of a fixed collar. A continuous
turn crosses the zero circle between them. Neither endpoint has to lie
in the much thinner band $0<V\le L(\eta)$.

The proof also gives (2) for departures by the left letter from **any**
fixed bounded open patch with nonempty interior, with its own constant.
One can therefore require many samples inside a fixed thinner collar
as well, by taking a ball around a point of $x=1/2$.
These assertions give a lower time scale and no matching upper bound.
In particular (1) implies $\mathbb E_zT\ge c_1/(R^3\eta^2)$ for a
constant $c_1>0$, uniformly on $K$.

## 2. Area balance and transfer to a compact set

The following argument uses only invertible area-preserving letters
and then a compact covering property. Write
$Pf=pf\circ a+(1-p)f\circ b$ in this section only, where $0<p<1$.
The adjoint $P^*$ replaces each map by its inverse, by change of variables.
For a measurable integrable cutoff $0\le\phi\le1$ with $\phi=0$ on $H$ put
$$
 J=\int |P^*\phi-\phi|\,dz.
$$
For $0\le h\le1$, $\int\phi(Ph-h)\le J$. This is
`average_bound` for Borel radial profiles, using
[area preservation](../../TDCSG/Smoothing/Invariant.lean).
For $u_n(z)=\Pr_z(T\le n)$, $u_0=1_H$ and $u_{n+1}=Pu_n$ off $H$.
Iteration gives $\int\phi u_N\le NJ$ (`early_entry`).

Fix a bounded open patch $U$ where $\phi=1$. Mark precisely a transition
from $U$ by $a$. For $0<\sigma<1$ let
$h_n=\mathbb E_z[1_{T\le n}\sigma^{C}]$ where $C$ counts marks up to
the hit, including its final transition. This vanishes on paths still
waiting. The finite recursion defines `entry`. It is increasing in $n$
and lies in $[0,1]$. Off $H$,
$$
 Ph_n-h_n=h_{n+1}-h_n+p(1-\sigma)1_U h_n\circ a.
$$
Consequently
$$
 p(1-\sigma)\int_{aU}h_n\le J.                                \tag{3}
$$
Lean's `marked_entry` writes the left integral over $U$ before the
change of variables. Taking $n\to\infty$ gives the same estimate for
$h=\mathbb E_z[1_{T<\infty}\sigma^C]$. Moreover $Ph-h\ge0$ off $H$
and $\int\phi(Ph-h)\le J$.

Here is the transfer step. Assume $\phi=1$ on every fixed compact
for large rows. The inverses of the limiting twists have dense forward
orbits by [minimality](../../TDCSG/Smoothing/Minimality.lean). Both
profiles have strictly monotone magnitudes, are continuous and take
values strictly between zero and $\pi$ in magnitude in radians, also
at $\alpha=1$. Thus the images $w(aU)$ by finite forward words cover
$K$ for the limit maps. Equivalently, for each point one inverse
composition lands in $U$. Joint continuity in $\alpha$ and the point
makes this true on a neighbourhood for all large rows. Compactness
gives a common finite list and maximum length $k$. The finitely many
descendant sets of $aU$ up to this depth lie in a common compact,
since one turn increases distance to zero by at most two.
For any of these sets $B$,
$$
 \min(p,1-p)\int_{aB} h \le\int_B Ph\le\int_B h+J
$$
and the same holds for $bB$. The last inequality uses nonnegative
drift on the whole support of $\phi$. Iterating and summing the cover
gives $\int_K h\le C_K J/(1-\sigma)$ with a patch-dependent constant.
With $\sigma=m/(m+1)$ the discount on $C<m$ is at least $e^{-1}$.
First entry is almost sure in each row by the
[compact word argument](smoothing-outer-entry.md#2-starting-laws-and-observation-after-entry),
since $r>R$ lies in $H$. This proves the bound $C_K MmJ$.
A finite union bound applies to several patches.

For the two claimed balls take centres $(4/5,3/5)$ and $(7/25,-24/25)$.
At $t=1$ and $.89\le\alpha\le1$ both left angles are in $[.47,.75]$,
using $8/3<e<11/4$ and monotonicity of $\alpha e^{-\alpha}$.
Their initial log ratios are at least $.49$ and at most $-.44$,
respectively. After a left turn through $v$, use
$x'=x\cos v-y\sin v$ and $\ell'=2x'-1-(1-\alpha)$. The bounds
$\sin v\ge .47-.47^3/6$ and
$1-.75^2/2\le\cos v\le1-.47^2/2+.47^4/24$
give $\ell'<-1/20$ and $\ell'>1/20$ respectively. The strict margins
persist on fixed balls by compactness. The arrivals from these balls
stay in the core, strictly before the first guarded hit.

The use of an adjoint is related to capacity estimates for nonreversible
chains. [Gaudillière and Landim](https://arxiv.org/abs/1111.2445)
develop variational formulas for that problem. Here the finite mark
recursion and the $L^1$ bound above suffice. No countable-state
capacity theorem or diffusion limit is assumed.

## 3. A cutoff with inverse drift of order $R^3\eta^2$

Return to $P,Q$ for the potentials and write $\mathcal P$ for the
transition operator. Put
$$
 A=e^{-\alpha t}/\eta,\quad B=e^{-s}/\eta,\quad F=V/\eta.
$$
At $r=g$, $A=R/c$ and
$\ell(g,0)=d+\log(R/c)/R+O(\log R/R^2)$ by expansion of $g$.
Thus $R\ell(g,0)\to-D-\log c$ and $F(g,0)\to(D+\log c)/c>1$.
The log ratio decreases along every ray for $r\ge g$ and is maximal
on the forward axis at fixed radius. Hence $0<B<A\le R/c$ there.
Uniformly on this exterior $F=A-B+O(\eta R^2)$, also for the logistic
choice. Its actual normalized target is $L(\eta)/\eta\le1$.
This leaves the zero circle unchanged, in agreement with the
[logistic level identity](../../TDCSG/Smoothing/OuterEntryLogistic.lean).

Choose $1<u_0<u_1<(D+\log c)/c$ and a smooth nondecreasing function
$\chi$ zero up to $u_0$ and one from $u_1$ on. Let $\phi=1$ inside
the guard and $\phi=\chi(F)$ outside. This is smooth at the guard and
zero on $H$ and beyond $R$. Only the exterior transition
$u_0\le F\le u_1$ contributes derivatives. On that band
$$
 -F_t=\alpha A-(1-\cos\theta/r)B+O(\eta R^2)
     =\alpha F-(1-\alpha-\cos\theta/r)B+O(\eta R^2)
     \asymp 1                                                   \tag{4}
$$
with $t$ differentiated at fixed polar angle $\theta\in[-\pi,\pi]$.
Indeed $B/A\le\exp[-2r(1-\cos\theta)]$.
For $|\theta|\le R^{-1/4}$ the subtracted term is at most
$(1+o(1))/c$ and elsewhere it is exponentially small in $\sqrt R$.
This proves a uniform positive lower bound. Every level of the band
has one exterior root per ray, by the endpoint values and the strict
derivative at every root. These estimates hold on a slightly larger
fixed level interval.

Write $X,Y$ for the two rotation vector fields with their actual signed
angular speeds, and $Z=(X+Y)/2$. In Cartesian coordinates
$Z=-i\nabla V/2$, identifying a gradient vector with a complex number.
Thus $ZF=0$ and $Z\phi=0$. The second-order term of both forward and
inverse drift is
$$
 B_2=(X^2+Y^2)\phi/4.
$$
At a point of the band one has
$$
 |B_2|\le C\eta^2
 [A^2B^2 y^2+(A^2B+AB^2)(R+y^2)].                            \tag{5}
$$
In fact $Xt=Ys=0$, $Xs=2\omega_0 y$, $Yt=-2\omega_1 y$ for signed
speeds $\omega_0,\omega_1$. The next derivatives are
$X^2s=2\omega_0^2 x$, $Y^2t=-2\omega_1^2(x-1)$.
The speeds and each fixed number of their squared-radius derivatives
are bounded by $C\eta A,C\eta B$ respectively. Substitution in
$X^2\chi(F)=\chi''(F)(XF)^2+\chi'(F)X^2F$ and its analogue gives (5).

We claim the following angular estimate, taking zero for an empty band.
$$
 \int_{-\pi}^{\pi}\sup_{t\text{ in band}}|B_2|\,d\theta
 \le C R^3\eta^2.                                             \tag{6}
$$
For $|\theta|\le R^{-1/2}$ put $w=R|\theta|$. The bound on $B/A$,
$A-B=O(1)$ and $A\le R/c$ give $A\le CR/(1+w^2)$, using
$1-e^{-v}\ge c_2 v$ for bounded nonnegative $v$. Also $y^2\le w^2$.
The bracket in (5) is at most $CR^4/(1+w^2)^3$ there.
Elsewhere $A=O(1)$ and even the crude bracket bound $O(R^2)$ suffices.
This proves (6). Equation (4) bounds the length in $t$ of each band
section. In area coordinates $dt\,d\theta/2$ it follows that
$\int |B_2|\le CR^3\eta^2$.

For clarity, Taylor expansion here concerns the exact time-one maps.
A unit arc meeting the derivative band stays within $R-O(1)\le r\le R+O(1)$
since its radius about its own centre is constant. Its speed is constant
along the arc and is $O(\eta R)$ at the meeting point. Thus its length
is $O(\eta R^2)$ and both squared radii vary by $O(\eta R^3)$.
On that arc $A,B=O(R)$ and each fixed Cartesian derivative of $F$
is polynomially bounded in $R$. Each third flow derivative of $\phi$
is $O(\eta^3\operatorname{poly}(R))$. Arcs missing the band give zero
remainder. Integrating over even the full disk of radius $R+2$ absorbs
this error into (6). For inverse letters the first derivatives cancel
with reversed signs. This proves
$$
 J=\int|\mathcal P^*\phi-\phi|\le CR^3\eta^2.
$$
Section 2 now proves (2) and the density version of (1).

## 4. Point masses

Use the same band to correct the forward test. In $(u,\theta)=(F,\theta)$
coordinates the field $Z$ is $\lambda\partial_\theta$ with
$\lambda=-V_t\asymp\eta$ by (4). Average the second-order term over
one turn with the time weight
$$
 b(u)=\frac{\int B_2(u,\theta)/\lambda(u,\theta)\,d\theta}
 {\int 1/\lambda(u,\theta)\,d\theta}.
$$
By (6), $|b|\le CR^3\eta^2$. On the band set
$$
 W(u,\theta)=\int_{-\pi}^{\theta}
       \frac{b(u)-B_2(u,v)}{\lambda(u,v)}\,dv .
$$
It is periodic, vanishes to all orders at the level ends and extends
by zero. Its magnitude is at most $CR^3\eta$ by (6).
Every fixed derivative is $O(\eta\operatorname{poly}(R))$.
Indeed (4) bounds the inverse radial derivative, the implicit
derivatives of $t(u,\theta)$ have polynomial size, and after factoring
$\eta$ out of $\lambda$ and $\eta^2$ out of $B_2$ the differentiated
integrands have polynomial bounds. The rescaled denominator in $b$
stays bounded below. These estimates transfer to Cartesian derivatives
on $r\ge g$.

Consequently $ZW=b-B_2$ there. The two second flow derivatives of
$W$ are $O(\eta^3\operatorname{poly}(R))$. The preceding unit-arc
argument gives
$|\mathcal P(\phi+W)-(\phi+W)|\le CR^3\eta^2$ everywhere.
The nonnegative test $1-\phi-W+\|W\|_\infty$ is at least one on
$H$ and equals $\|W\|_\infty$ on $K$. Stop at entry and sum its drift
through $N$ steps to get (1). The abstract stopped estimate is
[`mul_hitProbability_le`](../../TDCSG/Smoothing/RandomTwistWords.lean).
The correction is local to a regular exterior band. No continuation
of a logarithm through the zero circle is needed.

## 5. Susceptible ticks at physical radius two

For this separate experiment the physical centres are $-1,1$.
Translate and divide by two so that the observed disk has centre one
and radius one. Put $0<\rho=|z|<1$. Repeating the left turn with
hard and smooth fractions $f(\rho),g(\rho)$ gives distance at tick $i$
at most $2\pi\rho i|f(\rho)-g(\rho)|$, since both points keep the
same radius. Charge tick $i<L$ if this bound reaches the absolute
hard clearance from the observed rim. The Lean theorem
`detuned_errors` adds the number charged to the raw substitutions.
`detuned_unique` rules out any two different hard orders whose
individual totals fit the same accepted
[radius-two certificate](walls-edge-crossover.md#finite-certificates-and-replay-with-bad-ticks).
It requires the hard records to be admissible pulses. A hidden loss
of the tick index still requires separate alignment.

There is also a directed bound independent of placement. Let
$f=1/n$, $g=(1-\lambda)/n$, $0<\lambda<1$, on the seed circle.
Charge an angular tick if the segment of decreasing phase reaches
either endpoint of the flag arc, including a start or finish on it.
This covers every disagreement, even after wrapping. For
$B=\lceil L/n\rceil$ and $j_b=\min(L,(b+1)n)-1$, the count is at most
$$
 \min\left(L,\ 2\sum_{b=0}^{B-1}(1+\lfloor j_b\lambda\rfloor)\right).
                                                                    \tag{7}
$$
In each block the hard sites are distinct members of an $n$-grid.
In grid spacings each endpoint has a directed interval of length
$j_b\lambda$, containing at most $1+\lfloor j_b\lambda\rfloor$
sites, or at most $n$ if it wraps around the entire circle.
For $L=Bn$ this gives $2B+\lambda n B(B+1)$. Thus when $L$ is
of order $K^2$ and $n$ comparable to $K$, the angular charge is
$O(K+\lambda K^3)$ uniformly over phases. At the crossover
$t$ of order $K^2$, $\lambda=o(1/K)$ leaves all but $o(t)$ of the
budget available. This last comparison is restricted to those orders.
For an unrestricted set of candidates the bound must be checked for
each one, including small orders. The angular count and the radial
clearance count are alternative sufficient bounds.

**A useful nonidentical prefix.** Choose $n=8$,
$\rho=2\cos(3\pi/8)=\sqrt{2-\sqrt2}$, initial phase $-1/32$
in turns and logistic width $(1-\rho^2)/\log99$. The hard phase
increments by $1/8$, the smooth one by $99/800$. The closed aperture
is $[-3/16,3/16]$ modulo one, from $2\cos\theta\ge\rho$.
The hard record is `pulse 8 3 1`. Among ticks $0,\ldots,30$
the radial clearance count and the discrepancy set both select only
tick 26. The exact certificate accepts $(K,t,L)=(8,3,31)$ and
rejects $(8,3,30)$. Two additional arbitrary substitutions fit
the accepted budget even when the exact prefix is too short.

**An all-length collision.** Small common width alone cannot ensure
uniform recovery over placements. For $n=6,7$, take
$$
 \rho_n^2=1+h\log((8-n)/n),\quad 0<h\le 1/1000,
 \qquad \text{initial phase }1/32 .
$$
Both radii are strictly between $.998$ and $1$ since $\log7<2$.
The actual logistic turns equal $1/8$ exactly by `tuned_period`.
On the eight resulting phases, $2\cos\theta$ is either above one
or below $.998$. Both infinite smooth records therefore equal
`pulse 8 3 1`. The hard reference records have different orders.
Indeed each has one nonempty proper run per cycle since its grid
meets both interiors. Both reference orders have distinct rising
edges modulo their own periods, hence least periods six and seven.
The two seed radii vary with $h$. This obstruction concerns an
observer who lacks a calibrated turning radius.

## 6. Verification and limits

~~~sh
export GIT_ALLOW_PROTOCOL=file
caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Smoothing.CollarTransport TDCSG.Smoothing.CollarTransportPulse
caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/smoothing/CollarTransport.lean
~~~

The [replay](../../scripts/smoothing/CollarTransport.lean) checks the two strict
crossings of §2 and three exponential rows at $R=100$ with
$\alpha=(9801+d)/10000$. It uses rational root brackets of radius
$.000002$ about the following midpoints.

| $d$ | Maximum on the outer ray | Axis ratio $B/A=\alpha$ | Strict guard | Forward maxima |
| ---: | ---: | ---: | :---: | ---: |
| $-.054$ | $99.977812$ | $99.982888$ | no | 2 |
| $-.058$ | $99.975793$ | $99.980869$ | yes | 2 |
| $-.061$ | $99.974279$ | $99.979355$ | yes | 1 |

The middle two columns give radii. On $r\ge99$ the axial log ratio
$\ell=2r-1-(1-\alpha)r^2$ starts positive and has derivative below
$-1$. The derivative of the log of $\alpha r/(r-1)$ is
$-1/(r(r-1))$. Thus the first root test
$e^\ell=\alpha r/(r-1)$ finds the unique maximum beyond cancellation,
by differentiating the axial value. For the second test maximize
$A-B$ over $y^2\ge0$ at fixed $x$. The derivative has sign
$B/A-\alpha$, and the maximum decreases strictly for $x\ge99$,
as in the [Cartesian test](smoothing-signed-cap.md#exact-geometry-for-opposing-exponentials).
At $x=99$ the axial ratio exceeds one, so the maximum occurs at
$y^2=\ell(99,0)/(1-\alpha)<101$ in these rows. Its value
$(1-\alpha)A$ exceeds one. If the value at the second root is below
one the supporting abscissa lies to its left and has two ordinates.
If above one the winner is axial. The first row therefore loses its
radial barrier while keeping both maxima.

The script evaluates $e^x$ on $|x|\le8$ by the degree-22 polynomial
at $x/8$ raised to the eighth power. Taylor's theorem bounds the
absolute error by $8\cdot3^7\cdot3/23!<10^{-14}$. It checks the
signs at both ends of each bracket and encloses $A(1-e^\ell)$ using
the two monotone factors. For the flags it computes exact grid indices
and reduces cosines to $[0,\pi]$. Use
$3.14159265358979<\pi<3.14159265358980$, obtainable by the alternating
arctangent series in $\pi=16\arctan(1/5)-4\arctan(1/239)$ through
the term of degree 23. The degree-20 cosine error including argument
rounding is at most $3.142^{22}/22!+10^{-14}<10^{-9}$.
Squaring verifies $.7653668647<\rho<.7653668648$ for the order-eight
example. Comparing $1+\rho^2-2\rho\cos\theta$ with
$(1\pm \pi\rho i/400)^2$ costs less than $10^{-8}$ total error
per comparison, by the displayed input bounds and $0\le i\le30$.
The script rejects an unresolved interval. None occurred.
An independent direct count of all 86 admissible triples at $K=8$
gave minimum cross-order distances 6 and 7 at lengths 30 and 31.
A separate Cartesian iteration found the same mismatch at 26
and the same first 31 bits for the two colliding logistic circles.

**What fails and what to test next.** Charging all compact small-value
samples by area alone costs $O(N\eta)$, which becomes ineffective
well before the lower time scale here. Replacing the inverse drift
by the sum of absolute single-letter increments also loses the
first-order cancellation. The angular correction uses (4) and does
not extend uniformly to a vanishing fold margin. The transfer
constant for a fixed patch comes from a finite inverse-word cover
and can diverge for patches shrinking with $R$. Neither the frequency
of sampled hits of the $O(\eta)$ core tube nor a limiting law for
$T$ follows. A next test is to estimate the length and overlap of
inverse words covering a compact set from a strip $|\ell|<\delta$ as
$\delta$ decreases. A second is to seek an upper bound on the
passage time via the signed level components on the inner side of
the regular band. For the flag observer, compare (7) with a decoder
that fits the common unknown width while the turning radius is
calibrated. The two-order collision shows why that extra information
matters.
