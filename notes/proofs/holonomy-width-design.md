# Sharp sample design for an unknown exit width

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The width and every folded mass of a finite law on interior cuts
are determined by any $m+1$ distinct positive calibrated readings.
Here $m$ counts the support after reflection. Each positive folded
node counts twice and the midpoint counts once. The comparison
class consists of arbitrary probability laws on the closed interval
at arbitrary positive widths. With $m$ or fewer readings, even a
deterministic adaptive strategy at that same target can be matched
exactly by an interior law whose completed exit transform has a
natural boundary at any prescribed real abscissa $a\ge0$.

These are written proofs. The [single-cut guide](holonomy-scale-recovery.md)
gives the Lean theorems for the harmonic designs $(p,2p)$ at the
midpoint and $(p,2p,3p)$ off the midpoint. The
[natural-boundary guide](holonomy-natural-boundary.md) gives the
dyadic law and the analytic hypotheses of the Lean transfer theorem.

## Readings and the width comparison identity

At width $W>0$ push the cut law forward under $t\mapsto x=W|1-2t|$.
Write its law on $[0,W]$ as $\mu_W$ and its reading at $u>0$ as
$$
 R_W(u)=\int\frac{\cosh(ux)}{\cosh(uW)}\,d\mu_W(x).
$$
Calibration gives the raw ratio with probability mass one. The folding
forgets how mass is distributed between reflected cuts. The folded
endpoint $x=W$ represents the two cut endpoints and contributes one
to every raw reading.

Let $A>C>0$ be two widths and put $\delta=A-C$. For distinct
positive $u_1<\cdots<u_n$ and $u_0=0$, put
$$
 g(y)=\sum_{i=0}^n c_i\cosh(u_i y),\qquad
 H(s)=\sum_{i=0}^n c_i\frac{\cosh(u_i s)}{\cosh(u_i A)},\qquad
 T(x)=\frac{H(x+C)+H(x-C)}2.
$$
Matching readings give $\mathbb E_C g=\mathbb E_A T$ by the
cosh addition identity, including the zeroth reading one.
Here $H(A)=g(0)$. For $0\le x\le\delta$ the arguments of $H$
lie in $[-A,A]$ and at least one lies in $(-A,A)$. For
$\delta<x\le A$,
$$
 T(x)=g(x-\delta)
  +\frac{H(|x-C|)-H(2A-x-C)}2.
$$
The last two arguments are ordered in $[0,A)$, strictly for $x<A$.
At $x=A$ this gives $T(A)=g(C)$.

## Harmonic designs

For the design $p,2p,\ldots$ one can write $g(y)=P(\cosh py)$
using the Chebyshev polynomials. If the polynomial is nonnegative
and strictly decreasing on $[-1,1]$, then $H(A)\ge0$ and
$H'(s)<0$ for $0<s\le A$. To see this insert
$\cos(kp\theta)$ in the corresponding terms of $H$ to form
a harmonic function $U(s,\theta)$ on
$[-A,A]\times[0,\pi/p]$. On the vertical sides it equals
$P(\cos(p\theta))$. The angular derivative is harmonic,
nonnegative on the vertical sides and zero on the horizontal
sides. Therefore $U_\theta\ge0$ and
$U_{\theta\theta}(s,0)\ge0$ in the interior, giving $H''\le0$.
Evenness, analyticity and nonconstancy then give the strict
derivative sign, including at $A$. Multiplication by $-1$
gives the reversed sign test.

For a smaller target use double polynomial roots at
$\cosh(pb)$ for each strictly positive folded node $b$, including
a double root at one for a midpoint. This has degree at most
$m+1$, is nonnegative on the positive ray in $y$, and has the
required decrease on $[-1,1]$ in the polynomial variable.
For a larger target use $P(z)=(z-1)\prod_{b>\delta}
(z-\cosh(p(b-\delta)))^2$. It is nonnegative for $z\ge1$,
negative for $-1\le z<1$ and strictly increasing there, so
$H'(s)>0$ for $s>0$. The separation in the next section uses
only these derivative signs and the specified roots.

## A strict sign for arbitrary frequencies

Write $g(x)=G(x^2)$. A nonzero sum of $k$ distinct real
exponentials has at most $k-1$ real zeros counted with
multiplicity. Indeed division by an exponential and
differentiation remove one term, and Rolle's theorem proves
the bound by induction. In the even cosh sum the nonzero
frequencies contribute $2n$ exponentials and there is one
constant. A positive zero of $G$ gives a pair of zeros of the
same multiplicity in $x$, while one at zero contributes twice
its multiplicity. Thus $G$ has at most $n$ nonnegative
zeros counted with multiplicity.

Prescribe $n$ such zeros and use $n$ frequencies and the
constant. The homogeneous interpolation conditions leave a
nonzero solution. Its top coefficient is nonzero by the same
zero bound with one fewer frequency, so two solutions must
be proportional. The roots have exactly the prescribed
multiplicities. Beyond the last root the sign is that of $c_n$.

For this choice the strict sign of $H'(s)$ on $0<s\le A$ is
the sign of $(-1)^{n-1}c_n$. Here is the determinant proof.
Put $v_i=u_i^2$, $d_i=c_i v_i$ for $i>0$, and
$$
 f(z,v)=\sum_{k\ge0}\frac{z^kv^k}{(2k+1)!},\qquad
 q(v)=\frac{\sinh(s\sqrt v)}{\sqrt v\cosh(A\sqrt v)}
     =\int_0^s \frac{\cosh(t\sqrt v)}{\cosh(A\sqrt v)}\,dt .
$$
Then $2G'(z)=\sum_i d_i f(z,v_i)$ and $H'(s)=\sum_i d_i q(v_i)$.
Rolle gives at least $n-1$ nonnegative zeros of $G'$ with
multiplicity. Choose $n-1$ evaluation rows there, ordered by
$z$, taking consecutive derivative evaluations from order zero
at each repeated point. The resulting matrix $B$ has positive
maximal minors. Prepending the $q(v_i)$ row gives a square
matrix of positive determinant.

To check these signs, consider left-truncated power series.
Cauchy–Binet expands each minor of $B$ as a sum over
$0\le k_1<\cdots<k_{n-1}$ with positive factorial denominators.
The monomial minors in $z$ are nonnegative, by generalized
Vandermonde positivity at distinct positive nodes and
coalescence. At strictly positive nodes nonvanishing follows
from the exponential zero bound in logarithmic coordinates.
The Wronskian near a common positive node has the sign of
the positively ordered Vandermonde in the exponents. For
coalescence divide by positive within-cluster Vandermondes
before taking the derivative rows. Continuity then also
allows clusters at zero. The monomial minor for the
consecutive powers starting at zero is strictly positive,
including at zero, by the ordinary confluent Vandermonde
formula. The monomial side in $v$ has positive minors at
its distinct positive nodes.

For the prepended row the same expansion uses the determinants
with first row $q$ and subsequent rows $v^{k_1},\ldots,v^{k_{n-1}}$.
To check their signs put $F(t,v)=\cosh(t\sqrt v)/\cosh(A\sqrt v)$.
It satisfies $F_{tt}=vF$ and $F(\pm A,v)=1$. The functions
$F_j=(-1)^j\partial_v^jF$ for $j>0$ vanish at both endpoints and
solve $(-\partial_t^2+v)F_j=jF_{j-1}$. Induction and the interior
minimum test give $F_j>0$ for $-A<t<A$, because the operator
at an interior nonpositive minimum would be nonpositive.
Thus $(-1)^j q^{(j)}(v)>0$ for $v>0$.

With $D=v\partial_v$, successively apply $k_j-D$ in increasing
order. This kills the monomials. On $q$, after $j-1$ steps the
result is a nonnegative combination of $(-1)^r v^r q^{(r)}$
for $0\le r\le j-1$, with highest coefficient one. The next
step contributes $k_j-r\ge0$ times the unshifted term and
one copy of the next term. Hence the final image of $q$ is
positive. Each operator costs at most one zero by Rolle after
division by $v^{k_j}$. A linear combination with a nonzero
$q$ coefficient therefore cannot vanish at $n$ nodes.
A combination of the powers alone also cannot. Deform $q$
linearly to $v^{-1}$, preserving the strict derivative signs
throughout. At $v^{-1}$ the sought determinant is a positive
generalized Vandermonde, with exponent $-1$ followed by the
nonnegative exponents. This proves the strict sign. Taking
the series limit keeps the strictly positive summand from
the consecutive powers. For $n=1$ the determinant is just
$q(v_1)>0$.

Finally $B d=0$ and the last entry in the cofactor vector for
the first row has sign $(-1)^{n-1}$. Since all its minor
determinants are positive, expansion of the prepended
determinant gives the claimed sign of $H'$. This proof treats
repeated derivative roots and a derivative root at zero.

## Exact separation and the adaptive lower bound

Suppose first that the target is at the smaller width $C$.
Choose double roots in $z=x^2$ at its positive folded nodes
and a **double** root at zero if it has a midpoint. Use
exactly this many frequencies, at most $m+1$. Then $n$ is
even, $c_n>0$, $H'<0$ for $s>0$ and $H(A)=g(0)\ge0$.
The width comparison identity gives $T(x)>0$ for $x<A$,
and $T(A)=g(C)>0$ since all target cuts are interior.
But $\mathbb E_C g=0$.

If the target is at the larger width $A$, choose a single
root at zero in $z$ and double roots at $(b-\delta)^2$ for
each target node $b>\delta$. The count is odd and at
most $m+1$. Now $g(0)=0$, $g\ge0$ on $[0,C]$, and
$H'(s)>0$ for $s>0$. At a target node $b>\delta$ the
first term in the comparison identity vanishes and the
correction is strictly negative. At the other target
nodes, $T$ is a strictly negative average. This contradicts
$\mathbb E_C g\ge0$. At the same width, one root at zero
for a midpoint and double roots at positive nodes suffice to
produce a nonnegative support certificate using $m$ frequencies.
Once the support is fixed, evaluation of the constant and the
first $d-1$ kernels at the $d$ folded nodes gives an invertible
matrix by the zero bound. This recovers the masses.

For sharpness, vary the positive masses subject to one sum
constraint, the positive folded positions and the width. Keep
a midpoint at zero when present. There are exactly $m$ local
parameters. For any $m$ distinct frequencies the reading
Jacobian has full rank. A nonzero linear functional killing
its image would, after clearing the cosh denominators at
width $W$, give a nonzero $g$ constant on the nodes and
stationary at each positive node. Choose $c_0$ so that the
common value is zero. This is precisely the extremal combination
with $n=m$, one root at zero in $z$ if there is a midpoint,
and double roots in $z$ at positive nodes. For the width
derivative at fixed positions use
$$
 \sum_i c_i u_i\tanh(u_iW)\cosh(u_i b)=H'(W-b)+g'(b)=H'(W-b).
$$
The derivative after applying the linear functional is the
negative weighted average of these terms. They have the same
strict sign, so the derivative must be nonzero.

Fix a shorter transcript by following the strategy at the
target. Discard any duplicate or constant readings and pad to
$m$ distinct positive frequencies. Add a small positive fraction
of the dyadic law at the variable width, holding its relative
cut positions fixed. Its readings and first width derivatives
are bounded uniformly near $W$ because the kernels are smooth
on a compact relative interval and width neighbourhood.
The implicit function theorem varies the finite-law parameters
to preserve the padded transcript. The original and altered
laws give the same adaptive transcript by induction. The
finite part of the mixture has all real Mellin moments.
The dyadic part forces the chosen natural boundary by the
endpoint decomposition, since its multiplier is nonzero and
the finite part is entire. Thus the sharp bound also holds
for deciding entire continuation at any such finite target.

## Sharp local stability

At a fixed interior target of width $W$, choose any $m+1$
distinct positive frequencies. If every raw error is at most
$\eta$, the width error is $O(\eta)$ and the Wasserstein distance
of order one between the relative folded laws is
$O(\sqrt\eta)$. Constants may depend on the target and frequencies.
The bounds hold against arbitrary positive competing widths.

In the comparison identity the observation error costs at most
$\eta\sum_{i>0}|c_i|\cosh(u_i C)$, with $C\le W$.
Widths tending to zero give readings tending uniformly to
one. For widths in a compact subset of $(0,\infty)$,
compactness of the relative folded laws gives exact matching
at any limiting width. It remains to exclude divergent widths.

For $A\to\infty$ and $C=W$ use the fixed smaller-target
separator. Put $d=A-x$. If $d\to\infty$, the two cosh
ratios defining $T(x)$ vanish at positive frequencies, so
$T(x)\to c_0$. If $d$ is bounded, then
$H(A-r)\to J(r)=\sum_i c_i e^{-u_i r}$ for fixed $r\ge0$,
locally uniformly. The monotonicity of $H$ gives nondecreasing
$J$. Analyticity and its nonzero positive-frequency
coefficients give strict increase, so
$c_0=J(\infty)>J(0)=g(0)\ge0$. For finite $d\ge C$ the limiting
$T$ is the mean of $J(d-C)$ and $J(d+C)$. For $d<C$ it is
$$
 g(C-d)+\tfrac12(J(d+C)-J(C-d)).
$$
This is strictly positive for $d>0$, and at $d=0$ it
equals $g(C)>0$. Taking subsequences in $[0,\infty]$ gives a
uniform positive lower bound for $T$ at large $A$. This
contradicts the small observation error.

For $A=W+\delta$, $C=W$ with $\delta$ small, use the same
separator. The functions $T$ approach $g$ uniformly on
the bounded comparison domains. Away from the target nodes
$T$ is bounded below by a positive constant. Near a positive
node $b$, one has $\delta<x<C$ and the two arguments in the
correction differ by $2\delta$ near $W-b>0$. The strict
derivative sign gives a uniform positive contribution of
order $\delta$. The same argument applies near a midpoint
when $x>\delta$. When $x\le\delta$ near a midpoint, at
least one of the absolute arguments is at most $A-\delta$.
Both are near $W$, so $H(A)=0$ and its derivative give the
same lower bound. Thus $\delta=O(\eta)$.

For $A=W$, $C=W-\delta$, use the larger-target separator with
the **unshifted** positive target roots and one root at zero.
For sufficiently small $\delta$ every positive node has
$b>\delta$. There $g(b-\delta)=O(\delta^2)$ and the
correction is negative of order $\delta$ by the derivative
sign. At a midpoint, $T(0)=H(C)$, which has the same
negative bound. Again $\delta=O(\eta)$.

Transfer all observations to the fixed width at cost $O(\eta)$
using bounded derivatives in the relative coordinate. The
fixed-width support certificate has exact double zeros in
the folded coordinate at every node, also at zero when
there is a midpoint. It bounds squared distance to the
support from below by a positive constant times that distance
squared on the compact interval. Projection to nearest nodes
therefore costs $O(\sqrt\eta)$ in expected distance.
Inverting the fixed matrix for the rounded masses controls
their errors to the same order.

A shift of width with unchanged relative law costs at most a
constant times the shift in observation error. Splitting one
positive interior folded atom symmetrically by $h$ costs
$O(h^2)$ in readings and a positive multiple of $h$ in
transport. For a sole midpoint, moving it to $h$ costs
$O(h^2)$ by evenness. These prove sharpness of the two
exponents. A small positive dyadic admixture still changes
entire continuation to a natural boundary.

## The complete interval of feasible widths

Assume the given transcript at $N\ge1$ distinct positive
frequencies is feasible for at least one closed-interval law,
and its first reading is strictly between zero and one.
Its feasible widths form $[a,b]$ with $a>0$, allowing
$[a,\infty)$. At every finite end the folded law is unique
and finitely supported. Count
$$
 m=2r+\sigma+\tau
$$
where $r$ counts positive nodes strictly below the width,
$\sigma$ flags the midpoint and $\tau$ flags the folded
endpoint. At a singleton interval $m<N$. Otherwise each
finite end has $m=N$, with a midpoint at the lower end and
without one at the upper end. Parity gives the endpoint flag.
The all-ones transcript admits every width, always with all
folded mass at the endpoint.

At fixed width take the convex hull of the calibrated curve in
$\mathbb R^N$. The zero bound gives full dimension. Its interior
condition persists under small changes in width. For instance
the support functions of the compact convex hulls, as functions
on the unit sphere of normals, are uniformly continuous in
width. A strict margin for every support inequality stays
strict. At a boundary value a supporting function is nonnegative
on $[0,W]$ and zero on the support of every realization. A
positive interior zero costs at least two in $x^2$ and a zero
at either endpoint costs at least one. Therefore $m\le N$.
The evaluation matrix fixes the masses. Conversely, if
$m\le N$, interpolation with these root counts gives a
supporting function and puts the data on the boundary.

The two width separators extend to endpoint mass. In the
smaller-target separator add a single root at $C^2$ in
$z$ for the folded endpoint. In the larger-target separator
the endpoint shifts to $C$; use a single root there as well.
Choose $c_n$ negative exactly when that root is included,
so $g\ge0$ on $[0,C]$. The extra root changes the parity
of $n$, which keeps each required sign of $H'$ unchanged.
Now $T(A)=0$ when that root is present. Both laws have
positive mass off their folded endpoints since the first
reading is less than one, so the strict integral comparisons
still hold. The smaller-target separator uses $m+\sigma$
frequencies. The larger-target separator uses at most
$m+1-\sigma$. Thus $m<N$ excludes all other widths. For $m=N$,
$\sigma=0$ excludes every larger width and $\sigma=1$
excludes every smaller width.

At $m=N$ the local parameter count is still $N$ if an
endpoint is constrained to move with the width. The same
Jacobian argument now also prescribes a single zero at
the endpoint in $z$. Its width contribution after chain rule
is $-H'(0)=0$. The other contributions have strict common
sign, and some have positive weight. Add a small positive
mass at any unoccupied interior coordinate $y$ and solve
for the original parameters by the implicit function theorem.
For the supporting $g$ positive off its zeros, the derivative
of the width with respect to this new mass is
$$
 \frac{g(y)}{\sum_b w_b H'(W-b)} .
$$
Its sign is positive for $\sigma=1$ and negative for
$\sigma=0$, since the sign of $c_N$ is $(-1)^\tau$. This
gives a width neighbourhood on the allowed side. Relative
closedness follows from compactness of the relative laws and
the small-width limit excludes zero. A gap between feasible
widths cannot occur. At its left endpoint the boundary law
either excludes every larger width or admits a right
neighbourhood. The same argument proves the endpoint and
singleton assertions.

The upper end is infinite precisely if the data have a
probability representation on the compactified distance interval
$[0,\infty]$ by the exponential readings $e^{-du_i}$,
interpreted as zero at infinity. For necessity use the laws of
$d=W-x$ along widths tending to infinity. The calibrated kernel
differs from $e^{-du_i}$ by at most $e^{-Wu_i}$ since the extra
numerator exponent is $-u_i(2W-d)$ and $d\le W$. Extract a
weak limit. For sufficiency a putative finite upper end admits
the smaller-target separator since $m<N$ or $\sigma=0$.
Its transformed function $T$ in the large-width limit is
strictly positive everywhere on $[0,\infty]$ except possibly
at $d=0$ when the finite target has endpoint mass. The
limit agrees pointwise with $\sum_i c_i\cosh(u_i C)e^{-du_i}$
by the same formula for $T$. The first reading excludes a law
concentrated at $d=0$. Its integral therefore cannot be the
zero value of the finite target separator.

For a harmonic design, infinite-width feasibility is a
truncated moment test on $[0,1]$ with coordinate $e^{-pd}$.
At finite width use $z=\cosh(px)$ and Chebyshev moments.
The fixed-width moment hull has a representation by at most
$N+1$ atoms by Carathéodory's theorem. Real polynomial
elimination therefore gives an exact feasible-width test in
$c=\cosh(pW)$ for algebraic grid data. Starting with a
feasible width also allows bisection with these feasibility
tests.

## One exact reciprocity test without a width bound

Assume an interior cut law, finite positive width and exact
real operations and comparisons. Ask at $1,1/2,1/4,\ldots$.
At step $N$ test for any finite interior solution with $m<N$.
Each step is a finite family of real polynomial feasibility
questions in $c=\cosh(pW)$, nodes in $[1,c)$ and positive weights
summing to one, using the integer harmonics of the smallest
frequency $p$. Quantifier elimination in the real field with
the exact sample constants decides these tests. When a solution
is found, sample uniqueness identifies its width and law.
To apply the [grid and sine criterion](holonomy-reciprocal-grid.md)
with just exact comparisons, test the unique $c$ against
$c_r=\cosh(p\pi\sqrt r)$ for integers $r=1,2,\ldots$ by the
same polynomial feasibility oracle. Stop at equality or at the
first $c_r$ above $c$. This comparison search ends since $c$
is finite. On equality, test the readings using the finitely many
odd grid cuts at that width with nonnegative masses and the
linear sine equation. The grid coshes and sine coefficients
are exact constants. This gives a polynomial feasibility test
without requiring explicit evaluation of the recovered algebraic
roots. Every positive instance is finite and the test reaches it
at $m+1$ readings. The natural-line alternative above has
infinite reflected support, whereas reciprocity forces an odd
grid. This proves the same lower bound for deciding reciprocity
at each positive instance.

For termination at every negative input use successive pairs
$p,2p$. Write $a_1=R_W(p)$ and $a_2=R_W(2p)$. At a
compatible width the variance of $\cosh(px)$ is
$(a_2-a_1^2)c^2+(1-a_2)/2$. If $a_1^2>a_2$, this supplies
a finite upper bound on $c$ and hence on the width. Such a
pair must occur because
$$
 R_W(p)=1-\lambda p^2+O(p^4),\qquad
 \lambda=(W^2-\mathbb E_W x^2)/2>0 .
$$
A reciprocal law has $r=W^2/\pi^2$ a positive integer and
$m\le r$. When $N$ exceeds the resulting upper bound on $r$,
failure of the finite search certifies nonreciprocity.
Reciprocal examples with full support at every grid size
give an unbounded number of queries over all inputs. If the
aim is only to identify finite interior laws, omit the
nonreciprocity branch and the search identifies every such law
at $m+1$. Exact comparisons to width constants and sine
values are part of this real query model.

## Relation to moment spaces and inverse first passage

At fixed width the endpoint count here is twice the usual
index of a Chebyshev moment-space representation. The
fixed-width boundary uniqueness is an instance of that
index theory. Varying width changes the entire calibrated
curve, and the comparison identity and derivative sign
control that change. [Dette and Schorning, §2](https://arxiv.org/pdf/1306.4872#page=3)

Abundo's inverse first-passage formulation prescribes a
boundary and an entire exit-time distribution and asks for a
starting distribution. The present design problem has finitely
many calibrated transform readings and treats the interval
width and starting law as simultaneous unknowns.
[Abundo, 2012](https://www.sciencedirect.com/science/article/pii/S0167715211002926)
