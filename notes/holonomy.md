# What algebra does analytic continuation preserve?

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol

**Abstract.** Every analytic continuation along a path belongs to a
canonical isomorphism of complex algebras. We characterize its graph by
scalar residues of elements in commutative complex algebras on finitely
many disks. One algebra of functions on the closed unit disk suffices
for every path. Positive words in two fixed tenfold disk turns change
the local coordinates. With analytic endpoint representatives, an equivalent test
matches jets to every order at one point per required overlap and at the
endpoints. Uniform inequalities on polynomials over $\mathbb Q(i)$ give
another criterion at all precisions.
For a family of loops containing the constant loop and closed under
concatenation and reversal, a germ lifting on every loop has finite
orbit exactly when it satisfies a nonzero polynomial over the fixed
germs. The least degree equals the orbit size.
We then ask when the change of branch around a loop can be realized
by rotations of the values. If the returning germs
are finite in number and all are invertible affine transforms of the
initial germ, a single centered power returns unchanged. Its least positive
exponent equals the number of distinct returning germs. For two disk
rotations we determine exactly when a motion can be continued along every
eligible path by legal words. A fivefold boundary contact shows why
analytic continuation alone cannot guarantee such a word.

## 1. Six meanings of algebraic continuation

Can one always continue a function algebraically whenever one can
continue it analytically? Consider a square root near $1$. On one turn
around zero the root changes sign, its square remains the coordinate,
and adding any other germ that continues on the same path commutes with
continuation. The sign change acts on the output. A substitution in the
input fixing $1$ would preserve the value at $1$.

The question has different answers depending on what algebraic data
one is given and which operation one wants to reproduce.

| Desired operation | Answer |
|---|---|
| Continue all polynomial identities among germs lifting along one path | Always, with the coefficients continued as well |
| Detect a finite orbit on a common domain of continuation | Exactly by a nonzero polynomial relation over the fixed germs |
| Recognize the graph of continuation from local algebra data | Exactly by scalar residues or agreement of jets to all orders |
| Recognize the initial and final germs by matching polynomial approximations | Exactly equivalent to continuation, with infinitely many accuracy tests |
| Obtain all returning branches by a finite group of affine changes of value | Exactly when a positive centered power returns unchanged |
| Transport an arbitrary germ by a disk motion on its input | Can fail even between points joined by a legal motion |

We use a *germ* $[f]_x$ to mean a holomorphic function near $x$ up to
agreement on a neighborhood. Its marked value is $f(x)$. A continuous
path $\gamma:[0,1]\to\mathbb C$ from $x$ to $y$ admits a *lift* from
$a$ to $b$ if there is a family of germs over $\gamma(t)$ with those
endpoints, locally in time represented by a single holomorphic function.
These are precisely paths in the [space of analytic elements](../TDCSG/Continuation/AnalyticSpace.lean).
The component of each germ is a [Riemann surface](../TDCSG/Continuation/AnalyticSurface.lean)
with projection to the plane as local coordinate. Two lifts agreeing once
agree throughout. Their equality set is open by local injectivity and
closed by Hausdorff separation.

Sections 2–6 explain the Lean theorems linked at each step. Section 7
gives a finite measurement of disk transport and states the scope of the
separate tensor results.

## 2. An isomorphism for every path

Write $\bar\gamma(t)=\gamma(1-t)$ and let $A_\gamma$ consist of the germs
at $x$ admitting a lift along $\gamma$. The analogous domain at $y$ is
$A_{\bar\gamma}$.

**Theorem 1.** The pairs of germs joined by lifts along $\gamma$ are
exactly the graph of a complex algebra isomorphism

$$
 T_\gamma:A_\gamma\xrightarrow{\sim} A_{\bar\gamma}.
$$

It takes the germ of any entire function to the germ of the same function
at $y$. If $\delta$ starts at $y$, the path following $\gamma$ then
$\delta$ has domain and action

$$
 A_{\gamma*\delta}=\{a\in A_\gamma:T_\gamma a\in A_\delta\},
 \qquad T_{\gamma*\delta}a=T_\delta(T_\gamma a).
$$

*Proof.* Uniqueness makes the endpoint a function of the starting germ.
Reversing a lift gives its inverse. For two lifts choose a common time
neighborhood on which both have representatives. Adding or multiplying
the representatives gives a local representative of the corresponding
sum or product of germs. These constructions therefore give continuous
lifts. Entire functions, in particular constants, supply their own
representatives throughout. Finally one can split a lift at the joining
time, or glue two lifts there if their middle germs agree.
See [`Lift.map₂`](../TDCSG/Continuation/BridgeLift.lean) and
[`continuation_iff` and `mem_domain_trans`](../TDCSG/Continuation/BridgeAlgebra.lean).

In particular, for $a,p_0,\ldots,p_d\in A_\gamma$,

$$
 \sum_{j=0}^d p_j a^j=0
 \quad\Longleftrightarrow\quad
 \sum_{j=0}^d (T_\gamma p_j)(T_\gamma a)^j=0.
$$

This follows by applying the isomorphism and its inverse. The coefficients
can themselves change branch. A polynomial equation alone may have
several solutions at the end. The path and starting germ select a unique
one whenever the lift exists.

The domains matter even on loops. For example $1/z$ at $1$ cannot lift
along a path through zero. The product with the coordinate would have
to equal one at zero. Thus an arbitrary loop need not give an automorphism
of the entire algebra of germs at its base.

### 2.1. A polynomial for a finite orbit

Fix a family $\Gamma$ of loops at $x$ containing the constant loop and
closed under reversal and concatenation. For example, take all loops
in a chosen region containing $x$. Set

$$
 A=\bigcap_{\gamma\in\Gamma} A_\gamma,\qquad
 B=\{b\in A:T_\gamma b=b\text{ for all }\gamma\in\Gamma\}.
$$

By Theorem 1, each $T_\gamma$ maps $A$ onto itself. Indeed, to continue
$T_\gamma a$ along $\delta$, use the lift of $a$ along $\gamma*\delta$.
Reversal gives the inverse. In particular $B$ contains the coordinate
and all other entire germs.

**Theorem 1a.** For $a\in A$, the orbit $O=\{T_\gamma a:\gamma\in\Gamma\}$
is finite exactly when $p(a)=0$ for a nonzero $p\in B[X]$. In that case
the monic polynomial

$$
 M_a(X)=\prod_{b\in O}(X-b)
$$

belongs to $B[X]$ and generates all the relations. Its degree $|O|$ is
the least possible even among nonmonic relations.

*Proof.* If $O$ is finite, each loop permutes its elements and so fixes
the coefficients of $M_a$. The constant loop supplies the root $a$.
Conversely, every relation over $B$ vanishes on $O$ by transport.
Analytic germs form an integral domain by isolated zeros, so a nonzero
polynomial of degree $d$ has at most $d$ distinct roots. Each linear factor
can be divided out in turn because the other roots remain roots.
Division by the monic $M_a$ already works over $B$, where the remainder
must therefore vanish. See the [Lean proof and precise statements](proofs/holonomy-finite.md).

## 3. Path criteria without a lift in their hypotheses

### Scalar residues and jets

On an open disk $D=B(d,r)$, take a commutative complex algebra $A$
and a coordinate $Z\in A$. For each $c\in D$, require $Z-c$ to be a
nonunit and $A/(Z-c)A$ to consist of the scalar classes. This makes
the scalar remainder $\chi_c(b)$ of every $b\in A$ unique. Also require
the set of $w\in\mathbb C$ with $b-w$ a nonunit to be bounded for every
$b\in A$. The chart expresses this by requiring a nonzero $u$ such that
$d+uw\in D$ for every exceptional scalar $w$. Since each $b-\chi_c(b)$
is a nonunit, every residue function is bounded. Two divisions by $Z-c$ give its
first-order expansion with a bounded quadratic remainder, proving
complex differentiability at $c$. An algebra representing functions
analytic near a closed disk supplies these chart data.

**Theorem 2a.** Fix a path and two endpoint germs. A lift exists
exactly when finitely many such charts, each with an element, cover the
path over relatively open time sets. The scalar readings must agree
throughout each disk intersection whose time sets meet. Every active
chart at an endpoint must represent its prescribed germ.

For analytic endpoint representatives, the equivalent jet criterion
uses one point $c$ in each required overlap and one common coefficient
list of each depth $n$. In both charts the element must reduce to that
list's polynomial modulo $(Z-c)^n$. At the endpoints use all Taylor
coefficients of the prescribed representatives. The charts can use
different algebras. Separate visits to the same point can carry
different germs, as when a square root of $z$ changes sign around zero.
The reciprocal $1/z$ fails the criterion on any path through zero from
a nonzero start.

No fixed depth distinguishes all germs. For a germ integral over the
fixed algebra of a loop family as in §2.1, some finite depth separates
its finite set of returns. Computing a bound from a supplied polynomial
relation with repeated factors remains open here. See the [residue and
jet proofs](proofs/holonomy-residue.md) and [independent review](proofs/referee-report-holonomy-residue.md).

### One algebra and two disk turns

**Theorem 2b.** Choose once and for all the algebra of restrictions
to the closed unit disk of functions analytic near that disk. Fix
the two clockwise tenfold disk turns about $-1,1$ at radius $2$.
For each path choose a positive integer $N$ with $|\gamma(t)/N|<1/2$
throughout. For each lift, the following test succeeds at **every
sufficiently small** positive $\delta$. A successful test for any such
$N$ and any $0<\delta\le1/8$ implies a lift.

Cover time by finitely many relatively open sets $U_i$. Each carries
one algebra element $a_i$ and a positive word $W_i$ valid at zero
at radius $7/4$, with unrestricted action $u\mapsto u+c_i$.
Put $u_i(z)=z/N-c_i$. Require $|u_i(\gamma(t))|<\delta$ on $U_i$
and read $\chi_{u_i(z)/\delta}(a_i)$ on the disk $|u_i(z)|<\delta$.
Every patch active at an endpoint must give the prescribed germ.
If two time sets meet, compare readings on the entire open intersection,
using $W_j^{-1}W_i$ on the physical displacement $u_i(z)$ before
dividing by $\delta$ for the second reading.

Why do these words suffice? Translation centres are dense in the
half-unit ball. A uniform margin for the original representatives
comes from compactness of the graph of $t\mapsto\gamma(t)/N$.
Choose centres within $\delta/2$ of the scaled path, so the new closed
disks fit inside the old charts for small $\delta$. Every prefix of
a word preserves distances in its unrestricted action. Consequently
on the closed lens $|u_i(z)|,|u_j(z)|\le\delta$ the actual turns carry
$u_i(z)$ to $u_j(z)$ with all letter tests at most $15/8<2$.
Each inverse letter expands into nine forward turns.

On a loop the time cover connects the endpoint patches by a chain
of simultaneous overlaps. Closing this chain to the starting frame
gives the identity permutation on the whole plane. Strict legality
holds on each transition's own lens. The last and first readings
can still disagree there. For $(z-1)\sqrt z$ based at one both visits
give zero, yet the derivatives are opposite. The words change frames
while the patch elements retain the branch.
[Word atlas proof](proofs/holonomy-word-atlas.md) ·
[Independent review](proofs/referee-report-atlas-oblique.md)

### Rational polynomial approximations

**Theorem 2.** Fix $\gamma$ and endpoint germs $a,b$. There is a lift from
$a$ to $b$ exactly when the following data exist.

Choose a finite relatively open cover $(U_i)$ of $[0,1]$, open disks
$D_i\supset\gamma(U_i)$ and polynomials
$P_{i,k}\in\mathbb Q(i)[z]$ for $k=0,1,\ldots$. Require

$$
\begin{aligned}
 |P_{i,m}(z)-P_{i,n}(z)|&\le 2^{-k}
 &&(z\in D_i,\ m,n\ge k),\\
 |P_{i,k}(z)-P_{j,k}(z)|&\le 2^{-k}
 &&(z\in D_i\cap D_j,\ U_i\cap U_j\ne\varnothing).
\end{aligned}
$$

In every patch containing time zero, the pointwise limit must have germ
$a$ at $x$. Impose the corresponding condition for $b$ at time one.
Matching is required when **times overlap**. A later visit to the same
disk may use another branch.

*Proof.* Given a lift, choose a local representative near each time and
a disk with closure inside a disk of Taylor convergence. On that smaller
disk choose a Taylor polynomial within $2^{-k}/4$ of the function.
Approximate its coefficients by pairs of rationals so the additional
error is at most $2^{-k}/4$. This is possible by uniform continuity of
evaluation on the closed disk for coefficients in a compact neighborhood.
Two representatives used at one time agree as germs there. The identity
theorem extends equality throughout their convex disk intersection.
The triangle inequality now gives both bounds, and compactness of the
time interval gives a finite subcover.

Conversely the first bound gives uniform convergence on each disk.
The limit is holomorphic by the locally uniform limit theorem. The second
bound makes the limits identical on every required overlap. Taking the
germ of any active limit at $\gamma(t)$ thus gives a well-defined lift
with the prescribed ends. See [the coefficient construction](../TDCSG/Continuation/PolynomialCode.lean)
and [`lift_iff_polynomialTransport`](../TDCSG/Continuation/Polynomial.lean).

Each polynomial has a finite rational description. There are infinitely
many of them. The inequalities range over whole disks, and the endpoint
conditions require equality on neighborhoods. The theorem supplies an
exact criterion without a finite algorithm or a computability assumption
on the path. In particular it imposes no algebraic equation over
$\mathbb C(z)$ on the germ.

## 4. Finite affine holonomy and the least exponent

For a germ $f$ at $x$, let $\mathcal R(f)$ be the set of germs obtained
by continuing $f$ around *any* loop based at $x$ that admits a lift from
$f$. Here admissibility is tested separately for each loop from $f$.
Unlike §2.1, we impose no closure assumption on those loops. A second
loop that lifts from $f$ might fail to lift from the first return.
The constant loop includes $f$. We call these changes of branch
the holonomy of $f$. Count distinct germs even when their values at
$x$ coincide. Say $P(n,c)$ holds for $n>0$ if

$$
 (g-c)^n=(f-c)^n\qquad\text{as germs for every }g\in\mathcal R(f).
$$

By Theorem 1 this is the return of the centered power along exactly the
lifts under consideration. The power may continue along additional paths.

**Theorem 3.** The following conditions are equivalent.

1. The set $\mathcal R(f)$ is finite and each member has the form
   $uf+b$ with $u,b\in\mathbb C$ and $u\ne0$.
2. Some $P(n,c)$ holds.

Under these conditions write $m=|\mathcal R(f)|$. The least positive
exponent, even allowing the center to vary, is $m$. At *every* working
center the admissible exponents are precisely the positive multiples of
$m$, and

$$
 \mathcal R(f)=
 \{c+e^{-2\pi i k/m}(f-c):0\le k<m\}.
$$

*Proof.* First, equality of two centered $n$th powers as germs implies
$g=c+\zeta^k(f-c)$ for some $\zeta=e^{-2\pi i/n}$ and fixed $k$.
Pointwise an exponent always exists, including at zeros. One of the
finitely many exponents works on a sequence of distinct points tending
to the base. The identity theorem gives the germ equality. If $f$ is
not identically $c$ the exponent modulo $n$ is unique, even if $f(x)=c$.
This proves that condition 2 implies condition 1 and $m\le n$.

Conversely, suppose condition 1 holds. Each affine map $h(z)=uz+b$
taking $f$ to a returning germ permutes $\mathcal R(f)$. Indeed first
follow the lift from $f$ to $h\circ f$, then postcompose a lift from
$f$ to any $g$ by $h$. This realizes $h\circ g$ as a return. Injectivity
on the finite set gives a permutation. Hence all these maps fix

$$
 c=\frac1m\sum_{g\in\mathcal R(f)}g(x).
$$

If one return is identically $c$, reversing its lift forces $f$ to be
that constant and $m=1$. Otherwise take representatives near $x$ and
a common nearby point $z$ where none takes the value $c$, possible by
isolation of zeros. Shrink first so all the permutation identities for
the chosen $h$ hold. Then

$$
 0\ne\prod_g(g(z)-c)=\prod_g(h(g(z))-c)=u^m\prod_g(g(z)-c).
$$

Thus $u^m=1$ for every such map and $P(m,c)$ holds.

At any other working center the rotations obtained in the first step
already fix that center. Repeating the product argument gives $P(m,c)$
there too. Counting yields the displayed orbit. If $P(n,c)$ holds,
division of $n$ by $m$ gives equality of powers at the remainder whenever
the remainder is positive. Cancel where $f-c$ is nonzero and use simultaneous
vanishing elsewhere. A positive remainder contradicts $m\le n'$ for
every working exponent $n'$. Conversely all positive multiples work by
raising powers. See [`FiniteAffine.least`, `PowerReturns.orbit` and
`PowerReturns.card_dvd`](../TDCSG/Continuation/PolynomialHolonomy.lean)
and the [detailed proof](proofs/holonomy-polynomial.md).

The average above can be anywhere in the plane. Suppose a working center
is a generating disk center, the exponent agrees with its rotation order
and $f(x)$ lies strictly inside that disk. Then the rotations are legal
words on the values. These are additional geometric hypotheses.

### 4.1. Order-ten disk returns

From the closed overlap threshold $U_{10}=\sqrt{34-14\sqrt5}$, exactly
six dense orbits in the active core have nonidentity affine returns.
Their groups of slopes have orders $10,2,2,2,5,5$. All other active
sites have only slope one. For strict motions the same return orders
hold at points active at some smaller radius $s\ge U_{10}$. On these
orbits a holomorphic germ is path independent exactly when the degrees
of its nonzero Taylor coefficients are divisible by the return order.
At radius two this covers all noncentral sites in the open union. Each
centre has singleton strict point orbit and still admits all ten slopes,
so the same Taylor rule with order ten applies there.
[Classification and proof](proofs/walls-golden-isotropy.md) ·
[Independent review](proofs/referee-report-walls-golden-isotropy.md)

### 4.2. Exact loops, nearby returns and one analytic function

Consider a germ $p$ at $x$. A strict disk word from $x$ to $y$
with slope $u$ carries it by the inverse affine coordinate change
$$
z\longmapsto x+u^{-1}(z-y).
$$
Thus the value at $y$ is always $p(x)$, and Taylor coefficient
$c_k$ in the coordinate centered at the moving endpoint becomes
$c_k u^{-k}$. Ordinary analytic continuation in a fixed coordinate
allows the value to vary as the base point moves. Here the word
specifies how to change coordinates. [Formula in Lean](../TDCSG/Continuation/GermTaylor.lean)

For any positive order, call $u$ a limiting slope at $x$ if
endpoints with this slope come arbitrarily close to $x$. Exact
loops count. The [local criterion](../TDCSG/Continuation/ReturnGermLimit.lean)
compares three requirements.

1. **Path independence.** Words with the same endpoint transport
   the same germ. This tests $u^k=1$ for every exact loop slope
   and every $k$ with $c_k\ne0$.
2. **Coefficient continuity.** Each transported coefficient tends
   to its original value at $x$, uniformly over word choices near
   $x$. This tests the same equation for every limiting slope.
   Only finitely many slopes are possible, so one neighborhood
   works for exact equality of all coefficients at once.
3. **A common representative.** One holomorphic function on a
   neighborhood of $x$ induces every transported germ there.
   If $x$ is isolated in its strict orbit, path independence
   suffices. Otherwise the function takes the fixed value $p(x)$
   on a sequence of distinct endpoints tending to $x$. The identity
   theorem forces a constant germ, and a constant always works.

The [sevenfold example](../TDCSG/Continuation/ReturnGermLimitSeven.lean)
and its [endpoint proof](../scripts/continuation/StrictReturnEndpoint.lean)
separate these tests at zero for every $s\ge B=1.623576155884372$.
Exact loops have slope one. For each seventh root $u\ne1$ there
are strict motions of slope $u$ to nonzero points $C^j(1-u)$,
where $0<|C|<1$ comes from a [scaled model](proofs/critical-rotation-centres.md).
Consequently every germ passes the first test, precisely the series
supported in degrees divisible by seven pass the second, and only
constants pass the third.

Why does the endpoint work for strict motions? Starting at zero,
every letter preserves the algebraic integers. The distance to
the next center is an algebraic integer, since its square is the
product of a difference and its complex conjugate. The largest
pre-letter distance of a finite word is therefore an algebraic
integer. The rational number $B$ lies strictly between one and
two, so no such maximum equals $B$. Each closed active word at
$B$ works strictly there, with a margin that can depend on the word.

For $s>B$ even observing a fixed number of Taylor coefficients at **every**
reachable endpoint misses both distinctions. Given a cutoff $d$,
put $m=7(d+1)$. The germs $0,z^m,z^{m+1}$ have identical
transported coefficients through order $d$. Only the first has a
common representative. The first two pass the coefficient test.
The [examples](../scripts/walls/WindowSynthesis.lean) also give a
quantitative obstruction for $z^7$. Its transported value is zero,
so the error against the source Taylor polynomial at $y\ne0$ is
exactly $|y|^7$, even arbitrarily close to zero.

### 4.3. Reading the loop test from a fivefold orbit

Let $T(x)$ be the first radius at which the closed fivefold orbit
of $x$ is infinite. At a strict motion radius $s>T(x)$, all five
slopes occur arbitrarily near $x$. Coefficient continuity therefore
selects multiples of five, and only constant germs have a common
representative. To decide path independence, inspect two
[indexed charts of the orbit](walls.md#recovering-an-orbit-from-the-surviving-bits).
If chart zero translates onto chart one, path independence is
equivalent to coefficient continuity. Otherwise every germ is
path independent. A common erasure after alignment is allowed if
arbitrarily large disks survive.

For $s$ above the first infinite-orbit radius but $s\le T(x)$,
the strict orbit is finite and the three tests agree.
At the right tip $x=5$ the change occurs as $s$ crosses four.
At four every germ passes all three tests. Above four all five
slopes return exactly, so the two coefficient and loop tests agree
while the common representative still requires constancy.
[Classification](../TDCSG/Continuation/ReturnGermLimitFive.lean) ·
[Tip examples](../scripts/walls/WindowSynthesis.lean)

## 5. The two sides of composition

For a motion $g$ sending $x$ to $y$, and a function germ $[f]_x$, there
are two natural formulas.

| Operation | Germ | Marked value |
|---|---|---|
| Change the input coordinate | $[f\circ g^{-1}]_y$ | $f(x)$ |
| Apply $g$ to the output | $[g\circ f]_x$ | $g(f(x))$ |

The first operation carries lifts over $\gamma$ to lifts over
$g\circ\gamma$ by applying the same affine formula throughout. This
commutation law follows by composing local representatives and using
uniqueness. It makes no assertion about disk tests away from the
starting point. In particular, take $x\ne y$ joined by a legal motion.
Analytically continuing $z\mapsto z$ along the segment from $x$ to $y$
changes the marked value. No input transport between the two points
can do that. See [`push_unique` and `identity_counterexample`](../TDCSG/Continuation/BridgeTransport.lean).

Output composition gives an exact positive result for inverse functions.

**Theorem 4.** Let $q(z)=(z-c)^n$ with $n>0$. Start with an inverse
germ $u$ at $w$ with value $x\ne c$. Put
$R(z)=c+e^{-2\pi i/n}(z-c)$. Every lift of $u$ around a loop ends at
$R^k\circ u$ for a unique $0\le k<n$, and every such germ occurs.
For a generating center $c$ and $|x-c|<r$, each required rotation of
the value is a strict disk word.

*Proof.* For any entire $q$ the equation $q\circ u=\mathrm{id}$ persists
by postcomposing a lift with $q$ and using uniqueness. The chain rule
forces $q'(u(w))\ne0$. Conversely a regular point $x$ specifies a
unique inverse germ over $q(x)$ by the inverse function theorem.
Nearby regular points use the same local inverse representative.
Evaluation therefore identifies the space of inverse elements
[homeomorphically with the regular points](../TDCSG/Continuation/BridgeInverse.lean).

For the stated power map the final value is one of the $n$ distinct
points $R^kx$. The inverse germ is determined by that value, proving
equality of whole germs. Conversely move the value along

$$
 x(t)=c+e^{-2\pi i kt/n}(x-c).
$$

The local inverse at $x(t)$ depends continuously on $t$, and $q(x(t))$
is a loop avoiding zero. The entire arc stays at distance $|x-c|$
from $c$. Repeating the generator $k$ times gives the strict motion
on values. See [`Cyclic.loop`, `realize` and `strict_loop`](../TDCSG/Continuation/BridgeCyclic.lean).
In particular the number in Theorem 3 is exactly $n$ in this example.

For an observable $F$ holomorphic on $B(c,r)$, consider these inverse
lifts with all values in that disk. The corresponding continuation of
$F\circ u$ ends at $F\circ R^k\circ u$. The two germs agree precisely
when $F\circ R^k=F$ near $x$, by local invertibility of $u$.
Testing $k=1$ suffices for all of them. The identity theorem extends
this one equality to the entire disk, where it can be iterated.
See [`Cyclic.returns_iff`](../TDCSG/Continuation/BridgeObservable.lean).

## 6. Continuing a disk motion itself

Fix the two clockwise order-$n$ turns $A,B$ about $-1,1$ and a radius
$r>0$. A word is *strict* at a seed if every letter starts strictly inside
its own disk. Write $\Omega_r$ for the union of the open disks. For an
affine function $g$ represented by a word, call
$E_g=\Omega_r\cap g^{-1}\Omega_r$ its endpoint overlap. Its strict
domain $D_g$ allows any word with that same global function.
The analytic hull closes strict motions under composition, reversal and
extension of a label over a connected open part of its endpoint overlap
meeting its current domain.

**Theorem 5.** Suppose a lift starts at the germ of a strict motion $g$,
and both its base and its marked value stay in $\Omega_r$. At every time
the lift is the germ of $g$ and the hull admits $g$ there. For $n=5$ or
$n\ge7$, strict words exist at every time for **every** such lift exactly
when

$$
 0<r\le\sec(\pi/n)\quad\text{or}\quad r>T,
$$

where $T$ is the first positive radius at which all orbits in the closed
disks are infinite, using closed tests. The words may change with time.

*Proof.* The function $g$ is entire, so its lift is forced. The path stays
in one component of $E_g$. This component is open and the hull extension
rule applies. The same argument gives strict words if $D_g$ fills each
component it meets. Conversely each such component is path connected.
Starting at a strict point, follow a path to any prescribed point of the
component and lift by the entire function $g$. Any strict motion agreeing
with the resulting germ has global label $g$, by analytic uniqueness.
Thus the universal strict assertion is equivalent to fullness.
Apply the [classification of fullness](../TDCSG/Continuation/FullClassification.lean).
See [`Hull.continue_path` and `pathFull_iff`](../TDCSG/Continuation/Bridge.lean).

For five, the two thresholds are $\sqrt5-1$ and
$S=2\sqrt{4-\sqrt5}$. At $S$ put $Q=i\tan(\pi/5)$ and $p=B(Q)$.
The left turn at $p$ costs exactly $S$. It leaves the eight-point
strict orbit of $Q$, even though $p$ and $A(p)$ are interior to the
union. Points just inside the left disk approach $p$. Choose one in
the same open component of $E_A$ and join it to $p$ there. The lift by
$A$ remains in the hull and loses strict realizability at the endpoint
([`five_exit_path`](../TDCSG/Continuation/Bridge.lean)).
More precisely, at this radius a represented nonidentity label with
interior endpoints fails strict realization exactly when one endpoint
alone lies in the [eight-point orbit](../TDCSG/Continuation/FiveExact.lean).

## 7. What finite samples measure

For a strict motion $g(z)=y+u(z-x)$ the input operation multiplies
Taylor coefficient $j$ by $u^{-j}$. In order five the germs $1$ and
$(z-x)^5$ therefore carry a binary label unchanged between marked
points. On a finite sample, assign an independent bit to each orbit
meeting it and sum the elementary tensors over compatible assignments.
Reachability allows intermediate points outside the sample.

A cut of the sites makes this tensor a matrix. Each orbit split by the
cut doubles the rank, since its two possible bits must agree across
the cut. Internal bits contribute only repeated rows or columns.
Integrating the binary log rank over line thresholds and half a turn,
with factor $1/2$, gives the sum of half-perimeters of the convex hulls
of the observed classes. For a pair of distinct sites this is their
distance if related, zero otherwise. For the contact pair $p,A(p)$
in §6 the [strict result](../TDCSG/Tensor/OrbitDisk.lean) is zero,
and both closed and hull results are $2S\sin(\pi/5)$.

The degree-one labels $\zeta^a(z-x)$, $\zeta=e^{2\pi i/5}$, record
a different constraint. An arrow of slope $\zeta^k$ imposes
$a_y-a_x=-k\bmod 5$. The formal tensor basis indexes phase labels.
The functions themselves span a line. The [primitive loop at $Q$](../TDCSG/Tensor/PhaseTaylor.lean)
makes its own constraint inconsistent, giving a zero tensor. This
detects a loop missed by the binary labels.

The [tensor account](continuation-tensors.md) gives the exact cut and
Gaussian integrals, the orbit suprema and the quantitative bounds for
approximation with two errors. The Lean many-site bound requires a
common upper bound on the cut ranks of the summands supplied by one
shared tensor. The unrestricted spectral bound for different wire
products is an external result. The integrated cut rank by itself
cannot supply the spectral direct sum law.

## 8. Two closed disk loops and a clock from history growth

At order five the left and right full counterclockwise turns from
zero are strict at each $r>1$. Each has five inverse letters and
returns the point and its affine frame. Their paths wind about
different punctures and assign independent circle multipliers to the
normalized germ $(1+z)^\alpha(1-z)^\beta$. Specifying the arc
interpolation supplies this winding interpretation.

A separate choice of substitutions on these histories makes one
marked block replace its distinguished history by its literal $n$th
power. Both the length ratio and the power on the phase are then $n$.
The binary and ternary block systems each enumerate $n\ge2$ exactly
once. A root exponent is multiplied by $n$ modulo its order. On
$w^q=z$, ordinary continuation along a loop translates every exponent
by its winding modulo $q$. The [formal word and clock results](proofs/holonomy-loop-growth.md)
and [signed orbit determinant argument](proofs/physics-orbit-determinants.md)
use these as distinct operations.

## 9. Periodic Dirichlet series and their exact path domain

A periodic complex coefficient sequence defines an absolutely convergent
Dirichlet series for $\Re s>1$. The Lean construction continues it by
finite differences and repeated summation by parts. At zero mean the
continuation is entire. For general periodic coefficients, the binary
and ternary quotients cover the punctured plane, and multiplication by
$s-1$ extends across one with value the coefficient mean.

Starting from the original series germ, any complex path lifts if the
mean is zero or the path avoids one at every time. The endpoint germ
is unique, and the same criterion gives the domain of disk-word
transport on any universal word chart. The scalar results apply to
the periodic readouts in the signed orbit determinant argument. The
[continuation guide](proofs/holonomy-periodic-series.md) gives the
construction and exact examples.
[Path theorem](../TDCSG/Continuation/PeriodicSeriesPath.lean)

The [modulus-twelve state](proofs/physics-phase-compression.md) gives
a readout of mean $5/18$. Its series germ therefore lifts exactly along
paths avoiding one. It has an extra real zero strictly between $1/2$
and one. Paths may cross that zero. The written derivative test shows
that the first Taylor coefficient there is nonzero. Lean checks existence
and the nonvanishing of the zeta factor via the separate import
`TDCSG.Physics.PhaseCompression`.
[Public examples and review](proofs/referee-report-spin-compression.md)

For the finite marked tangent returns, Lean identifies the centered
even counting germ with a rational function of the squared Cayley
variable. The four-bin quarter cut expands to the modulo-eight
character at the origin of that variable. Two opposite primitive
shifts recover any supplied periodic table with zero at residue zero.
The coefficients then give the ordinary Dirichlet germ with the exact
path test above.
[Return resolvent](proofs/holonomy-return-resolvent.md) ·
[Independent review](proofs/referee-report-resolvent-selector.md)

The [clock test](proofs/physics-return-clock.md) constrains the
unshifted expansion by requiring exact agreement on a positive
contracting doubling orbit. For the multiplicative mixtures at
moduli twenty and twenty-four, translation by half a period negates
the table. The mean vanishes, so the periodic Dirichlet germ lifts
along every path from its convergence half-plane. The change from
ordinary powers to Dirichlet series is an additional operation.
[Independent review](proofs/referee-report-clock-multiset.md)

Within the family of single interior cuts, five distinct positive
exponents suffice. In Lean, agreement on those readings forces
equal offsets, equal gains, equal reflected fractions $d/M$ and
equal bases $w^{2d}$, where $d=\min(a,M-a)$ and $0<w<1$.
One gain must be nonzero and either sign works. Two calibrated
readings at $p,2p$ suffice. Written proofs show that any four
fixed positive exponents can confuse a third cut with a quarter
cut. For rational fractions, three exact readings and a fourth
exponent chosen from them suffice. This choice can require
exact real queries and has no continuous rule in the stated window.
[Five readings](proofs/holonomy-finite-clock.md) ·
[Independent review](proofs/referee-report-finite-loop.md)

The rational reading is also a generating function of first
exits of a fair walk between two barriers. Lean proves the
identity and the transform of centered counts at every positive
even length.
In the continuous limit a weighted symmetry under inversion of
the exit time yields the functional equation for four primitive
characters. This step has a written proof independent of the
Dirichlet functional equation. The positive mixture at modulus
sixteen has the symmetry too. Its coefficients fail coprime
multiplicativity, and a written argument with exact integer
checks locates a zero off the critical line.
[Exit laws](proofs/holonomy-exit-walk.md) ·
[Divisibility under refinement](proofs/holonomy-exit-refinement.md) ·
[Review](proofs/referee-report-exit-walk.md) ·
[Zero certificate](proofs/holonomy-exit-zero.md) ·
[Certificate review](proofs/referee-report-exit-zero.md)

Allow any probability law of interior cuts $t$ and average
$\cosh((1-2t)Lu)/\cosh(Lu)$. The written Fourier argument forces
every reciprocal law onto the odd nodes of an even grid $M=2r$,
with $L=\pi\sqrt r$. For that known scale and absolute calibration,
$r$ distinct positive frequencies suffice. This number is sharp
in the worst case even with deterministic adaptation. A shorter
transcript at a fully occupied reciprocal law can also come from
a strictly positive smooth density. Lean proves the equally spaced
support test, recovery of the reflected masses, the finite sine
equation test and a noise bound. The six-bin example distinguishes
support from reciprocity.
[Reciprocal grids](proofs/holonomy-reciprocal-grid.md) ·
[Exact checks](../scripts/continuation/ReciprocalGrid.lean) ·
[Independent review](proofs/referee-report-power-grid.md)

Among the alternating tables satisfying the finite sine criterion,
multiplication on coprime pairs is equivalent to rank one of the
matrix $c(un)$ with $u$ a unit and $n$ any residue. Equivalently,
the Dirichlet series on $\Re s>1$ factors as a finite Dirichlet
polynomial times one character series. Lean proves these tests at
all sizes. Four primitive tables and a six-bin law survive. At six
bins the continuation is $(1+\sqrt3\,3^{-s})L(s,\chi_{-4})$.
The extra factor has zeros at $1/2+(2j+1)\pi i/\log 3$ for every
integer $j$. No assertion about the location of the character
zeros in the critical strip is needed.
[Arithmetic classification](proofs/holonomy-clock-classification.md) ·
[Independent review](proofs/referee-report-triangle-clock.md)

A positive dyadic law on interior cuts has a completed Mellin
transform with a natural line at any real abscissa $a\ge0$.
Lean proves the obstruction and the exact path domain for the
endpoint moment. A written integral decomposition supplies the
hypotheses for the completed transform. Finite positive laws
can preserve any finite list of integrable linear readings of
the dyadic law.
[Natural boundary](proofs/holonomy-natural-boundary.md)

For an unknown positive width, two harmonic readings at a
midpoint or three at another single interior cut identify
the width and folded law. Lean proves these tests against
arbitrary probability laws on the closed interval.
For a general finite interior target of reflected support
size $m$, a written proof gives the sharp count $m+1$
at any distinct positive frequencies, even with deterministic
adaptation. It also gives sharp local error exponents, the
interval of feasible widths, and an exact reciprocity test
without a width bound.
[Single-cut recovery](proofs/holonomy-scale-recovery.md) ·
[General designs](proofs/holonomy-width-design.md) ·
[Independent review](proofs/referee-report-natural-scale.md)

### A logistic germ on a power cover

Take a normalized squared-distance logistic reading at excess $u>0$.
Set $x=e^{-u}$ and use $w=x^N$ as the base coordinate. Lean
constructs paths of analytic elements in this coordinate and proves
that a loop of winding $j$ rotates the root by $E(j)=e^{2\pi i j/N}$.
For a period-$N$ table $c$, the loop multiplies coefficient $n$
by $E(jn)$. Its Dirichlet residue at one is the same positive-sign
Fourier coefficient recovered by the exponential pole limit. The
full residue list reconstructs the germ using translated logistic
branches. A polynomial readout needs every branch with a nonzero
residue. For a primitive character the exact count is $\varphi(N)$,
and pure loops alone work exactly at degrees divisible by
$\operatorname{lcm}(N,2)$. The marked real measurement supplies
the initial germ, and the cover and coefficient table are supplied
inputs.
[Proof and examples](proofs/holonomy-thermal-cover.md) ·
[Independent review](proofs/referee-report-cover-memory-edge.md)

### One integer sample and passage through one

Take a period-$N$ table $a$ with mean zero and a real gain
$\epsilon\ne0$. Start from the uniform law plus $\epsilon$ times
the centred point mass at zero. At each step move the deviation
one site clockwise, from $j$ to $j-1$, and negate it. Pair the
result with $a$ without complex conjugation. At integer $n$ this
reads $W_a(n)=\epsilon(-1)^n a(-n)$. In the notation of the power
cover set $d(k)=N^{-1}\sum_j a(j)E(-jk)$. The periodic Dirichlet
series with coefficient $E(-nm)d(m)$ at $m\ge1$ has residue
$$
 \frac{a(-n)}{N}=\frac{W_a(n)}{N\epsilon(-1)^n}.
$$
Hence its path criterion in §9 uses just this one sample.

The chosen entire interpolation gives the thermal kernel of $d$
after clearing one geometric period. For a primitive character
of conductor $N>1$, $d$ is the inverse character times $d(1)$.
Lean proves this identification and the finite cotangent identity.
The [paired expansion](proofs/holonomy-cotangent-spectrum.md) below
gives its Mellin transform.
The [second disk](proofs/walls-marked-mean.md) can read an individual
mass using calibrated tests on a strict orbit. Fractional times
specify the input law.
[Proof](proofs/holonomy-spin-germ.md) ·
[Quartic sign test](../scripts/continuation/SpinGerm.lean) ·
[Independent review](proofs/referee-report-spin-blind-mark.md)

### Two expansions of one character reading

Supply a primitive character $\chi$ of conductor $N>1$ as the detector.
At time $-iu$ for $u>0$ and nonzero gain, divide the reading by $2\epsilon\sinh(\pi u)$.
The result is
$$
 S(u)=d(1)\sum_{n\ge1}\chi^{-1}(n)e^{-2\pi nu/N},\qquad
 d(1)=N^{-1}\sum_j\chi(j)e^{-2\pi i j/N}.
$$
The same function is a sum with denominator $\pi(n^2+u^2)$
and numerator $u\chi(n)$ for even characters or $-in\chi(n)$
for odd characters. In the odd case take positive indices in order
after pairing $n$ and $-n$. The series is conditionally convergent.

With $0<\Re s<1$, integration against $u^{s-1}\,du$ gives
$$
 d(1)(N/(2\pi))^s\Gamma(s)L(s,\chi^{-1})
 =
 \begin{cases}
 L(1-s,\chi)/(2\cos(\pi s/2)) & \chi(-1)=1,\\
 -iL(1-s,\chi)/(2\sin(\pi s/2)) & \chi(-1)=-1.
 \end{cases}
$$
Lean first proves the identity for ordinary Dirichlet partial-sum
limits. For primitive conductor above one, reflection supplies a
second analytic formula on the left half-plane $\Re s<1$. The
[glued function](../TDCSG/Continuation/StrideMellinGlue.lean)
is entire and agrees with the periodic continuation. Clearing the
trigonometric denominator and multiplying by reciprocal gamma gives
the [entire equation](../TDCSG/Continuation/StrideMellinEquation.lean).
Comparison with Mathlib's continuation is a separate proof.
The [odd clock](physics.md#68-how-large-a-clock-prepares-the-signed-law)
prepares real-time probabilities. Imaginary time and the Mellin
variable are analytic parameters.

[Proof and bounds](proofs/holonomy-cotangent-spectrum.md) ·
[Lean equations](../TDCSG/Continuation/CotangentSpectrumEquation.lean) ·
[Independent review](proofs/referee-report-prime-clock-spectrum.md)

### One rational value identifies a character row

The ordinary generating value $\sum_{n\ge1}\chi(n)q^n$ at one exact
rational $0<q<1$ determines all the coefficients, even when the
modulus is unknown. A common period reduces the comparison to a
finite polynomial. A reduced denominator of at least three separates
all periodic rows of zeros and roots of unity. At $q=1/2$, the proof
uses character reflection and the identity $\chi(4)=\chi(2)^2$.
Opposite parities would force a scaled forward prefix of modulus at
least $3/4$ and a tail of modulus strictly below $1/2$.

At irrational real settings, two distinct rows of moduli three and
eight can collide. This can also happen between two characters of
modulus 24. The rational test concerns the variable $q$ of an ordinary
generating series. The Dirichlet series uses the different weights
$n^{-s}$, and the preceding Mellin comparison uses the whole lower
imaginary ray. The exact test gives no uniform separation as moduli
grow.
[Digit proof](proofs/holonomy-digit-norm.md) ·
[Character rows and collisions](proofs/holonomy-rational-row.md) ·
[Independent review](proofs/referee-report-rational-zoom.md)

### One real reading identifies a row up to conjugation

Let $χ$ be any Dirichlet character of positive modulus $N$. Fix one
rational $0<q<1$. The [real reading theorem](proofs/holonomy-full-trace.md)
says that the single real number
$$
R_q(χ)=\Re\sum_{n\ge1}χ(n)q^n
$$
determines the entire sequence, including its zeros, up to a single
choice of complex conjugation. Its competitor can have any positive
modulus. This is an ordinary generating function. The modulus itself
can be ambiguous, as the [order-five row at levels 11 and 121](../scripts/continuation/OddTrace.lean)
shows. Conjugation preserves the reading at every real argument.
The [independent tests](proofs/referee-report-full-trace.md) include
different moduli, conjugate rows and characters of unequal orders.

**What happens at an irrational weight?** Fix two character rows of
levels $N,M$ that differ even after conjugation. There are fewer than
$N+M$ weights in $(0,1)$ where their real readings agree. Every such
weight is algebraic and irrational. In particular a single transcendental
weight also separates all rows up to conjugation.

The bound depends on the levels. For every $k$ and $0\le a<1$, two
principal characters can agree at $k$ distinct weights in $(a,1)$.
We can even specify which of the integers from one through $B$ divide
each initial level, by choosing any two starting levels. The construction
enlarges both levels while preserving those tests. Large new prime
factors make arbitrarily small changes at any fixed interior sample.
Near one, however, the fraction of integers coprime to the level
governs the leading term. Alternately lowering that fraction on the two
sides forces new crossings. The two rows and the sample weights are
chosen together. [Proof and precise quantifiers](proofs/holonomy-exceptional-reading.md)

For example, [levels 105 and 22](../scripts/continuation/ExceptionalReading.lean)
agree at **exactly two** weights in $(0,1)$. The first lies between
$0.88$ and $0.89$, the second between $0.97$ and $0.98$. Sign changes
give existence. The [upper bound](../scripts/reviews/PrimeReadingsReview.lean)
comes from Descartes' rule after changing the interval to the positive
half-line.
[Crossing diagram and exact signs](figures/physics/exceptional-crossings.svg)

**How early can two different principal rows agree?** Write $R_n(x)$
for the sum of $x^i$ over positive indices coprime to $n$. The
[sharp threshold](proofs/holonomy-principal-floor.md) is the unique
$t\in(0,1)$ with
$$
\sum_{j\ge 0}t^{2^j}=\frac{t}{1-t^2},
\qquad 0.758651<t<0.758652.
$$
For every $0<x\le t$, one reading determines the prime divisors
of the level. This includes the endpoint. To see why ties come
arbitrarily close on the right, compare level two with the product
of the odd primes through $B$. The former keeps all odd indices.
The latter keeps exactly the powers of two through $B$, plus a
tail bounded by $x^{B+1}/(1-x)$. The limit has a crossing at $t$.
Every finite product is still strictly above the competing row
there. A separate comparison excludes earlier ties when both
levels are even or both are odd. This threshold concerns the
weight of an ordinary generating series.

**Does the limiting weight distinguish more than prime support?**
Yes. The [value theorem](proofs/holonomy-mahler-value.md)
proves $t$ transcendental. Consequently a single real reading at
$t$ determines **any** character row up to one global conjugation.
The [controls](../scripts/continuation/MahlerValue.lean) put limits on this
inverse. The principal rows at 5 and 25 are identical. The principal
row of a sufficiently large prime can have a different reading
arbitrarily close to that of level one. Exact uniqueness gives no
uniform positive tolerance across all levels.

Here is the general test behind the answer. Let $b\ge2$ be an integer,
$r$ a rational polynomial with $r(0)=0$, and $x$ a real algebraic
number in $(0,1)$. Then
$$
\sum_{j\ge0}r(x^{b^j})\text{ is algebraic}
\quad\Longleftrightarrow\quad
r(X)=q(X)-q(X^b)\quad\text{for some }q\in\mathbb Q[X].
$$
The right side gives the sum $q(x)-q(0)$ by cancellation. Conversely
an algebraic sum gives a [lower bound](proofs/holonomy-mahler-height.md)
on every nonzero evaluation of an auxiliary polynomial. Choose the
polynomial so that its evaluations decay faster than that bound.
They must eventually vanish. The [algebraic argument](proofs/holonomy-mahler-tail.md)
on the resulting sequence forces the displayed polynomial difference.
At $b=2$ the summand $X$ cannot have that form, since at $X=1$ any
such difference vanishes. If $t$ were algebraic, the defining equation
would equate a transcendental number to the algebraic $t/(1-t^2)$.

**Which terms can cancel?** Organize the positive powers of $X$ into
chains $m,mb,mb^2,\ldots$ with $b\nmid m$. The [finite test](proofs/holonomy-mahler-chain.md)
adds the coefficients along each chain. The sum of readings is
algebraic exactly when every chain total vanishes. For instance,
$X^2-X^4$ gives $x^2$ at base two. At base four the powers $2$ and
$4$ belong to different chains, so the reading is transcendental
at every algebraic $x$ in the interval, even though the two coefficients
still add to zero.

For several polynomials, put their chain totals in adjacent columns.
The matrix rank over $\mathbb Q$ counts the independent readings
modulo algebraic numbers. A vector in the kernel also gives a
polynomial formula for the corresponding combination throughout
the interval. [Lean statements](../TDCSG/Continuation/MahlerChainFamily.lean)
and [worked checks](../scripts/continuation/MahlerChain.lean) distinguish this
linear question from polynomial relations between the readings.

**Can the poles alone decide the question?** For the same polynomial
$r$ and base $b$, consider
$$
 F(s)=\frac{\sum_{n>0}r_n n^{-s}}{1-b^{-s}},
 \qquad s_k=2\pi i k/\log b .
$$
Take any consecutive block of $|\operatorname{supp}r|$ indices.
For algebraic $0<x<1$ the reading is algebraic exactly when every
singularity of $F$ in that block is removable. Each chain contributes
one exponential sequence to the scaled residues. Its frequency
identifies the chain head, so a Vandermonde matrix recovers the
totals if the candidate heads are known. This gives a
[rank test for several readings](proofs/holonomy-mahler-poles.md).
Consecutiveness matters. At base four the reading for $X-X^2$
is transcendental at every such $x$, yet every even sample vanishes.
Even at base two a fixed finite menu can give arbitrarily small
residues for a transcendental reading as the degree increases.
[Sampling and precision tests](../scripts/continuation/MahlerPoles.lean)

**Which regular sampling intervals work?** Fix a positive integer
stride $d$ and any starting index $k$. The same test at
$k,k+d,k+2d,\ldots$ works for every allowed polynomial exactly when
there is no prime divisor $q$ of $d$ for which $b$ is a $q$th power.
For example every stride works at base two. At base four precisely
the odd strides work. When the test fails, for each start a polynomial
of degree below $b$ can have a transcendental reading even though
every sampled singularity is removable.
[Criterion](../TDCSG/Continuation/MahlerStrideRecovery.lean) ·
[Counterexamples](../TDCSG/Continuation/MahlerStrideCollision.lean)

With an admissible stride and start zero, conjugate symmetry saves
samples. Among the integers $1,\ldots,D$ only $D-\lfloor D/b\rfloor$
can head a chain. The samples at $0,d,\ldots,Nd$ determine the rational
rank modulo algebraic numbers for an entire finite family of degree
at most $D$ once $2N+1\ge D-\lfloor D/b\rfloor$. Here the polynomials
vanish at zero and use the same base and algebraic input in $(0,1)$.
[Rank theorem](../TDCSG/Continuation/MahlerStride.lean)

For a fixed candidate set of heads, [the precision estimate](../scripts/continuation/CorrelationPrecision.lean)
bounds the change in each reconstructed chain total in terms of
the degree, stride, number of heads and error in the scaled
residues. The [proof and comparison with spatial observations](proofs/correlation-synthesis.md)
explain why this estimate needs a bound on the candidate exponents.

There is a sharp price for getting close. For a tie below
$0.758652$, the [least possible larger level](proofs/continuation-price-floor.md)
is the product $L=307444891294245705$ of the odd primes through 47.
The least possible larger cyclotomic degree is $85287729364992000$.
The **same** pair $(L,2)$ attains both minima. A much smaller pair
$(111546435,2)$ has [a tie](../scripts/continuation/PriceFloor.lean) between
$0.758652$ and $0.76$. The [independent tests](../scripts/reviews/ResolutionReview.lean)
put $t$ strictly between $0.7586512733$ and $0.7586512734$.
They also give admissible orders $(L,5)$ and $(8,8)$ attaining
both size minima and disagreeing on the golden two-contact test.
Through $19/25$, replace the odd level by the product of the first
$s$ odd primes, where $s$ counts its distinct prime divisors.
Replace the even level by two. The [new pair](proofs/resolution-synthesis.md)
ties no later, strictly earlier if the odd prime support changed.
[Coefficient diagram and price bounds](figures/physics/principal-prime-price.svg)

The [general test](../TDCSG/Continuation/ResolutionFamilies.lean)
applies to any family of ordered pairs of positive levels. It has
ties approaching $t$ from above exactly when, for every cutoff
$B\ge2$, some pair can be put in this order. The first level is
odd and divisible by every odd prime through $B$. The second is
even and divisible by none of them. The pair can change with $B$.
A single tie $x\le 19/25$ forces the pattern through $B$ whenever
$x-t<t^B/9$.


**What does a rational observation tell us about the modulus?** A prime $p$
divides $N$ exactly when $χ(p)=0$. Thus the real reading determines
the set of prime divisors of $N$. Conversely, if two levels have the
same prime divisors, their principal characters have identical rows.
So the statistics of the level that can be recovered for every input
character are exactly those depending only on its prime divisors.
[Level criterion](../TDCSG/Continuation/OpeningSynthesis.lean)

For example, choose the level to be the least common multiple of two
disk orders greater than one. The reading then detects whether the
golden mechanical sequence admits spellings of arbitrarily high
minimum cost with two consecutive forced contacts. This uses the
[contact theorem](proofs/critical-sturmian-two-rims.md) and the test
$χ(5)=0$. The choice of level is part of the experiment. Principal
characters of levels 5 and 25 agree, although the two cyclotomic
fields have different degrees.

Now require the two pairs of disk orders to give opposite answers
to the golden test. Put the pair requiring the two contacts first.
For each pair prescribe the number of possible signed turn residues
at one unrestricted affine motion. [The disk criterion](../TDCSG/Continuation/Resolution.lean)
allows principal ties arbitrarily close above $t$ exactly when
the first count is odd and the second is a power of two, including
one. The only possible **common** count is one. We may also fix any
positive rational ratio of the two field degrees and demand at
least $k$ additional ties above any fixed $a\in(t,1)$. The
prime 5 fixes which level has to be odd.

The distinction shows up on individual disk motions. Fix a global
affine motion represented by an unrestricted word. Record the
left turn total modulo its order. With both orders five, the motion
determines this residue. With both orders 25 there are exactly five
possibilities, even for the identity. In general, writing
$l=\operatorname{lcm}(m,n)$ with $m,n>1$, the number is
$\gcd(m,n)/\Phi_l(1)$. This count also [bounds the lengths of
reduced translation words](supercritical-radii.md#when-does-optimization-over-spellings-attain-its-infimum).
[Residues over one motion](../TDCSG/CriticalRadius/SpellingReductionKernel.lean)

The [inverse problem](../TDCSG/Continuation/SeparationSynthesisArithmetic.lean)
has three different answers. Write $D(m,n)$ for this residue count
and take $l>1$.

* Fix the level $l$ exactly. The possible values of $D(m,n)$ over
  orders $m,n>1$ with least common multiple $l$ are precisely the
  positive divisors of $D(l,l)$.
* Fix only the principal reading at a rational weight in $(0,1)$.
  A positive count $d$ is possible exactly when all its prime divisors
  divide $l$. Even for one such $d$, the degree of the rotation field
  can be arbitrarily large. For example the principal reading of
  level five is compatible with count 25, but excludes count seven.
* Supply the field degree too. Now the level is determined, since
  the ratio of Euler's totient to the level depends only on prime
  support. The pair of disk orders can still be ambiguous.

For comparison, at [exceptional weights](../TDCSG/Continuation/SeparationSynthesis.lean)
for every finite $k$ and every $0\le a<1$, there is a pair of
principal rows that agree at $k$ distinct weights in $(a,1)$
while only one side supports the golden two-contact construction.
The counts $d,e$
on the two sides can be prescribed exactly when both are positive
and five does not divide $e$, the count on the side without the
golden construction. Even the ratio of the rotation-field degrees
can be any prescribed positive rational. At orders $(15,7)$ and
$(8,13)$ both fields have degree 48, both counts are one and the
readings coincide for some weight between $4/5$ and $17/20$.
[Balancing the degrees](proofs/holonomy-degree-balance.md)

The [carry proof](proofs/holonomy-real-thermal.md) handles reduced
denominators at least three. One half is the difficult case. Integer
tests of roots of unity give small signed digits on which binary carries
can be controlled. The [odd-order tests](proofs/holonomy-odd-trace.md)
illustrate how to separate a phase from the other inverse pairs.
For general orders, two distinct pairs can agree in every such test
at one index. The [fifth-root example](../scripts/continuation/FullTrace.lean)
shows how passing to fourth powers can reveal a difference.

If the characters have equal signs at $-1$, a value outside the
[twelfth roots and zero](proofs/holonomy-twelfth-carry.md) lets us
recover the other traces through products. For opposite signs a
divisibility condition at index two forces the small alphabet. The
twelfth-root calculation then rules out this case. Multiplicativity
keeps the choice of conjugation consistent across indices.

There is also a [precision guarantee](proofs/holonomy-reading-norm.md).
For two rows inequivalent under conjugation at levels $N,M$, let
$δ=R_{1/2}(χ)-R_{1/2}(ψ)$ and $d=[\mathbb Q(δ):\mathbb Q]$. Then
$$
|δ|\ge\operatorname{lcm}(2^N-1,2^M-1)^{-d}.
$$
The [level-eleven calculation](../scripts/continuation/ReadingNorm.lean) includes
an order-five pair and a sharp rational example. The bound depends on
the levels and the degree. An exact reading and a reading with a fixed
error tolerance are different identification problems.


### What the stride spectrum recovers

The [one-flag experiment](proofs/physics-pulse.md) gives a table
$P_n$ sending column $x$ to row $nx$ modulo $N$. The
[period test](walls.md#how-many-ticks-identify-the-order) suffices
to reconstruct these tables with an external delay reference.
On functions of the units prescribe $T_u f(x)=f(xu)$. Among complex
linear actions of the multiplicative monoid extending these translations,
one uniquely maximizes the rank at every stride simultaneously.

Iterate $P_n$ until the image stops shrinking. Average $T_u$ over the
units agreeing with $n$ there. If the remaining image has $d$ sites,
the rank is $\varphi(d)$. At $N=12$, strides two and three each give
rank two, and their product gives rank one. On each character line
the maximizing action supplies the inducing primitive character.
Other extensions can discard additional lines.

For any such extension $B$ and rational $0<q<1$, the unordered
spectrum of
$$
 (1-q^N)^{-1}\sum_{j=1}^N q^j B_j
$$
determines $B$ at known $N$ in the prescribed unit labels. The
[rational test](#one-rational-value-identifies-a-character-row)
recovers each row. Its restriction to units identifies the line.
Across distinct orders equal spectra require doubling an odd order,
which always gives equality for the maximizing actions. The spectrum
alone cannot register the physical sites.
[Construction and measurement counts](proofs/holonomy-stable-stride.md) ·
[Lean entry point](../TDCSG/Continuation/StableStride.lean) ·
[Independent review](proofs/referee-report-duration-stride.md)

### What one calibrated entry misses

At $q=1/2$ two different stochastic extensions at level 2716
give the same entry from unit 1 to unit 101. At level 3783 the
same happens from 1 to 2428. The unit labels stay fixed. Each law
averages over selected coordinates when the stride loses a factor.
The difference between the entries cancels because two arithmetic
progressions are shifted by four or three places respectively.
In the corresponding Dirichlet series each pair has just one
positive real coincidence after subtracting the common pole, in
$(740,741)$ or $(1278,1279)$ respectively. A first derivative
separates the entries there. The proof of this last test is written.

For a character line with first differing coefficient at $p$, Lean
bounds the distance between readings at rational $0<q\le1/2$ by
$q^p/16$ from below and $2q^p$ from above. The first difference
is at a prime dividing the level. The same bounds hold in Euclidean
operator norm using the first stride at which the operators differ.
For unordered spectra a written example at $28\ell$ keeps this
first stride at seven. At $q=1/2$ the smallest possible maximum
distance between matched readings tends to zero as the prime
$\ell$ grows.
[Calibrated entries and matching](proofs/holonomy-entry-collision.md) ·
[Lean entry point](../TDCSG/Continuation/EntryCollision.lean) ·
[Independent review](proofs/referee-report-entry-collision.md)

### The Mellin integral of the stride matrix

Use the same extension $B$ and form
$\mathcal L_B(s)=\sum_{n\ge1}B_n n^{-s}$. For any row
$a(j)=(B_jv)(x)$, use the row mean and the nonzero gain to calibrate
the spin reading on the lower imaginary ray. From the resulting
cotangent sum subtract both
$ia(0)/u$ and the constant from the nonzero sites. The integral
against $u^{-s}\,du$ now converges absolutely for $1<\Re s<2$.
It gives the even and odd parts of $\mathcal L_B(s)v$ at $x$,
weighted by $i\pi/\sin(\pi s/2)$ and $\pi/\cos(\pi s/2)$.

At one the matrix residue is the uniform projection for the
maximal extension and $\varphi(N)/N$ times that projection for
extension by zero. Lean checks the residue limit of the determinant
and its Euler product. The checked local factor comparison makes the
determinant residue nonzero for every extension. Changing the extension
preserves the determinant zeros with multiplicity in $\Re s>0$.

At a fixed labeled level the determinant function determines every
stochastic extension exactly when the units modulo $N/p^{v_p(N)}$
form a cyclic group for each prime $p\mid N$. For arbitrary complex
extensions, $p$ itself must generate that group. The written
converses give collisions even with the ranks supplied, first at
24 and 14 respectively.
[Integral and determinant proofs](proofs/holonomy-stride-mellin.md) ·
[Lean entry point](../TDCSG/Continuation/StrideMellin.lean) ·
[Independent review](proofs/referee-report-spin-stride-entry.md)

### Recovering an anonymous stride block

Given a repeated coefficient block from one unit-basis entry, take its
least positive period. Its unit positions determine the column-to-row
ratio. Unit covariance then reconstructs every stride operator,
including stride zero. The modulus can also be twice that period when
the period is odd and the idempotent discarding the two component
keeps every line. Otherwise the modulus equals the period.

At an odd doubling, the odd section gives the smaller-level law. The
correction subtracts its composition with the complementary projection
on the even strides. On each line this accounts for the optional Euler
factor at two. Lean checks the operator formula, the comparison with
the original-modulus Dirichlet $L$-function and the nonzero determinant
residue at one. The complete block determines the primitive functions
and the selected local factors on the reconstructed character lines.

One suitably chosen real value above one distinguishes any finite
known menu after identifying identical sequences. At levels 14 and 24
one specified stride entry separates each determinant collision. At
level 66 two choices on a quadratic line agree at one and have
different first derivatives. The general derivative bound uses
labelled character readings and a nonzero common primitive factor.
[Recovery and finite tests](proofs/holonomy-anonymous-stride.md) ·
[Independent review](proofs/referee-report-anonymous-stride.md)

### Positive real samples of a Dirichlet entry

For a periodic table $a$ write $R_a(s)=(s-1)L_a(s)$ and fill in
$R_a(1)$ with its mean. Read $R_a$ at positive real points. At a
repeated point use consecutive derivatives starting at order zero.
For proposed periods $N,M$ the exact number of complex readings
needed for arbitrary tables is
$$
 D=N+M-\gcd(N,M).
$$
Any such list of length $D$ suffices. The two periodic spaces
intersect in the tables of period $\gcd(N,M)$, giving the lower
bound by dimension. For the upper bound the written proof takes
the Mellin transform of $-(t f(t))'$, where
$f(t)=\sum_{n\ge1}(a_n-b_n)e^{-nt}$. Each nonzero real or
imaginary part of the differentiated kernel has at most $D-1$
sign changes. Multiplication by a shifted logarithm removes
one sign change. Rolle's theorem then counts real zeros with
multiplicity.

For one period $N$ the Lean proof at a single centre takes $N$
readings above one or at one and $2N-1$ in the open strip. At one
the first datum is the residue. For equal means, take $N-1$ readings
of the entire difference at any positive centre. A known last
coefficient saves one more when $N\ge2$.

This distinguishes entries even when one rational delay fails.
Two extensions at level six have the same ratio-five generating
value $4/21$ at $q=1/2$. Their Dirichlet entries meet exactly once
above one, between two and three. Lean proves that their first
derivatives differ there. Existence and uniqueness have a written
proof. Recovering the full action from an entry uses the prescribed
unit translations and leaves the possible lift of an odd level to
its double invisible.
[Sample theorem and entry reconstruction](proofs/holonomy-real-jet.md) ·
[Lean entry point](../TDCSG/Continuation/RealJet.lean) ·
[Independent review](proofs/referee-report-jet-location-duration.md)

### Parallel logistic readings of an alternating kernel

For even block length $m$, let $p$ have degree below $m$, constant
coefficient zero, nonnegative real coefficients and a positive coefficient
of $x$. With two positive real inverse widths, the exact total degree for
$p(x)/(1+x^m)$ is $m$ using plain probes and $m/2+1$ with a slow probe
along a quarter-turned complex ray. The only optimal sorted inverse widths are
$1,m$ in the normalized coordinate. Access to the reverse ray is a
measurement hypothesis. At the canonical widths the complex-table
criterion tests the coefficients of $pD^d$ between $d\deg D$ and $m$
for budget $d+1$. Here $D$ is the slow denominator, with one or two
linear factors. Lean checks both this criterion and the width rigidity.
[Proof and physical calibration](proofs/holonomy-thermal-tensor.md) ·
[Independent review](proofs/referee-report-thermal-spin-spectrum.md)

A literal one-center exterior word also lifts the normalized reading
to a spin coordinate. Its $2N$th power gives the base used for one
loop per letter. At five, the four required branch slots synthesize
the initial quadratic-character kernel. A marked squared-chord
observer gives the same kernel, and tracing the two sheets gives its
negative at squared odds.
[Exterior lift and trace](proofs/walls-spin-odds.md) ·
[Physical chart](physics.md#67-exterior-odds-and-a-marked-chord)

The chord observer at odd prime order gives an odd-period character
on the regular polygon. That period is incompatible with a normalized
alternating thermal block. The chord test checks complete multiplication
using a finite table of factors and their products.
[Polygon multiplication test](proofs/holonomy-multiplicative-spectrum.md)

### Cyclic acquisitions and phase budgets

A marked cyclic detector multiplies its coset shifts to read
$g^{[G:H]}$. At level $31\cdot43\cdot71$ with phase budget 105, three
single-divisor acquisitions are necessary and sufficient to generate
all characters of order dividing 105. The measured outputs can be
packed into two cyclic slots of 105 phases each. At eight a directed
reading at four and a chord reading at eight recover every unit
stride together. The gate for zero extension uses the full circle
at the original level.
[Sensor and packing proofs](proofs/holonomy-cyclic-sensor.md) ·
[Lean](../TDCSG/Continuation/CyclicSensor.lean) ·
[Independent review](proofs/referee-report-spin-sensor.md)

## 10. How well can two branch readings be distinguished?

Suppose one loop carries every coordinate of a finite-dimensional
holomorphic vector germ $f$ to the corresponding coordinate of $g$.
For nonzero germs, any constant squared normalized Hermitian overlap on
a neighbourhood is one. The readings then span the same line wherever
they are nonzero near the base point. The proof builds an algebraic
chain from the homogeneous equations transported by the original loop.
Its Gram matrices would separate infinitely many unit vectors by a
fixed distance if the fidelity were strictly between zero and one.
[Proof and scope](proofs/holonomy-branch-detector.md) ·
[Independent review](proofs/referee-report-branch-detector.md)

A square-root loop changes the sign of the scalar reading and preserves
its line. Adding a fixed reference coordinate gives distinct lines.
The squared overlap of $(1,\sqrt z)$ and $(1,-\sqrt z)$ is
$((1-|z|)/(1+|z|))^2$. They are therefore orthogonal on the unit
circle, and their fidelity varies in every neighbourhood of $1$.
[Lean examples](../TDCSG/Continuation/BranchDetectorExamples.lean)

On the whole annulus $R^{-1}<|w|<R$, $R>1$, with $z=w^2$, this
two-coordinate example minimizes the worst squared overlap among
all nowhere-zero holomorphic two-coordinate detectors $f(w)$ paired
with $f(-w)$. The optimal supremum is $((R^2-1)/(R^2+1))^2$. For
independent columns the reflection acting by $+1,-1$ on their lines
is holomorphic and odd. Its squared entry norms sum to $4/(1-c)-2$,
where $c$ is the squared overlap. The two-circle energy inequality
for odd functions forces the bound without boundary values.
[Sharp theorem](../TDCSG/Physics/AnnulusGram.lean) ·
[Written equality and higher-dimensional cases](proofs/tensor-annulus-gram.md) ·
[Independent review](proofs/referee-report-scan-annulus.md)

## 11. When a finite set of returns rules out a differential equation

A polynomial differential relation of total degree at most $d$ and
involving derivatives through order $n-1$ can be ruled out by $d$
blocks of jumps. For each block the $n$-component jet vectors must
span near the base on a punctured disk. For every choice of one or
zero jumps per block, a loop must realize the combined jet change
and return the coefficients. Lean proves the interpolation and the
transport through `TDCSG.Continuation`. Its square-root example
shows that this test can succeed when the marked values coincide.

For the detuned tangent kernel, a written argument computes the
finite permutations and balanced logarithm windings of the frequency
branches. Independent choices on disjoint sheets supply the jet blocks.
At a fixed nonintegral exponent all periodic residue-class sums are
differentially algebraically independent in the detuning parameter.
At a nonzero integral exponent and even period, one matched sum
satisfies a linear differential equation and the remaining rank is
one less than the period. At poles in the exponent use the constant
Laurent coefficient as a germ in the detuning.
[Proof guide](proofs/holonomy-jet-obstruction.md) ·
[Independent review](proofs/referee-report-jet-record.md)

## Questions left by the proofs

1. Can the path criteria be made effective for a specified class
   of paths and input functions? For residue charts, a differential
   equation may determine all overlap jets from finitely many values.
   For the word atlas, bound word length as $\delta$ shrinks.
   For polynomial approximations, seek certified convergence bounds.
2. Which inverse surfaces arise by gluing the two cyclic quotient charts
   along their lens? Theorem 4 determines the action for one chart.
   Passing through the overlap requires controlling the domains of lifts.
3. Can one construct a planar spectral system in Lean with the prescribed
   values on all shared indices and prove the unrestricted two-error
   bound? The [cut obstruction](proofs/tensor-cuts.md) explains why
   choosing the largest summand on each cut is insufficient.

The [path proofs](proofs/holonomy-bridge.md), [polynomial and holonomy
proofs](proofs/holonomy-polynomial.md) and [research directions](planning/continuation-directions.md)
give further details.
