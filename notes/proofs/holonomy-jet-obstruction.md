# Finite loop tests for polynomial differential equations

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A polynomial in $f,f',\ldots,f^{(n-1)}$ of total degree at most $d$
can be excluded by finitely many analytic continuations. It suffices
to have $d$ blocks of $n$ changes, with independent jets in each block,
and to realize one or no change from each block simultaneously. The
test uses at most $(n+1)^d$ terminal germs, including the original.

The [interpolation lemma](../../TDCSG/Continuation/JetObstructionBasic.lean),
[analytic criterion](../../TDCSG/Continuation/JetObstruction.lean) and
[square-root example](../../TDCSG/Continuation/JetObstructionExamples.lean)
are Lean proofs. The application to detuned spectra below is a written
proof. The joint result for periodic weights extends the scalar argument.

## The finite test in Lean

In `TDCSG.Continuation.JetObstruction`, `eq_zero_of_blocks` works over
any field $K$ of characteristic zero. Take $B_i\subset K^\sigma$ with
$\operatorname{span} B_i=K^\sigma$, $1\le i\le d$, and $b\in K^\sigma$.
For $P$ of total degree at most $d$,

$$
 \left[\forall v_i\in B_i\cup\{0\},\quad
 P\left(b+\sum_i v_i\right)=0\right]\quad\Longrightarrow\quad P=0.
$$

For $d=0$ evaluate the constant at $b$. Otherwise, for each $v\in B_1$,
$P(X+v)-P(X)$ drops a degree by cancellation of the highest terms.
It vanishes on the choices from the remaining blocks, so induction
makes $v$ a period everywhere. For fixed $x$, $P(x+tv)$ is constant
at all natural $t$, hence constant as a polynomial. Periods therefore
contain the span of $B_1$. Evaluation at $b$ finishes the proof.
Repeated blocks are allowed. The block count is sharp even on a line.
With $d-1$ copies of $\{1\}$ and $b=0$, the degree-$d$ polynomial
$\prod_{k=0}^{d-1}(X-k)$ passes every test. In characteristic $p$,
$p$ copies would miss $X^p-X$.

`AnalyticPath.Lift.deriv` and `Lift.iteratedDeriv` differentiate a
[continuation](holonomy-bridge.md) on the same path. Differentiation
is continuous on the space of function elements since each local
representative differentiates on its own sheet. `lift_eval` transports
the entire differential expression along with its coefficients. By
uniqueness of lifts the zero expression returns as zero.

* `eq_zero_of_lifts` allows a commutative semiring of coefficients
  evaluated by homomorphisms $c_z$ into $\mathbb C$. An element whose
  evaluations vanish throughout some punctured neighbourhood must be
  zero. Every coefficient must lift to itself on each chosen loop.
  The jet changes need only span throughout some punctured neighbourhood.
  There are finitely many choices, so all identities hold together
  after shrinking. Apply the block lemma pointwise and read coefficients. The
  hypothesis supplies each combined terminal on a loop of its own.
* `eq_zero_of_polynomial_lifts` specializes to $\mathbb C[z]$. The
  degree bound counts only the jet variables. Clearing denominators
  gives the corresponding mathematical conclusion over $\mathbb C(z)$.
* `eq_zero_of_jumps` accepts analytic functions $D_{ij}$ and actual
  lifts from $f$ to $f+\sum_i D_{i,j_i}$, allowing skips. The vectors
  are `jet n`, derivatives of orders $0,\ldots,n-1$ without factorials.
  The number of options per block can exceed $n$.
* `squareRoot_collision` applies this to $(z-1)\sqrt z$ at $1$.
  Its [loop](../../TDCSG/Continuation/ResidueExamples.lean) changes the
  sign. Both values are zero at $1$, yet the jump spans at nearby
  points, excluding degree one in the value. The square equals
  $(z-1)^2z$. This example limits what one block can prove.

Run `lake build TDCSG.Continuation.JetObstructionExamples` to check all
three modules. The finite test assumes the lifts. Constructing them,
or verifying their ranks from the frequencies below, is separate work.

## From independent germs to jet blocks

For $n$ analytic germs independent over the constants, elementary row
operations give a basis with strictly increasing orders $m_i$ at the
base. At each step take the smallest finite order in the remaining
space and eliminate its leading coefficient from a complement.
In the determinant of derivatives of orders $0,\ldots,n-1$, the
coefficient of degree $\sum m_i-\binom n2$ is the product of the
leading coefficients times the determinant of the falling factorials
$(m_i)_k$. This is a Vandermonde determinant, hence nonzero. Factoring
the powers formally in Laurent series also handles $k>m_i$.
This Wronskian is therefore nonzero throughout a sufficiently small
punctured disk. Only independence within each block is needed.

**How many terminals are needed?** At any nearby point where all
blocks span, evaluate the monomials of degree at most $d$ on the
candidate terminal jets. By the block lemma this matrix has full
column rank $N=\binom{n+d}{d}$. Select $N$ rows with nonzero
determinant. The same determinant is a nonzero analytic germ, so these
$N$ terminal **identities** suffice to recover or exclude the analytic
coefficients locally. Fewer rows cannot be injective on the full space
of degree-bounded polynomials at one point. Scalar evaluations at
one point alone cannot establish identities of analytic coefficients.
This compression is a written consequence.

For several functions concatenate their jet vectors. The polynomial
lemma applies without change. The preceding scalar transport proof
applies separately to each function on the same path and then to their
polynomial expression. Meromorphic coefficients single-valued on the
regular parameter domain also work in this written argument. Clear
local poles at the base, then deform the finitely many loops away from
the other isolated poles within their homotopy classes in the covering
domain below. A meromorphic zero identity also continues across those
poles as an identity of meromorphic germs.
The conclusion for all $n,d$ is differential algebraic independence,
meaning there is no nonzero polynomial in finitely many derivatives
with coefficients in the given field.

## Detuned frequencies after the disk limit

Use the [tangent transfer kernel](physics-tangent-spectrum.md#from-a-finite-matrix-to-arithmetic)
as the $a=0$ case. In the logistic profiles at width $h$, displacing
the squared radius parameter from $1/4$ to $1/4-ah$ replaces each
logit $\ell(x)=\log((1-x)/x)$ by $\ell(x)-a$. The limiting cut
$\ell(x)+\ell(y)>2a$ reads $y<(1-x)/(1+(e^{2a}-1)x)$.
In the two-circle formula the linear term of $Y^2$ becomes
$h(\ell(x)+\ell(y)-2a)/2$, with the same nonpositive quadratic
term as at tangency. On compact interior boxes with strict slack,
the angle and its first derivatives are $O(\sqrt h)$, so the
winding update contracts and realizes each side choice there. All
records obey the closed cut up to the winding error $1/N$. Its
boundary and the cube faces have zero volume, so the normalized
record count tends to the cyclic volume for fixed real $a$ and
period as $N\to\infty$ and $h\to0^+$. This is a distinct-record
count for the auxiliary step. The physical two-block word uses
its even periods.

For real $a$, $x(t)=(e^{2at}-1)/(e^{2a}-1)$ changes that boundary to
reflection $t\mapsto1-t$. Multiplying by $\sqrt{x'(t)}$ in the
unitary change of coordinates gives

$$
 K_a(t,u)=c(a)e^{a(t+u-1)}[t+u<1],\qquad c(a)=a/\sinh a.
$$

Use $x(t)=t$, $c=1$ at zero. The rest concerns the **unscaled**
operator $K_a/c$. Complex loops vary $a$ in this limiting kernel.
There is no assumption of disk motions at complex radii.

A nonzero eigenvalue $v$ satisfies
$v(f'-af)(t)=-f(1-t)$ and $f(1)=0$. Thus $-f''=k^2f$,
$k^2=v^{-2}-a^2$, and $f'(0)=af(0)$. Substituting
$f(t)=\sin(k(1-t))/k$ gives $\cos k+a\operatorname{sinc}k=0$
and $v=\operatorname{sinc}k$. Conversely the addition formula
gives the first-order identity, and integration recovers the
eigenproblem. Take the limit at $k=0$. Differentiation gives
injectivity, so compact self-adjoint spectral theory gives completeness
for real $a$. Put $T=k^2$ and fill the removable values at zero.

$$
 A(T)=-\cos\sqrt T/\operatorname{sinc}\sqrt T,\qquad
 V(T)=\operatorname{sinc}\sqrt T,\qquad A(T)=a.
$$

On each fibre $V^2=1/(T+a^2)$, so the eigenvalues are distinct
and nonzero. Label the roots at $a=0$ by
$\omega_j=(j+\tfrac12)\pi$, $T_j=\omega_j^2$,
$V_j=(-1)^j/\omega_j$, $j\ge0$. Hereafter $V_j(a)=V(T_j(a))$.

### Which loop changes are possible?

Delete the critical values of $A$ and optionally the nonzero poles of
$c$. The covering over this domain is connected. On logarithms
$L_j=\log V_j$ with any initial choices, the group consists exactly of

$$
 L_j\longmapsto L_{\pi(j)}+2\pi i n_j,\qquad
 \pi\ \text{finitely supported},\quad
 n\in\mathbb Z^{(\mathbb N)},\quad \sum_j n_j=0 .
$$

1. **Critical points.** At $T=0$, $A=-1+T/3+O(T^2)$.
   Elsewhere the derivative in $k$ is
   $(k-\sin k\cos k)/\sin^2 k$. At a critical point the numerator
   has derivative $2\sin^2 k\ne0$, giving simple ramification.
   Then $a=-\cos^2 k$, $T=-a(1+a)$, so critical values are distinct
   and locally finite. Zero is regular. For $k=x+iy$ critical,
   $y\ne0$ and $2y=\cos(2x)\sinh(2y)$, so
   $\Re a=-1/2-y\coth(2y)<-1$, away from the scalar poles.
2. **Uniform high sheets.** For $|a|\le B$, large roots obey
   $|\cot k|\le B/|k|$. Outside disks of radius $1/4$ about the
   half-odd multiples of $\pi$, periodicity and the limits at both
   imaginary ends bound $|\cot k|$ away from zero. Rouché on each
   sufficiently high disk gives one simple root, holomorphic over
   the whole parameter disk. Identify opposite signs. On
   $|k|=J\pi$ for large integral $J$ the same bound excludes roots.
   Inside $|T|=(J\pi)^2$ the entire equation
   $\cos\sqrt T+a\operatorname{sinc}\sqrt T=0$ gives a proper
   finite family. These two descriptions give evenly covered
   neighbourhoods at regular values. The total space is the
   $T$-plane minus a countable set, path connected by polygonal paths.
3. **Permutations.** Every loop lies in a disk with finitely many
   punctures. Small turns with access paths generate its loop group.
   Each exchanges two labels or acts trivially. Transitivity makes
   the graph of exchanges connected, and exchanges along a finite path
   generate the exchange of its endpoints.
4. **Windings.** High-sheet logarithms return unchanged. The product
   of the remaining $V_j$ extends over the parameter disk with no
   zeros by symmetry and removable singularities at collisions.
   Thus total winding is zero. To wind one specified label, travel
   on its sheet in the $T$-plane to a small circle about $\pi^2$,
   a simple zero of $V$, turn once, and retrace the access path.
   Choose the radius to avoid the countable exclusions, which can
   accumulate at that pole of $A$. Project by $A$. This fixes the
   specified label and adds one winding there. Correct any permutation
   of other labels by conjugated small critical turns. Each fixes
   the logarithms off its exchanged pair, since its access path cancels.
   Subtract from the resulting pure winding its conjugate exchanging
   the specified label and a fresh one. This yields a unit difference.
   Conjugation supplies every pair, generating the balanced lattice.
   These commutators and critical turns have zero winding of $c$.

### Arithmetic germs and finite parts

Let $W_j(a,s)=\exp(s\log((-1)^j V_j(a)))$ with logarithm initially
real. For periodic weights $b_j$, write

$$
 F_b(a,s)=\sum_{j\ge0} b_j W_j(a,s),\qquad
 F_\epsilon(a,s)=\sum_{j\ge0}(-1)^{\epsilon j}W_j(a,s),
 \quad\epsilon=0,1 .
$$

Begin on $\Re s>1$. Uniformly on bounded parameter disks, for large
$j$ put $t=\omega_j^{-2}$ and $k_j=\omega_j+u/\omega_j$. The equation
$(1+tu)\tan(\sqrt t\,u)/\sqrt t=a$ is analytic in $t,u$ at
$(0,a)$ with derivative one in $u$. Thus

$$
 W_j=\omega_j^{-s}\big((1+tu)^2+a^2t\big)^{-s/2}.
$$

Use the logarithm near one. Subtracting the first $B$ Taylor terms
leaves a normally convergent remainder on $\Re s>1-2B$ locally
uniform in both variables. The subtractions are
[periodic Dirichlet series](holonomy-periodic-series.md) at $s+2b$
for $0\le b<B$, with finitely many terms removed and the scale
$(2/\pi)^{s+2b}$. Hence only simple poles at $1,-1,-3,\ldots$
are possible, and mean-zero weights give entire continuation in $s$.
Each loop changes finitely many terms, an entire difference in $s$.
At a possible pole use the **constant Laurent coefficient at $s=s_0$
as a germ in $a$**, even if the residue happens to vanish at $a=0$.
The residues come only from the regular high-sheet expansion and
return unchanged. Each finite loop difference is evaluated at $s_0$.

Rescaling requires care. At $s=s_0$ with residue $R(a)$ and finite
part $H(a)$ the scaled finite part equals
$c^{s_0}(H+\log(c)R)$. The loops above may all be chosen with zero
scalar winding, so each change simply acquires the common nonzero
factor $c^{s_0}$. This argument concerns fixed $s$ and derivatives
in $a$ only.

## Joint obstruction for periodic weights

For a period $r\ge1$ let $G_c$ denote $F_b$ with
$b_j=[j\equiv c\bmod r]$, $0\le c<r$. Fix $s$ and take finite
parts as above. Differential transcendence degrees in this section
are over $\mathbb C(a)$.

| Exponent | Differential transcendence degree of all $G_c$ | Independent subfamilies |
|---|---:|---|
| $s\notin\mathbb Z$ | $r$ | All classes together |
| $s=p\in\mathbb Z\setminus\{0\}$, $r$ even | $r-1$ | Any $r-1$ classes |
| $s=0$ | $0$ | All are constant |

First, any finite list of distinct $W_j(\cdot,s)$ is linearly
independent over $\mathbb C$ when $s\ne0$. In a putative relation,
wind one selected sheet once and compensate on a fresh sheet.
For nonintegral $s$, subtraction isolates the selected term times
$q-1$, $q=e^{2\pi i s}\ne1$. For a nonzero integer, exchange the
selected label with a fresh one. At $a=0$ the unequal magnitudes
make their $p$th powers different. Again subtraction forces the
selected coefficient to vanish.

* For **nonintegral** $s$, choose disjoint pairs $i,j$ within each
  class. A balanced winding gives the jump
  $(q-1)W_i+(q^{-1}-1)W_j$ in that class only. The jumps are
  independent because their supports are disjoint. In each of $d$
  blocks use $n$ fresh pairs per class. The Wronskians give a basis
  in each coordinate group, hence a spanning block in $\mathbb C^{rn}$.
  The pure windings commute and give every required sum. Thus the
  joint test excludes all polynomial relations of order below $n$
  and degree at most $d$. In particular $F_0,F_1$ together are
  differentially algebraically independent by the invertible sum
  and difference of the two parity classes.
* For a **nonzero integer** $p$ and even $r$, put
  $H_c=(-1)^{pc}G_c$. Each term now transports as $V_j^p$.
  This means taking the finite part **before** multiplying by the
  fixed sign, without differentiating any $s$-dependent phase.
  Omit any class $c_*$ and exchange fresh disjoint pairs between
  each retained class and $c_*$. In the retained coordinates each
  exchange changes only one sum by $V_j^p-V_i^p$. The same
  Wronskian argument gives full joint independence of the retained
  sums. The total $\sum_c H_c=F_{p\bmod 2}(a,p)$ is D-finite by
  the calculation below. Its linear differential equation gives
  a relation on the full tuple, proving the upper bound.
* At **zero**, the entire analytic tail factor is one and every
  higher Taylor coefficient vanishes. There is no shifted pole
  at zero. This leaves the constant continued value at $a=0$.

The lower bounds also hold over single-valued meromorphic coefficients
on the connected regular domain. Multiplication of all jumps by a
common nonvanishing analytic germ preserves each Wronskian rank by
the triangular product rule. Thus the scaled families have the same
degrees over $\mathbb C(a)$, since at integral $p$ the matched total
has zero residue and scaling it by $c^p$ preserves differential
algebraicity.

For arbitrary linear combinations of the classes, the dimension of
the span of their weight vectors gives the differential transcendence
degree at nonintegral $s$. At nonzero integral $p$ and even period,
take the dimension **modulo** the line $b_j=(-1)^{pj}$. Indeed, use
that line and the retained class indicators as a basis. Adding a
differentially algebraic function to an independent coordinate does
not change the degree, as one sees by adjoining the matched total
first. An odd period can be doubled before this calculation. For
odd $p$ its repeated weight space misses the alternating line,
so all original odd-period classes are independent.

These ranks describe variation in the geometry parameter, with
the weights held fixed. At tangency alone, $G_c(0,s)$ is a periodic
Dirichlet series evaluation on odd integers. The ranks do not
reconstruct $r$ unknown weights from one such number or identify
physical spin signs. At a nonintegral exponent they do distinguish
any two distinct weight vectors by their **germs** in $a$.

## Why the matched total is D-finite

D-finiteness means a homogeneous linear differential equation with
polynomial coefficients. For integral $p\ge2$ of parity $\epsilon$,
$F_\epsilon(a,p)$ is the cyclic integral of the unscaled kernel by
the trace formula for products of Hilbert–Schmidt operators, first
for real $a$ and then as a germ. Its integrand is
$\exp(a\sum_i(2t_i-1))$ on the cube cut by
$t_i+t_{i+1}<1$ with cyclic indexing. Split by the signs and ordering
of $|t_i-1/2|$. Off null ties those choices decide every inequality.
Each accepted region integrates exponentials of linear forms on
an ordered simplex of length $1/2$. Integrating one variable at a
time gives finite sums of $e^{ka}$ times rational functions of $a$,
$k\in\mathbb Z$. When the exponential coefficient vanishes just
integrate the polynomial factor. The derivatives therefore lie in a
finite-dimensional $\mathbb C(a)$-space.

For $p=1$ one has $F_1(a,1)=(1-e^{-a})/(2a)$. To justify the
diagonal integral despite the jump, subtract the $a=0$ kernel.
The difference is continuous across $t+u=1$. For real $a$ near
zero, $k_j-\omega_j=O(j^{-1})$ gives a uniform $O(j^{-1})$
change of the normalized sine eigenfunctions, since their unscaled
sine norms stay bounded below. The eigenvalues change by $O(j^{-3})$.
The rank-one kernel differences thus sum uniformly by comparison with
$\sum j^{-2}$. They give the continuous difference everywhere by
equality in $L^2$. Integrate on the diagonal and restore the base
alternating sum $1/2$. Normal convergence of the subtracted scalar
series identifies the continued value.

For $p\le0$ the explicit formulas are
$$
 F_0(a,0)=0,\qquad F_1(a,0)=\tfrac12,\qquad
 F_{n\bmod2}(a,-n)=(-1)^{n+1}a^n/2\quad(n\ge1).
$$
To see this, let $\rho_j=\sqrt{k_j^2+a^2}$ with positive initial
branch. The boundary equation gives
$k'_j=k_j/(\rho_j^2+a)$,
$\rho'_j/\rho_j=(1+a)/(\rho_j^2+a)$. For either sign family,
differentiate in absolute convergence and then continue in $s$ to get
$$
 \frac{\partial_a F(a,s)}s+
 \frac{a}{s+2}\partial_a F(a,s+2)=-(1+a)F(a,s+2).
$$
The initial constants at $a=0$ follow by Mellin integration of
$1/(2\sinh t)$ and $1/(2\cosh t)$ for the odd and alternating odd
series, respectively, with factor $(2/\pi)^s/\Gamma(s)$. Split
at one and subtract the Laurent terms at zero. For the matched
negative integers the $t^n$ term vanishes by parity and the reciprocal
gamma factor vanishes. The constant terms give $0,1/2$ at $s=0$.

Integrating the squared kernel gives
$F_0(a,2)=(2a-1+e^{-2a})/(4a^2)$. In the unsigned recurrence at
$s=0$ this yields $\partial_a\partial_s F_0(a,0)=-1/2$. At $s=-2$
the removable quotient now gives $\partial_a F_0(a,-2)=-a$.
At $s=-1$ the signed recurrence and $F_1(a,1)$ give
$\partial_a F_1(a,-1)=1/2$. Continuing down by two proves the
formulas with the stated constants.

Consequently for the two unscaled families the following conditions
coincide at fixed $s$.

1. The germ returns on every loop.
2. It is D-finite in $a$.
3. It satisfies some nontrivial polynomial differential equation in $a$.
4. Either $s=0$ or $s$ is an integer of parity $\epsilon$.

For the return criterion the matched integer summands simply permute,
and off the list the jumps above are nonzero germs. The positive
matched functions are entire, positive at zero and tend to zero on
the positive real axis by domination of their cyclic integrals. They
cannot be polynomials. An entire algebraic function has polynomial
growth by the root bound and hence is polynomial by Cauchy's estimates.
Thus algebraicity over $\mathbb C(a)$ holds exactly in the matched
nonpositive cases, including zero for either sign.

No statement here concerns a differential equation in the exponent
$s$, or the zeros of its Dirichlet series. The elementary interpolation
argument can be tested on other covers by looking for disjoint loop
changes that add on the same finite list of branches.

[Independent review and public-import checks](referee-report-jet-record.md)
