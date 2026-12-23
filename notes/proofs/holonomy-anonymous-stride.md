# What one anonymous stride block recovers

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A repeated block of one entry in the actual unit basis determines the stride
operators and the column-to-row ratio on the least-period level. An actual
larger level is possible exactly by doubling that level when it is odd and
keeping every line at the idempotent that discards the two component. If any
line is killed there, the full doubled modulus is observable. The determinant
of the continued stride matrix has a simple pole at one for every extension.

## The scalar period and the smaller law

Write $T_u f(x)=f(xu)$ on the units $U_N$ and let $B$ be a multiplicative
extension of $T$ to $\mathbb Z/N$. Put
$a_j=B_j(1,w)$, where $w=y/x$ for the entry observed at $(x,y)$.
Unit covariance gives
$$
 B_j(r,t)=a_{(wr/t)j}.
$$
The stride here is a residue, so any integer representative works. To see the
formula, $T_{w/t}$ carries the coordinate vector at $w$ to the one at $t$.
Multiplying the stride by $r$ then evaluates the output at row $r$.
At a unit $u$ the entry is the Kronecker delta $[u=w]$.

Let $d$ be the least positive period of the repeated block. If an integer
$d$ is a shift period, the covariance formula implies $B_{j+d}=B_j$
because every integer multiple of $d$ is also a period. In particular
$B_{1+d}=I$. The invisible-offset lemma for the regular action gives
$2d=0\bmod N$, and also $d=0\bmod N$ if the residue $d$ is divisible by
two. Thus $0<d<N$ implies $N=2d$ with $d$ odd. Conversely, when
$N=2d$ is such a doubling, the element $e=1+d$ is $(0,1)$ in the
Chinese remainder decomposition $\mathbb Z/2\times\mathbb Z/d$.
Multiplying by $e$ identifies $j$ and $j+d$. If $B_e=I$, these
strides have the same operator. A second descent is impossible since $d$
is odd.

The reconstruction takes the least period of the supplied block and then
looks at its unit positions. They contain exactly one value one, at the
reduced unit ratio. At the odd descent, reduction $U_{2d}\to U_d$ is
bijective, so the matrices have the same labelled entries after reducing
both coordinates. This yields the full law at level $d$, including the
stride zero represented by $d$. When $d$ is even there is only the original
level $d$. When $d$ is odd the two realizations are the level $d$ law and its
pullback to $2d$, with coordinates identified by reduction. This includes
the constant unit-basis block of level one. A finite prefix with no known
repetition or bound on the modulus gives no such certificate. At arbitrarily
large odd primes the zero extensions can put their nonzero delta outside
any fixed prefix.

[Lean period and recovery proofs](../../TDCSG/Continuation/AnonymousStride.lean) ·
[Lean reduction proof](../../TDCSG/Continuation/AnonymousStrideDoubling.lean) ·
[Earlier entry and jet estimates](holonomy-real-jet.md)

## Parity corrections in the coefficients, cotangents and L-functions

Write $N=2M$ with $M$ odd. Identifying the units at levels $N,M$,
let $C_j=B_{(1,j)}$ be the restriction to the odd multiplicative section
and $P=B_{(0,1)}$. Since $P^2=P$ and $P$ commutes with every $C_j$,
$$
 B_n=C_{\bar n}-[2\mid n]C_{\bar n}(I-P),\qquad \bar n=n\bmod M.
$$
This is an identity for arbitrary extensions, including stochastic laws and
the stride zero. The odd subsequence gives a block of $C$ after reindexing
because exactly one representative of each class modulo $M$ is odd.
On a line $\chi$ write $\delta_\chi=1$ when $P$ kills the line and zero
otherwise. If $c_\chi(n)$ is the scalar on the line for $C_n$, the
doubled scalar is $c_\chi(n)(1-\delta_\chi[2\mid n])$.
As two is a unit modulo $M$, $c_\chi(2)=\chi(2)$ and
$$
 F_{B,\chi}(s)=(1-\delta_\chi\chi(2)2^{-s})F_{C,\chi}(s).
$$
The formula follows first by splitting the absolutely convergent sum and
then by analytic continuation. The zero-stride value changes by
$-\big(C_0(I-P)\big)(1,w)$. The residue at one of a nonprincipal line is zero,
and that of the principal line is multiplied by $1-\delta_1/2$.

There is also a signed cotangent correction. Define
$r(j)=\big(C_j(I-P)\big)(1,w)$ modulo $M$, and let
$g(k)=r(2k)$ modulo $M$. With the signed differences
$\Delta_n(u)=(n-iu)^{-1}-n^{-1}$ for $n\ne0$, the change in the
subtracted cotangent reading is
$$
 -\sum_{k\ne0}g(k)\Delta_{2k}(u)
 =-\tfrac12\sum_{k\ne0}g(k)\Delta_k(u/2).
$$
Before subtraction the zero-site pole changes by $-i r(0)/u$.
The finite cotangent block also gives the change in the regular constant
as $-\tfrac12\,\mathrm{reading}_{M}(g,0)$.
Thus a line killed at two can change the period even when its contribution
to the pole vanishes. At level six, keeping just the principal line at two
and killing both lines at three gives
$(1,1/2,0,1/2,0,0)$ at ratio one. Keeping both lines at two instead gives
$(1,0,0,1,0,0)$, the pullback of the level-three zero law. The two blocks
agree at odd strides, while their even difference is the omitted sign
projection.

[Checked coefficient correction](../../TDCSG/Continuation/AnonymousStrideDoubling.lean) ·
[Cotangent normalization](holonomy-stride-mellin.md)

## Factors and noncancellation at one

There is one primitive inducing character $\chi^*$ for each character
$\chi$ at the original level. The full block recovers the eigenvalue
$b_\chi(p)$ of each prime stride, including every zero. The eigenvalues
on unit primes are prescribed, and a nonzero value at a prime dividing
the level is $\chi^*(p)$. This follows by passing to the character
representing the line on some divisor of $N$ and using its primitive
induction. Thus if $S_\chi$ consists of the primes dividing $N$ where
$\chi^*(p)\ne0$ and $B_p$ kills the line, then
$$
 F_{B,\chi}(s)=L(s,\chi^*)Q_{S_\chi}(s),\qquad
 Q_S(s)=\prod_{p\in S}(1-\chi^*(p)p^{-s}).
$$
Primes dividing the primitive conductor are forced zeros of the
coefficient. The block recovers the selected L-function and the labelled
local factors on each line, even when two lines have the same value at a
ramified prime. At an odd doubling the formula accounts for the optional
factor at two.

Lean proves the comparison in the equivalent original-modulus form
$$
 F_{B,\chi}(s)\prod_{p\mid N}(1-b_\chi(p)p^{-s})=L(s,\chi).
$$
It first identifies the character provided by the stride representation
theorem and proves that it induces $\chi$ at level $N$. The absolutely
convergent series match there, and the identity extends to the punctured
plane and also to one on the nonprincipal lines. Mathlib's change-of-level
and nonvanishing theorems then give $F_{B,\chi}(1)\ne0$ for $\chi\ne1$.
The checked local denominators have no zero in the positive half-plane,
so there the same comparison also identifies the zeros of every line
away from its possible pole. The residue of the principal line is strictly positive since each
coefficient is zero or one and the coefficient at one equals one. Applying
the existing determinant residue identity gives a nonzero residue for
every extension. This argument uses Dirichlet nonvanishing, independently
of any zero conjecture. The residue concerns the punctured limit.

[Lean factor identity and residue](../../TDCSG/Continuation/AnonymousStrideFactors.lean) ·
[Mathlib nonvanishing](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/Nonvanishing.html) ·
[MIT notes, §19.4](https://math.mit.edu/classes/18.785/2021fa/LectureNotes19.pdf#page=12) ·
[DLMF Dirichlet L-functions](https://dlmf.nist.gov/25.15)

## Fewer derivatives for a known menu

**A single scalar at a suitable real centre.** Take a finite menu of extensions
and coordinate ratios. Identify aliases that give the same coefficient
sequence. A genuine difference of sequences has a first distinct coefficient,
say $c_k$. For real $\sigma>1$, its Dirichlet difference divided by
$k^{-\sigma}$ tends to $c_k$ as $\sigma\to+\infty$. Indeed the remaining
absolute sum is bounded by
$$
 2k^\sigma\left((k+1)^{-\sigma}
              +\frac{(k+1)^{1-\sigma}}{\sigma-1}\right),
$$
using the character-basis contraction bound $|a_n|\le1$.
Thus one common sufficiently far-right value separates the whole finite menu.
The finitely many pairwise difference functions also have locally discrete
zeros away from the pole, so a generic centre in any real open interval
there suffices. This conclusion uses exact data and a known menu.
[Dirichlet series uniqueness](https://www.mi.uni-koeln.de/NumberTheory/teaching/Seminare/GenFunctions/pages/vortragS08.pdf#page=4)

**Labelled waves at a prescribed centre.** Assume $s_0$ is a point where
the primitive factor does not vanish, using $(s-1)L(s,1)$ for the
principal line at one. Dividing out that nonzero analytic factor transfers
jet agreement to the two finite polynomials $Q_S,Q_T$.
For $\Re s_0>0$ the common local factors also do not vanish,
so cancel $Q_{S\cap T}$. The difference left over has distinct
frequencies $-\log n$ with nonzero coefficients at all
$$
 K=2^{|S\setminus T|}+2^{|T\setminus S|}-2
$$
nonempty products of primes from either side. Distinct products have
distinct logarithms. Derivatives of orders $0,\ldots,K-1$ give an
invertible Vandermonde matrix times the nonzero $n^{-s_0}$. A differing
line is identified by these derivatives, with the maximum over pairs a
menu-wide bound. One differing prime requires the value only. If each
side has just one prime, the value also suffices for $\Re s_0>0$,
because $|p^{-s_0}|\ne|q^{-s_0}|$ for distinct primes. Lean proves the
one-factor extraction formula using the known original-level L-function
and a nonzero continued wave reading. The general derivative bound is
a written comparison for labelled waves. The unlabelled scalar sums
terms with different primitive functions, so the Vandermonde argument
applies only after resolving the character.

**A prescribed value can fail.** The quadratic character modulo eleven has
$\chi^*(2)=-1$ and $\chi^*(3)=1$. At level 66 compare the choices
$S=\varnothing$ and $S=\{2,3\}$ on its lifted line. Both are allowed by
the prime-selection rules, and the other lines can be held fixed. Their
values coincide at one since $Q_{\{2,3\}}(1)=(1+1/2)(1-1/3)=1$.
The first derivative separates them because
$(\log Q_{\{2,3\}})'(1)=-\log(2)/3+\log(3)/2>0$ and the primitive
value is nonzero. At any ratio the nonprincipal difference gives a
nonzero constant Fourier weight times that one line, so the finite
parts of the scalar entries have the same collision and separation.
This obstructs a universal value-only test at a prescribed centre, even
after revealing the line. A known common zero at a different centre
would consume its order before the finite factor could be read.

## The determinant ties at 14 and 24

At level 14 use the complex pair from the stride determinant construction.
The two laws agree on unit strides and vanish at multiples of seven.
At even strides coprime to seven one keeps the principal line, the other
keeps the quadratic line modulo seven. For ratio $w$, their scalar
difference at $2m$ is
$(1-\chi_7(m)\chi_7(w))/6$ when $7\nmid m$, and zero otherwise.
It is pointwise nonnegative and positive at some strides for every
unit ratio. Consequently one real value above one separates the pair.
One labelled stride entry suffices, for example $B_2(1,3)$ with
absolute gap $1/3$. At one the principal residues differ.

At level 24 compare the stochastic lines $\eta_4,\eta_8$ with values
$\eta_4(3)=\eta_8(3)=-1$ and $\eta_4(5)=1,\eta_8(5)=-1$.
Their determinant profiles agree at every prime. At ratio five the
difference, in the order four minus eight, is
$$
 -\frac{3^{-s}}4\sum_{k\ge0}\left((8k+1)^{-s}-(8k+3)^{-s}\right).
$$
The signed pairs converge locally on $\Re s>0$. At every real
$\sigma>0$ each summand inside the parentheses is positive, including
for the difference of the finite parts at one. One value suffices at this
ratio. A single labelled entry $B_3(1,5)$ has absolute gap $1/4$.
For each determinant tie zero extra entries cannot suffice, even with the
determinant as a function of $s$. These entry calculations specify which
line and local factor the determinant failed to label.
[Determinant collision constructions](holonomy-stride-mellin.md#the-first-two-collisions-written)

## Checks and limits

The checked results cover row covariance, exact least-period alternatives,
reduction on labelled entries, the parity correction on the actual
operators, the local comparison identity, one-factor extraction and a
nonzero determinant residue. The written arguments give primitive
factor reconstruction, the dilated signed cotangent correction, the
finite-menu and derivative bounds and the small determinant examples.
The replay checks exact finite coefficients, period controls and the
level-66 alias. It also lists the axioms of the public proofs.
[Lean replay](../../scripts/continuation/AnonymousStride.lean)

A determinant-only inversion fails at the two ties. Internal rank alone
fails too since the tied laws at each level have the same stride ranks.
Elementwise estimates on $p^{-s}$ rule out a local zero in the positive
half-plane, which leaves the primitive zeros as an obstruction to
division. Using only the zero-site correction would miss changes of
sign lines, as at level six. The inquiry concerns exact recovery from a
repeated scalar block and the analytic stride model. It leaves
finite-precision recovery, stable choice of a centre for a large menu,
and disk-word preparation of the general extensions open. A further
test is to count the actual real zeros of the finite-menu pair differences
on a prescribed strip and use certified interval bounds to choose a
well-separated centre.
