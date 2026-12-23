# The subtracted Mellin integral of the stride matrix

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

One calibration and one subtraction work for the entire stride matrix,
including its constant line. The maximal extension restores every
primitive Euler factor. Extending the same permutations by zero deletes
the factors at the primes dividing the period. **Even knowing the
determinant as a function of the complex variable can lose the choice
of extension.** The first stochastic example occurs at period 24.

The [Lean entry point](../../TDCSG/Continuation/StrideMellin.lean) uses
`TDCSG.Continuation.StrideMellin`. The transform, matrix residue,
determinant product, local factors and gluing below have Lean proofs.
The proof of noncancellation, the two sharp collision criteria and the
endpoint expansion are written separately.

## The observation

For $N>0$ let $U=(\mathbb Z/N)^\times$. On complex functions on $U$
use $T_u v(x)=v(xu)$. A [single rising edge](physics-pulse.md) gives
the multiplication tables by delays. Their transposed unit blocks
supply $T_u$ by `StableStride.measured_translate`. Require a monoid
representation $B$ of all residues extending these operators. Denote
the [unique maximal-rank choice](holonomy-stable-stride.md) by $A$.
It averages the unit lifts agreeing on the eventual image. Write
$J=A_0$, the projection to the uniform mean. Also consider $Z$, the
extension assigning the zero operator to every nonunit.

Choose an input $v$ and output coordinate $x$. The following formulas
apply to $a(j)=(B_j v)(x)$, or to **any** row $a$ on the residues.
Use the [spin interpolation](holonomy-spin-germ.md) with gain
$\epsilon\ne0$ and write $X_a(t)=\sum_j a(j)p_j(t)$. With
$t=-iu$ and $u>0$, `calibration` gives
$$
 R_a(u)=\frac\pi N\sum_{j=0}^{N-1}a(j)\cot\frac{\pi(j-iu)}N
 =\frac{\pi[X_a(t)-(1-\epsilon\cos(\pi t))\bar a]}
 {\epsilon\sin(\pi t)},\qquad \bar a=\frac1N\sum_j a(j).
$$
Indeed multiplying the site formula by $a(j)$ and summing leaves
exactly that constant term. The sine is nonzero on the open ray.
For the stable choice $\bar a=(Jv)(x)$ by `maximal_calibration`.
The pulse supplies the finite register. Delay indexing, the extension,
and the continued spin interpolation are additional choices.

## Signed differences and the integral

Put
$$
 D_a=\frac\pi N\sum_{j=1}^{N-1}a(j)\cot\frac{\pi j}N,
 \qquad C_a(u)=R_a(u)-ia(0)/u-D_a.
$$
In Lean, `reading a 0` denotes $D_a$ since the totalized quotient
at zero contributes zero. This convention says nothing about a limit
of $R_a$ when $a(0)\ne0$. For $m\ne0$ set
$\delta_m=(m-iu)^{-1}-m^{-1}$. Then
$$
 C_a(u)=\sum_{m\in\mathbb Z\setminus\{0\}}a(m)\delta_m,
 \qquad |\delta_m|\le u/m^2 .
$$
The bound follows by combining denominators and using $|m-iu|\ge|m|$.
Include $\delta_0=i/u$ temporarily. Sort the absolutely convergent
sum by $m=j+Nk$. At $z=(j-iu)/N$ subtract the cotangent expansion
at $j/N$ from the expansion at $z$, pairing opposite nonzero offsets
$k$. For $j=0$ each pair in the reference expansion cancels, and
the offset zero supplies the pole. Removing it gives the displayed
identity. Only differences are sorted. Either original tail can fail
to be absolutely summable.
[Signed expansion](../../TDCSG/Continuation/StrideMellinExpansion.lean) ·
[Cotangent partial fractions](https://dlmf.nist.gov/4.22.E3)

Write $a^-(j)=a(-j)$ and $L_a(s)=\sum_{n\ge1}a(n)n^{-s}$.
The two signs yield
$$
 \delta_{\pm n}=\frac1n\,\frac{i(u/n)\mp(u/n)^2}{1+(u/n)^2}
 \quad(n>0).
$$
For $1<\sigma=\Re s<2$, replacing $u$ by $ny$ in each absolute
integral leaves a bound
$$
 \|a\|_\infty n^{-\sigma}
 \int_0^\infty y^{-\sigma}\frac{y+y^2}{1+y^2}\,dy .
$$
Near zero use $y^{1-\sigma}$, at infinity $y^{-\sigma}$. The
sum of the integrals is finite. In `dilates_mellin` the change of
variables preserves the integral of the norm after including the
Jacobian. Thus both the integral and the series interchange are
justified. Euler's beta integral gives
$\int_0^\infty y^{b-1}/(1+y^2)\,dy=\pi/(2\sin(\pi b/2))$
for $0<\Re b<2$. Take $b=2-s,3-s$. The second sine equals
$-\cos(\pi s/2)$, canceling the minus sign of the positive tail.
The [transform](../../TDCSG/Continuation/StrideMellinTransform.lean)
is
$$
 \int_0^\infty u^{-s}C_a(u)\,du
 =\frac{i\pi}{\sin(\pi s/2)}\frac{L_a(s)+L_{a^-}(s)}2
 +\frac{\pi}{\cos(\pi s/2)}\frac{L_a(s)-L_{a^-}(s)}2 .
$$
[Integrability and interchange](../../TDCSG/Continuation/StrideMellinDilation.lean) ·
[Checked beta integral](../../TDCSG/Continuation/CotangentSpectrumBeta.lean) ·
[Euler's beta integral](https://dlmf.nist.gov/5.12.E3)

For the matrix put $P_\pm=(I\pm B_{-1})/2$ and
$\mathcal L_B(s)=\sum_{n\ge1}B_n n^{-s}$. Since
$B_{-n}=B_{-1}B_n$, the right side becomes the $x$ coordinate of
$$
 \pi\left(i\csc(\pi s/2)P_+ + \sec(\pi s/2)P_-\right)
 \mathcal L_B(s)v .
$$
This is `matrix_mellin`. Mathlib's `HasMellin` takes parameter $1-s$
for weight $u^{-s}$. Neither a character nor a functional equation
enters this computation.
[Matrix series and joint basis](../../TDCSG/Continuation/StrideMellinMatrix.lean)

## Continuation and residues

The [periodic continuation](holonomy-periodic-series.md) by finite
differences gives the complex punctured limit
$\lim_{s\to1}(s-1)L_a(s)=\bar a$. Assemble the matrix by summing the
$N$ indicator-row continuations times $B_j$. This is analytic off one
and agrees with the series by `matrix_hasSum`.

On each unit character $\chi$, let $b_\chi(j)$ be the eigenvalue of
$B_j$. Multiplication by a unit $u$ permutes the full residue ring and
multiplies the sum of these eigenvalues by $\chi(u)$. For a nonprincipal
character choose $\chi(u)\ne1$, forcing zero mean and an entire
continuation. The principal line contributes
$\alpha_B=N^{-1}\sum_j b_1(j)$. Consequently
$$
 \operatorname{Res}_{s=1}\mathcal L_B(s)=\alpha_B J,
 \qquad \alpha_A=1,\qquad \alpha_Z=\varphi(N)/N .
$$
On $A$ the principal value is one at every stride. On $Z$ it is
one exactly on the units. The joint waves form a basis, so their
diagonal determinant is
$$
 \det\mathcal L_B(s)=\prod_\chi L_{b_\chi}(s),\qquad
 \lim_{s\to1}(s-1)\det\mathcal L_B(s)
 =\alpha_B\prod_{\chi\ne1}L_{b_\chi}(1).
$$
The joint action first follows in the half-plane of convergence and
then on the punctured plane by the identity theorem.
`determinant_residue` proves the limit. The written argument below
proves its nonvanishing.
[Residue proofs](../../TDCSG/Continuation/StrideMellinResidue.lean)

**Endpoint check, written.** Applied entrywise, the exponential
cotangent formula gives
$C_a(u)=i\pi\bar a-D_a-ia(0)/u+O(e^{-2\pi u/N})$
at infinity. Splitting the integral at one yields residues
$i\pi\bar a-D_a$ at one and $-ia(0)$ at zero. A Taylor monomial
$c_k u^k$ at zero, $k\ge1$, contributes $c_k/(k+1-s)$.
The remainder after degree $m$ is $O(u^{m+1})$ and integrable
against the weight locally uniformly for $\Re s<m+2$.
Differentiation under the integral adds only logarithms, so these
subtractions give meromorphic continuation. Reflection of the site
index and oddness of cotangent give $C_{a^-}(u)=-C_a(-u)$ near
zero. Thus $c_k$ belongs to parity $(-1)^{k+1}$. Multiplying the
even part by $\sin(\pi s/2)/(i\pi)$ and the odd part by
$\cos(\pi s/2)/\pi$ removes every pole at $k+1$ for $k\ge1$.
Since $D_{a^-}=-D_a$, only $\bar a$ survives at one. At zero the even
part has value $-a(0)/2$ after normalization. Omitting the constant
subtraction would leave a divergent lower endpoint for a general odd row.

## Primitive factors and the local determinant

On the stable extension $b_\chi(n)=\chi^*(n)$, the primitive
inducing character evaluated at its own conductor. This follows
from [the stable image](../../TDCSG/Continuation/StableStrideCycle.lean)
by testing whether its hidden unit subgroup lies in the kernel.
The zero extension gives $b_\chi(n)=\chi(n)$ at the original level.
The checked `det_maximal` and `det_zero` products therefore differ even
on the principal line. For the odd character lifted from three to six
at stride two the values are $-1$ and $0$ respectively.

For $\Re s>1$ the Euler product of each $b_\chi(n)n^{-s}$ converges
absolutely. Complete multiplicativity gives the geometric factors.
Taking the finite product over the common basis yields `euler_product`
$$
 \det\mathcal L_B(s)=\prod_{p\ \mathrm{prime}}
 \det(I-p^{-s}B_p)^{-1}.
$$
This applies to every extension. The [local proof](../../TDCSG/Continuation/StrideMellinLocal.lean)
uses only residue arithmetic. Let $d$ be the size of the eventual
image of multiplication by $n$ and $f=\operatorname{ord}_d(n)$,
taking $f=1$ at $d=1$. The stable choice gives
$$
 \det(I-zA_n)=(1-z^f)^{\varphi(d)/f}.
$$
Indeed the surviving characters are exactly the distinct lifts of
characters $\psi$ modulo $d$. The stride reduces to a unit there.
For each $w^f=1$, sum $(\psi(n)/w)^k$ over all $\psi$ and
$0\le k<f$. Summing over $k$ first gives $f$ times the multiplicity
of $w$. By orthogonality only $k=0$ contributes in the reverse order,
giving $\varphi(d)$. Factoring $1-z^f$ proves the formula for all $z$.
At twelve, strides two and three give $(d,f)=(3,2),(4,2)$ and both
determinants are $1-z^2$. At five, stride five gives $1-z$. For $Z$
every nonunit instead gives determinant one.

**Cyclotomic comparison only.** One unit character at level $N$
corresponds to each primitive character of conductor dividing $N$,
since changing level is injective and primitive induction recovers
the original character. Therefore the classical cyclotomic
factorization identifies $\det\mathcal L_A$ with
$\zeta_{\mathbb Q(\zeta_N)}$. This number field identification is
external and is used in none of the proofs.
[MIT 18.785, Theorem 18.2](https://math.mit.edu/classes/18.785/2015fa/LectureNotes18.pdf)

## The pole cannot cancel, and what all extensions share (written)

For $A$ the polynomial reciprocal factors give nonnegative Dirichlet
coefficients $c_n$. Expansion is absolutely convergent for $\Re s>1$
by comparison at $\sigma$ with
$\prod_p(1-p^{-\sigma})^{-\varphi(N)}$. At a fixed prime $p$,
$c_{p^{kf}}\ge1$ for every $k\ge0$. If the possible simple pole
canceled, the determinant would be entire. Its Taylor expansion
about $2$ evaluated at zero would give
$$
 \sum_{k\ge0}\sum_{n\ge1} c_n n^{-2}
      \frac{(2\log n)^k}{k!}=\sum_{n\ge1}c_n=\infty .
$$
Each derivative at $2$ follows by local normal convergence, and the
exchange at zero is legitimate by nonnegativity. This contradicts
entireness. This is the positivity argument behind
[Landau's lemma, Theorem 9.4](https://www.math.columbia.edu/~harris/website/content/2-courses1/9-mathematics-w4043-fall-2019/course_notes.pdf).

Write $Q_{B,p}(z)=\det(I-zB_p)$. For every extension the finite
monoid makes each eigenvalue zero or a root of unity. Hence all
$Q_{B,p}(p^{-s})$ are nonzero on $\Re s>0$. The unit terms agree,
so by analytic continuation
$$
 \det\mathcal L_B(s)\prod_{p\mid N}Q_{B,p}(p^{-s})
   =\det\mathcal L_Z(s).
$$
Thus every extension has the simple pole, and all have the same
zeros with multiplicity on $\Re s>0$. In particular a search among
extensions for a shifted critical-strip zero cannot succeed. This
statement concerns the determinant. An individual linear combination
of its entries can have additional zeros.

## Which levels let the determinant recover the extension? (written)

Fix the level, the unit labels and the determinant function throughout
$\Re s>1$. For each prime $p\mid N$ write $d_p=N/p^{v_p(N)}$ and
$G_p=(\mathbb Z/d_p)^\times$. The following conditions are exact.

| Allowed extensions | The determinant is injective precisely when, for every $p\mid N$ |
| --- | --- |
| Stochastic | $G_p$ is cyclic |
| Arbitrary complex | The class of $p$ generates $G_p$ |

Both failures can persist even when the rank at **every** stride is
also supplied. Here stochastic means entrywise nonnegative with row
sums one. The level and the action on the named unit coordinates are
held fixed. These are identifiability results for exact functions.

**What the determinant gives.** Equality of determinants forces
equality of each $Q_{B,p}$ for $p\mid N$. Cancel the common
zero-extension determinant near positive real infinity where it tends
to one. Products of the finitely many local polynomials are Dirichlet
polynomials. Isolating the least differing index as $s\to+\infty$
proves uniqueness of the coefficients. Those at pure powers of $p$
recover its local polynomial. Conversely equal local polynomials give
equal determinants. It suffices to recover the matrices $B_p$ at
these primes. Every positive integer factors into their powers times
a unit modulo $N$, and $N$ represents the zero stride.

Fix such a prime and abbreviate $d=d_p$, $G=G_p$. Let $e$ be the
eventual idempotent power of $p$. It is zero on the $p$-primary
component and one modulo $d$, by the Chinese remainder theorem.
Reduction $U\to G$ is onto. Write $H$ for its kernel. The matrix
$B_e$ is the projection onto the surviving waves since each
eigenvalue at $p$ is zero or a root of unity. Every unit $h\in H$
satisfies $he=e$, so $T_hB_e=B_e$. In particular all surviving
characters factor through $G$. On a common eigenline the equality
$b_\chi(p)b_\chi(e)=b_\chi(p)$ holds whether or not the line
survives. Thus $B_p=B_{pe}=T_uB_e$ for any unit lift $u$ of
$p\bmod d$. Its nonzero eigenvalues are exactly the surviving
characters evaluated at $p$. The polynomial gives their multiset,
and its degree gives the rank of $B_e$.

**Stochastic case.** The projection $B_e$ commutes with every
translation and is a stochastic idempotent. Hence it is convolution
with an idempotent probability on $U$. Its support is closed under
products and therefore a subgroup $K$. At a point of maximum mass
the convolution identity is an average attaining that maximum,
forcing uniformity on $K$. Translation invariance under $H$ forces
$H\subseteq K$. Now $\deg Q_{B,p}=[U:K]$. If $G$ is cyclic, the
index fixes $K/H$ uniquely, hence $B_e$ and $B_p$.

Suppose instead that $G$ is noncyclic. For some prime $q$, the
vector space $G/G^q$ has dimension at least two over $\mathbb F_q$.
Indeed, split the abelian group into its primary groups by the
Chinese remainder projections on its exponent. If $P$ is the
$q$-primary group, raising to $q$ is invertible on the other factors.
If $P/P^q$ is generated by one class $x$, then
$P=\langle x\rangle P^q=\langle x\rangle P^{q^2}=\cdots=\langle x\rangle$.
If this holds for every $q$, the cyclic groups of coprime orders
combine into a cyclic group. In dimension at least two, two
independent linear forms $l,m$ give $q+1$ distinct kernels from
$m$ and $l+cm$ for $c\in\mathbb F_q$. Their inverse images are
index-$q$ subgroups of $G$. On each quotient the order of $p$ is
either one or $q$. Two distinct subgroups give the same order.

For either subgroup $K/H$, use $T_u$ on units, $J$ whenever another
prime dividing $N$ is lost, and otherwise, at a multiple $n$ of
$p$, average the translations by all units mapping to the class
of $n$ in $U/K$. These uniform coset laws compose since the product
of independent uniform coset samples is uniform on the product
coset, and $J$ absorbs every translation average. At stride $p$ the
action vanishes on the orthogonal complement of the quotient
functions and permutes the $q$ cosets in cycles of the chosen order. Thus the local polynomials
agree. The other lost primes all give $J$, and the ranks agree at
every stride. Distinct kernels give distinct projections at $e$.

**Complex case.** If $p$ generates $G$, each possible surviving
character is identified by its value at $p$. Thus the polynomial
identifies the surviving lines and $B_p$. If $p$ generates a proper
subgroup, the quotient by that subgroup has a nontrivial character.
For example, divide further by a maximal proper subgroup to get a
cyclic group of prime order and send a generator to a primitive
root of unity. This character and the principal one both give
value one at $p$. For either character $\psi$ of $G$ use $T_u$
on units, zero when another prime is lost, and
$\psi(n\bmod d)P_\psi$ at the remaining multiples of $p$.
Here $P_\psi$ projects to the single lifted line on $U$. These
operators compose by the character law and $T_uP_\psi=\psi(u)P_\psi$.
The local polynomial at $p$ is $1-z$ in both cases, all other lost
primes have polynomial one, and all ranks agree. The projections
at $e$ differ.

## The first two collisions (written)

Below level 14 the only levels with two prime divisors are 6, 10
and 12. At each the removed prime generates the remaining unit
group. Prime powers leave the trivial group. At level 14, two
has order three modulo seven, so the principal and the quadratic
character modulo seven give the complex collision above.

Below level 24, removing the full power of a prime leaves only
$1,2,3,4,5,7,9,11$. Their unit groups are cyclic, as verified by
the generators $1,1,2,3,2,3,2,2$ respectively. At level 24 let
$\eta$ be either the character with signs $+,-$ on $1,3\bmod4$,
or the character with signs $+,-,-,+$ on $1,3,5,7\bmod8$.
On units use $T_u$. At even strides use $J$. At odd multiples of
three use $J+\eta(n)P_\eta$. Its entry at $(x,y)$ is
$(1+\eta(n)\eta(x)\eta(y))/8$. These are precisely the two
uniform coset constructions, with ranks $8,1,2$ in the three
cases. Both characters have value $-1$ at three. Thus the factors
at two and three are $1-z$ and $1-z^2$ respectively for both.
All other primes act by the same permutations.

## Direct entire gluing

For primitive $\chi$ of level $N>1$ the
[ordinary strip equations](holonomy-cotangent-spectrum.md) give an
independent continuation. Keep the ordinary partial-sum limit for
$\Re w>0$. For $\Re w<1$, put $s=1-w$ and use
$$
 \frac{a_\chi(s)}{c_\chi}\,r_\chi(-1)
 (N/(2\pi))^s\Gamma(s)L_{\mathrm{ord}}(s,\chi^{-1}),
$$
where $(a_\chi,c_\chi)$ is $(2\cos(\pi s/2),1)$ in even parity
and $(2\sin(\pi s/2),-i)$ in odd parity. Here $r_\chi(-1)$
uses the negative exponential and the divisor $N$. The denominator
in each original strip equation is nonzero on the overlap.
Both charts are holomorphic there and agree, so they define an
entire function. [Direct gluing](../../TDCSG/Continuation/StrideMellinGlue.lean)
uses only the ordinary equations. Equality with the periodic
continuation follows by the identity theorem. Multiplying through by
the trigonometric factor and reciprocal Gamma gives the entire
equation, including at Gamma poles.
[Agreement and entire equation](../../TDCSG/Continuation/StrideMellinEquation.lean)
· [Franke on periodic cotangent sums](https://doi.org/10.1007/s40993-021-00250-4)

## Replay and next test

Run the [downstream checks](../../scripts/continuation/StrideMellin.lean) from the
repository root.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Continuation.StrideMellin
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/StrideMellin.lean
```

The examples check the two determinants at twelve, the odd lift at
six and the principal row at one. The floating-point control uses
$u=e^t$ with midpoint step $1/32$ on $[-40,40]$, subtracting at
each cotangent before accumulation. At $s=3/2$ compare the two
components with direct sums for the row and its reflection through
2,000 full periods plus a midpoint integral tail per residue.
On 78 first-row entries across ten levels and both extensions the
maximum component discrepancy was below $4.5\cdot10^{-8}$.
This checks normalization numerically. Convergence follows from the
absolute bounds above. The finite level-24 replay compares uniform
row convolution for every pair of strides, and checks both minimal
levels by enumerating the surviving unit groups.

The shared determinant gives no Hilbert–Pólya operator. A concrete
next test for the register is to find the least number of extra
labeled entries separating all stochastic extensions with a given
determinant. At 24 the row from one to five at stride three separates
the pair above, with probabilities zero and one quarter. Unknown
labels and finite precision require separate analysis.
