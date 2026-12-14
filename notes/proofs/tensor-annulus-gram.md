# Which holomorphic detector best separates a cycle of branches?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $d\ge2$, $R>1$, $L=\log R$ and $\xi=e^{2\pi i/d}$. Work on
$A=\{R^{-1}<|w|<R\}$. The base coordinate is $z=w^d$. One positive
circuit about zero increments the sheet index modulo $d$. A holomorphic
$f:A\to\mathbb C^N$ with no zero supplies columns $v_j=f(\xi^j w)$,
$0\le j<d$. Write $F=[v_j]$, $u_j=v_j/\|v_j\|$ and $G=(\langle
u_i,u_j\rangle)$. There is no growth or boundary assumption.

Two sharp answers for **$N=d$** depend on what we measure. Put
$q_k=2k-d+1$, $C_k=\cosh(q_k L)$ for $0\le k<d$.

| Objective | Optimum over detectors | Attaining coordinates |
|---|---|---|
| Maximize $\inf_A\det G$ | $\prod_k C_k^{-1}$ | $w^k/\sqrt{C_k}$ |
| Minimize $\sup_{A,j}\|P_j\|$ | $\sinh(dL)/(d\sinh L)$ | $w^k$ |

Here $P_jv_i=\delta_{ij}v_i$ is the oblique selector. A dependent
frame has zero volume and infinite worst selector cost. Both answers
allow one fixed unitary and an arbitrary nowhere-zero holomorphic
scalar factor. These are all the optimizers. The two families coincide
exactly for $d=2$.

[Lean](../../TDCSG/Physics/AnnulusGram.lean) proves the first optimum
and its fidelity version for $d=2$. The general bounds, classifications
of equality and dimension comparison below are written proofs.

## What the tensor measures

Set $T=u_0\otimes\cdots\otimes u_{d-1}$, a unit decomposable tensor.
The orthogonal projection onto alternating tensors is the signed average
of the factor permutations. Expanding its expectation in $T$ gives
$$
 \Delta=\det G=d!\,\|\operatorname{Alt}T\|^2
 =\|u_0\wedge\cdots\wedge u_{d-1}\|^2.
$$
Use the exterior norm for which wedges of distinct ordered basis vectors
in increasing order are orthonormal. Thus $0\le\Delta\le1$, with one
exactly for orthogonal rays. In matching dimension
$\Delta=|\det F|^2/\prod_j\|v_j\|^2$. For $N<d$ it vanishes.
The reading descends to the base and ignores individual phases and
nonzero scalar rescalings. Even full cut ranks of $T$ are all one.

For independent rays the squared selector norm on their span equals
$(G^{-1})_{jj}=\det G_{\widehat j}/\Delta$ by the dual basis and
cofactors. Hence the volume and its single-column deletions recover
all these costs. With two rays $\Delta$ alone suffices. In higher
degree take three orthonormal axes $e_i$, replace $e_2$ by
$t e_1+\sqrt{1-t^2}e_2$ with $0<t<1$, then exchange labels 1 and 3.
The volume stays $1-t^2$ and the cost at label 1 changes. This is
already a one-fibre example for holomorphic cycles. A constant invertible
matrix taking the unweighted monomial frame at $w=1$ to either prescribed
basis realizes it throughout an independent family.

## The odd reflection in two coordinates

For $d=N=2$ put $c=|\langle u_0,u_1\rangle|^2$. Then $\Delta=1-c$.
If a positive number $m$ is guaranteed as a lower bound on $\Delta$,
the holomorphic matrix
$$
 U=F\operatorname{diag}(1,-1)F^{-1}
$$
exists everywhere. It is odd because the two columns interchange. Its
squared Hilbert–Schmidt norm, the sum of squared entry moduli, is
$4/\Delta-2$ by expansion. In particular it lies between $2$ and $4/m-2$.
The matrix itself is invariant under rescaling either column, so this
argument also works for holomorphic rays given by local representatives.

For each odd entry $g$, write $E(r)$ for its angular mean square.
[AnnulusGramEnergy](../../TDCSG/Physics/AnnulusGramEnergy.lean) proves
$$
 E(r)+E(1/r)\ge(r^2+r^{-2})E(1),\qquad 1<r<R.
$$
Cauchy's theorem on closed subannuli transports the $n$th Fourier
coefficient by the factor $r^n$. The constant coefficient vanishes by
a half-turn. Parseval and $r^{2n}+r^{-2n}\ge r^2+r^{-2}$ for $n\ne0$
finish the proof. Summing over the entries and sending $r\uparrow R$
gives $2(R^2+R^{-2})\le2(4/m-2)$. The vector $(1,w)$ attains
$$
 \inf_A\Delta=\left(\frac{2R}{R^2+1}\right)^2,\qquad
 \sup_A c=\left(\frac{R^2-1}{R^2+1}\right)^2.
$$
Both extremes are boundary limits. In namespace
`TDCSG.Physics.AnnulusGram` see `odd_energy`, `odd_bounds`,
`reflection_energy`, `gram_add_fidelity`, `sharp` and `sharp_fidelity`.
The Lean coordinates are a pair of complex numbers with explicit
Euclidean squared length `mass`.

## The volume theorem in every matching dimension

Write $t_k=q_k/2$ and $D=\prod C_k^{-1}$. For the proposed detector
the Fourier matrix has squared determinant modulus $d^d$. Consequently,
with $x=\log|w|$,
$$
 \Delta=D\left(\frac{d}{A(x)}\right)^d,\qquad
 A(x)=\sum_k e^{q_k x}/C_k.
$$
The function $A$ is even and strictly convex, with $A(\pm L)=d$.
This proves attainment.

For the upper bound suppose $m=\inf_A\Delta>0$. Divide $F$ on the
universal cover by a holomorphic $d$th root of $\det F$. Call this
matrix $B$. It has determinant one. Under the lifted rotation by
$2\pi/d$ the root changes by a constant $\alpha$ with
$\alpha^d=(-1)^{d-1}$, the sign of a cyclic permutation. The norms
of the columns of $B$ are thus single-valued and cyclically permuted.

Fix $1<r<R$. On each circle $|w|=r^{\pm1}$ prescribe the real data
$$
 b(w)=d^{-1}\sum_j\log\|B_j(w)\|-\log\|B_0(w)\|.
$$
The cyclic sum is zero, so every Fourier coefficient of index divisible
by $d$ vanishes. There is a Laurent series $h$ with only the remaining
frequencies and real part $b$ on the two circles. Indeed for $n>0$
solve $a_n s^n+\overline{a_{-n}}s^{-n}=2\widehat b_s(n)$ at $s=r,1/r$.
The determinant is $r^{2n}-r^{-2n}$ and both coefficients are bounded by
a constant depending on $r$ times $r^{-n}$ times the larger datum.
Smoothness gives absolute uniform convergence on the closed subannulus.
Multiply $B_j$ by $\exp h(\xi^j w)$. The product of these factors is
one. Each resulting boundary column has squared norm $\Delta^{-1/d}$.

Mix these columns by the unitary discrete Fourier matrix. The resulting
columns $Y_k$ transform under the lifted rotation by the distinct phases
$\alpha^{-1}\xi^j$. Order them by the exponents $t_k$ modulo $d$.
Thus $Y_k$ has modes $t_k+d\mathbb Z$, by expanding $w^{-t_k}Y_k$.
Each class has a unique shortest representative $t_k$. Write $b_k$
for the unit-circle mean square of $Y_k$. The determinant has constant
modulus one, so Hadamard's inequality and Jensen applied to log squared
norms give $\prod b_k\ge1$. Parseval, then arithmetic–geometric mean,
give the following bounds on the average $M_r$ of the two boundary
means of squared Hilbert–Schmidt norm.
$$
 d m^{-1/d}\ge M_r\ge
 \sum_k b_k\cosh(2t_k\log r)
 \ge d\left(\prod_k\cosh(2t_k\log r)\right)^{1/d}.
$$
Let $r\uparrow R$ to obtain $m\le D$. The balancing depends on $r$.

**Rigidity at equality.** Suppose $m=D$ and take $r\uparrow R$ along
a sequence. All gaps in this chain tend to zero. The modal penalty
for every nonminimal mode in its class is bounded below by a positive
constant for $r$ sufficiently close to $R$, by discreteness and the
strict increase of cosh on positive arguments. Thus the sum of the
unit-circle squared coefficients outside the shortest modes tends to
zero. The shortest coefficient vectors are bounded. On a subsequence
$Y_k\to a_k w^{t_k}$ in unit-circle mean square and almost everywhere,
using one fixed lift of the argument. The determinant still has modulus
one almost everywhere in the limit. Also
$\sum C_k\|a_k\|^2=d D^{-1/d}$ and $\prod\|a_k\|^2\ge1$.
Equality in arithmetic–geometric mean and Hadamard forces orthogonal
$a_k$ with $\|a_k\|^2=D^{-1/d}/C_k$. The first unmixed column is
$d^{-1/2}\sum Y_k$ using Fourier columns with positive first entry.
It lies on the original ray for every $r$. Multiplying its limit by
$w^{(d-1)/2}$ yields the asserted weighted polynomial up to a unitary
and common scalar. Its wedge with $f$ vanishes almost everywhere on the
middle circle and hence identically by analytic uniqueness. Since both
vectors are nowhere zero, the proportionality factor is holomorphic
and nowhere zero.

## Exact oblique selection in every matching dimension

The [recovery problem](physics-oblique.md) distinguishes an exact
linear selector from an orthogonal projection. Here we minimize the
operator norm of the former. It has rank one, so this equals its
Hilbert–Schmidt norm. An orthogonal selector exists for every label
at a fibre precisely when $G=I$.

Let $U=F\operatorname{diag}(\xi^j)F^{-1}$. Then
$U(\xi w)=\xi^{-1}U(w)$ and $U^d=I$. For $1\le k<d$ expand
$$
 U^k=\sum_{n\equiv-k\bmod d} A_n w^n,\qquad
 U^{-k}=\sum_{n\equiv-k\bmod d} B_{-n} w^{-n},\qquad
 c_n=\operatorname{Tr}(A_n B_{-n}).
$$
Taking constant terms of $\operatorname{Tr}(U^k U^{-k})$ and
$\operatorname{Tr}(w(U^k)'U^{-k})$ gives
$\sum c_n=d$, $\sum n c_n=0$. The second trace vanishes by the
logarithmic derivative of the constant determinant. These products
and derivatives converge absolutely on the middle circle.

Let $H(n)=\cosh(2n\log r)$, $1<r<R$. Let $\ell$ be the affine
interpolant of $H$ at $-k,d-k$. On the whole frequency lattice,
$|\ell(n)|\le H(n)$, strictly except at those two nodes. Indeed strict
convexity bounds $\ell$ from above off the nodes, as there are no other
lattice points between them. At a left point $n=-k-md$, $m\ge1$, use
$-\ell(n)<\ell(-k+md)\le H(-k+md)\le H(n)$ by reflection about $-k$.
For right points reflect about $d-k$.

Write $M_k$ for the average over the two circles of the mean squared
Hilbert–Schmidt norm of $U^k$. Parseval and matrix Cauchy–Schwarz give
$$
 \frac{M_k+M_{-k}}2
 =\sum_n H(n)\frac{\|A_n\|_{\rm HS}^2+\|B_{-n}\|_{\rm HS}^2}2
 \ge\sum_n H(n)|c_n|
 \ge\Re\sum_n\ell(n)c_n
 =(d-k)H(k)+k H(d-k).
$$
All weighted sums here converge by Parseval on the interior circles.
At $k=0$ use $M_0=d$. The discrete Fourier identity
$U^k=\sum_j\xi^{jk}P_j$ gives
$\sum_{k=0}^{d-1}\|U^k\|_{\rm HS}^2=d\sum_j\|P_j\|^2$.
Thus $K=\sup_{A,j}\|P_j\|$ satisfies
$$
 d^2 K^2\ge d+2\sum_{k=1}^{d-1}(d-k)H(k)
 =\left(\sum_{k=0}^{d-1}r^{2k-d+1}\right)^2.
$$
Let $r\uparrow R$. For $f=(1,w,\ldots,w^{d-1})$ the Fourier inverse
gives every cost as
$d^{-1}\sqrt{\sum |w|^{2k}\sum |w|^{-2k}}
=d^{-1}\sum |w|^{2k-d+1}$. The endpoint limit attains the bound.

**Rigidity at equality.** The gaps in the inequalities for $k=1$
must then tend to zero. Every summand of the gap is nonnegative.
For each fixed non-node frequency, strictness at $r=R$ forces both
coefficients zero. At the two nodes $H=\ell>0$ and the gap equals
$H(n)\|A_n-B_{-n}^*\|_{\rm HS}^2/2$. Hence
$$
 U=w^{-1}A+w^{d-1}B,\qquad U^{-1}=w A^*+w^{1-d}B^*.
$$
The two trace constraints imply $\|A\|_{\rm HS}^2=d-1$ and
$\|B\|_{\rm HS}^2=1$. Comparing powers in both inverse identities
gives $AA^*+BB^*=A^*A+B^*B=I$ and vanishing cross products.
Thus both are partial isometries of complementary initial and final
spaces, of ranks $d-1$ and one. Also $A^d=0$ from the lowest mode
of $U^d$. Since $\dim\ker A=1$, each $\ker A^j$ has dimension $j$
for $0\le j\le d$ by rank-nullity applied successively. Take a unit
$e_0\perp\ker A^{d-1}$. The vectors $e_j=A^je_0$ form an orthonormal
basis. Indeed write $K_s=\ker A^s$ and let $P$ project orthogonally
onto $K_1$. For $1\le s\le d$, $AK_s=K_{s-1}$ by containment and
dimension. If $x\perp K_s$ and $y\in K_{s-1}$, write $y=Az$ with
$z\in K_s$. Then
$$
 \langle Ax,y\rangle=\langle x,(I-P)z\rangle=0.
$$
Thus $A$ maps $K_s^\perp$ into $K_{s-1}^\perp$, isometrically since
$A^*A=I-P$. Starting from $e_0$, this gives unit vectors
$e_j\in K_{d-j}\cap K_{d-j-1}^\perp$ for $0\le j<d$.
The initial space of $B$ is $K_1$ and its final space is the
orthogonal complement of $\operatorname{ran} A$. Thus $B$ maps
$e_{d-1}$ to $e_0$ with phase one by $U^d=I$. The eigenline of $U$
for one is spanned by $\sum_{j=0}^{d-1}w^{d-1-j}e_j$. This gives the
unweighted monomials in reverse basis order. As in the volume case,
the proportionality factor is holomorphic and nowhere zero.

In particular the volume optimizer for $d\ge3$ has unequal row weights.
Its columns on the middle circle are not orthogonal, since a Fourier
matrix conjugating a diagonal matrix gives a diagonal result only for
scalar weights. The optimal oblique family is orthogonal there. Thus
neither family optimizes the other objective.

## One extra coordinate strictly improves volume

For weighted monomials with distinct integer exponents group their
squared moduli by exponent modulo $d$, and divide every group by
$|w|^{d-1}$. Denote the resulting masses by $m_k$. Diagonalizing the
Gram matrix by Fourier characters, also for rectangular frames, gives
$$
 \Delta=\frac{d^d\prod m_k}{(\sum m_k)^d}.
$$
In the matching optimum write $u_k(x)=e^{q_k x}/C_k$. Replace $w$ by
$e^{a\epsilon}w$ in its coordinates, multiply those coordinates by
$e^{-(d-1)a\epsilon/2}$, and append $\sqrt\epsilon\,w^d$. The masses
become $u_k(x+a\epsilon)$ with $\epsilon e^{(d+1)x}$ added to the zeroth.
Using $\sum q_k=0$ and $A(\pm L)=d$, the right derivative of
$\log\Delta$ at $\epsilon=0$ on the two ends is
$$
 -a A'(x)+e^{(d+1)x}\left(u_0(x)^{-1}-1\right).
$$
The sum of the last terms is
$2\cosh((d-1)L)\cosh(2dL)-2\cosh((d+1)L)>0$ since $2d>d+1$.
The slopes $A'(\pm L)$ are opposite and nonzero. Choose $a$ to make
the derivatives equal, hence positive. Continuity of the derivative in
the masses gives a uniform improvement near both ends for sufficiently
small positive $\epsilon$. The remaining compact interval had a strict
margin above $D$ and retains one. This proves strict improvement
throughout the closed interval, hence for the open-annulus infimum.

For two rays take $(1,\sqrt b\,w,w^2)$, $b=2\sqrt{\cosh(2L)}$.
The overlap amplitude is
$|2\cosh(2x)-b|/(2\cosh(2x)+b)$. Balancing the two extreme errors
gives the smallest maximum in this family,
$(\sqrt{\cosh(2L)}-1)/(\sqrt{\cosh(2L)}+1)$.
This leaves optimality among all three-coordinate detectors open.

Finally the unweighted monomial example has all pairwise overlap
amplitudes bounded by some $q<1$ on the closed annulus, by independence
and compactness. Its $p$th tensor power bounds them by $q^p$, so the
normalized determinants tend uniformly to one. Combining equal total
degrees using square roots of multiplicities preserves inner products
and needs only $p(d-1)+1$ coordinates. Exact orthogonality on an open
set in finite dimension would contradict [one-loop
rigidity](holonomy-branch-detector.md) applied to consecutive sheets.

## Reconstruction tests

* With known matching dimension and degree, a guaranteed volume $m>0$
  bounds $L$ from above by inversion of the strictly decreasing optimum.
  Equality of the guaranteed lower bound with the optimum determines the
  detector rays up to a unitary. A guarantee by itself does not certify
  optimality, and extra detector dimensions invalidate that bound.
* For the optimal volume detector, $\Delta$ at a fibre recovers
  $|\log |w||$ from strict increase of $A$ on $[0,L]$. It loses angle,
  starting sheet, and the choice of reciprocal radius. For example,
  $R=2,d=2$ gives infimum $16/25$ and supremal squared overlap $9/25$.
* With three independent rays, the full determinant and pair determinants
  also fix the real part of $G_{01}G_{12}G_{20}$ by expansion. Conjugating
  the Gram matrix reverses its imaginary part without changing any such
  reading. For a concrete ambiguity take diagonal ones and cyclic entries
  $1/4,1/4,i/4$. Both matrices are positive definite by strict diagonal
  dominance. Their cyclic products differ, so rephasing and a common
  unitary cannot identify the labelled triples. A complex cyclic
  permutation expectation in $T$ detects the distinction.
