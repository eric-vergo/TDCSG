# An extra zero from a single phase state

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## The modulus-twelve state

On the counting-measure register $V_q=\mathbb C[\mathbb Z/q]$, let $P_n e_j=e_{nj}$.
A nonzero $v$ gives the readout $a(n)=\langle v,P_nv\rangle/\|v\|^2$.
Use the coefficients $(0,-1,-1,0,1,1)$ at additive orders $(1,2,3,4,6,12)$.
The squared norm is $9$. Every unit fixes the vector. At
$\gcd(n,12)=1,2,3,4,6,12$, the values of $9a(n)$ are $9,4,-1,-4,-4,0$.
The divisor-sum identity gives

$$
9F_a(s)=\zeta(s)D(s),\qquad
D(s)=9-5\,2^{-s}-10\,3^{-s}-8\,4^{-s}+2\,6^{-s}+12\,12^{-s}.
$$

The identity holds throughout the punctured plane by the [periodic continuation](holonomy-periodic-series.md).
At $1/2$ the polynomial is negative and at $1$ it is $5/2$. The first sign follows by writing the value as
$5-5/\sqrt2-4/\sqrt3+2/\sqrt6$ and using the rational bounds $0.707<1/\sqrt2$, $0.577<1/\sqrt3$, $1/\sqrt6<0.409$.
The paired alternating series has strictly positive terms for real $s>0$ and gives
$(1-2^{1-s})\zeta(s)$, with the removable value taken at one. Hence the zero of $D$ inside $(1/2,1)$ is an extra zero of $F_a$.

The controlled unit-register cut of $a$ has rank one. The physical cut of $v$
into modulus four and modulus three has rank two. For residues $0,4,6,10$ the
local coordinates form a two-by-two minor with determinant $-1$. The
three rows of the full local invariant amplitude array are indexed by the
three additive orders modulo four, so it has two columns grouped by additive
order modulo three. This separates the two rank tests.

[PhaseCompressionBasic](../../TDCSG/Physics/PhaseCompressionBasic.lean) proves the finite statements, including
`power_mul`, `state_fixed`, `readout_table`, `readout_rank_one`, `state_not_product`,
and `readout_represents`. [PhaseCompressionZeta](../../TDCSG/Physics/PhaseCompressionZeta.lean)
proves `zeta_real_ne_zero` from the depth-one binary chart. [PhaseCompression](../../TDCSG/Physics/PhaseCompression.lean)
proves `continued_eq`, the residue `readout_mean = 5/18`, and `exists_extra_real_zero`
using these public interfaces. The finite results are in `import TDCSG`.
For the analytic results use `import TDCSG.Physics.PhaseCompression`, which
also loads the comparison with Mathlib's continuation.
[Independent review and examples](referee-report-spin-compression.md)

The following additional properties have written proofs. On the real axis write
$x=2^{-\sigma}$ and $y=3^{-\sigma}$. Then $D=9-5x-8x^2-y(10-2x-12x^2)$ and

$$
D'(\sigma)=(\log 2)x[5-2y+(16-24y)x]+(\log 3)y[10-2x-12x^2].
$$

For $\sigma\ge1/2$ we have $0<x<3/4$ and $0<y<2/3$. Both square brackets are
strictly positive. Thus $D$ has exactly one zero on this real interval and it
is simple as a complex analytic zero. The first derivative of the readout is
nonzero at the zero, since the zeta factor is nonzero there.

## The rightmost polynomial zero and its vertical copies

Let $A(x)=9-5x-8x^2$ and $B(x)=10-2x-12x^2$, so
$D(s)=A(2^{-s})-3^{-s}B(2^{-s})$. Write $\beta$ for the simple real zero,
$r=2^{-\sigma}$ and $t=3^{-\sigma}$. For $\sigma\ge\beta$,

$$
|A(r e^{i\theta})|^2-t^2|B(r e^{i\theta})|^2
$$

is a strictly concave quadratic in $\cos\theta$. The coefficient of
$\cos(2\theta)$ is $(-144+240t^2)r^2<0$. The value at angle zero is
nonnegative by $A(r)\ge tB(r)>0$, with equality only at $\beta$.
At angle $\pi$ the value is strictly positive, since $A(-r)\ge8$,
$0<B(-r)<12$ and $t<2/3$. Hence a zero throughout this half-plane
requires both prime phases to be one. The frequency ratio
$\log 3/\log 2$ is irrational by unique factorization, forcing height
zero. Thus $\beta$ is the unique rightmost zero of $D$.

For any $\epsilon>0$ choose an isolating disk about $\beta$ of radius less
than $\min(\epsilon,\beta-1/2,1-\beta,\pi/\log 2)$. At heights
$2\pi n/\log 2$ the first prime phase is one. The second returns
arbitrarily close to one with bounded gaps in $n$. Indeed the backwards
translates of any neighborhood of one under the irrational rotation
cover the circle by density, and compactness gives a finite subcover.
Continuity in the second phase makes the translated polynomial uniformly
close to the original on the disk boundary. Rouché's theorem gives one
simple zero in each sufficiently close return disk. The distinct disks
at positive heights are disjoint and their zeros lie strictly between
$\beta-\epsilon$ and $\beta$ in real part. This gives a positive linear
lower bound as a function of height. These zeros persist in the continued
readout, with possible extra multiplicity from zeta.

## Invertibility on a unit-character space

On a single unit-character space $W_\chi$, factor $n$ into its part coprime to $q$
and its prime powers dividing $q$. Absolute convergence for $\Re s>1$ gives

$$
\left.\sum_{n\ge1}P_n n^{-s}\right|_{W_\chi}
 =L(s,\chi\bmod q)\prod_{p\mid q}(I-p^{-s}P_p|_{W_\chi})^{-1}.
$$

The power maps commute, and powers of each $P_p$ belong to a finite set, so
the matrix factors continue by their geometric series and stay invertible on
$\Re s>0$. Consequently all local invariant factors of the continued matrix
have the same order as the scalar $L$ there, allowing a negative order at a
pole. Compression to one state can create the extra zero proved above.

At a prime power modulus, $P_p$ has $p$ preimages at each image coordinate.
Cauchy–Schwarz gives $\|P_p\|\le\sqrt p$ and equality follows by taking a
vector constant on a fibre and supported there. For $\sigma=\Re s>1/2$ the
Hermitian part of $I-p^{-s}P_p$ is strictly positive, and congruence with its
inverse gives the same property for the inverse. The argument also applies
on any unit-character space. Modulus one has a scalar factor equal to one.

For moduli six and ten, use the Chinese remainder theorem to split the two
prime registers. A local power map on its trivial space has matrix
$P=\left(\begin{smallmatrix}1&\sqrt{p-1}\\0&0\end{smallmatrix}\right)$ in the
orthonormal basis of zero and the uniform sum of the nonzero residues.
It is zero on each nontrivial local character space. A cross action by the
other prime contributes a unit phase on its character space. Set $A=I-zP$,
$r=|z|<1/\sqrt p$, $d=|1-z|$ and $\theta=\arg(1-z)$. Rotate by
$e^{-i\theta/2}$ and apply congruence with $\mathrm{diag}(d^{-1/2},1)$.
The resulting diagonals are $e^{i\theta/2}$ and $e^{-i\theta/2}$. After either
further rotation by $\pm\pi/4$, the Hermitian part has positive diagonals
and determinant

$$
\tfrac14\bigl(d+(1-pr^2)/d\bigr)>0.
$$

Undoing the diagonal congruence preserves strict positivity of both
Hermitian parts. Hence the numerical range of $e^{-i\theta/2}A$ lies in the
open sector of half-angle $\pi/4$ about the positive axis.
For sectorial matrices with half-angles less than $\pi/2$,
normalize the positive Hermitian part by congruence and diagonalize the
remaining Hermitian imaginary part unitarily. Tensoring the congruences adds
the angular bounds because the resulting tensor is diagonal. Inversion
reverses arguments via substitution $w=A^{-1}v$ in the quadratic form.
The two local factors therefore have a tensor product whose Hermitian part
is positive after a common rotation, and a nonzero state cannot compress
it to zero. Together with the prime-power case this excludes extra zeros
at every smaller modulus, for all complex parameters with $\Re s>1/2$.
The prime-power argument also rules out the modulus-twelve example on
product states across the local cut within a single unit-character space.

## A sharp universal bound in the convergence half-plane

Let $\sigma_*>3/2$ solve $\sum_p\arcsin(p^{1/2-\sigma_*})=\pi/2$. The prime sum
converges uniformly on $[3/2+\epsilon,\infty)$ for every $\epsilon>0$, strictly
decreases to zero, and diverges as $\sigma\downarrow3/2$. For the last claim,
$\arcsin(t)\ge t$ and the prime harmonic sum diverges. Indeed the finite
Euler product of $(1-1/p)^{-1}$ over $p\le N$ dominates the harmonic sum up
to $N$, and a finite prime harmonic sum would bound these products via
$-\log(1-1/p)\le 2/p$.

For $\Re s\ge\sigma_*$ the Hermitian part of the full operator series at
that argument is strictly positive for every modulus. On a unit-character
block use its tensor decomposition over prime powers. Each local inverse
factor at $p\mid q$ has sector half-angle at most
$\arcsin(p^{1/2-\Re s})$ by the norm estimate and the disk tangent bound
for the numerical range before inversion. Scalar Euler factors at $p\nmid q$
use the smaller angles $\arcsin(p^{-\Re s})$. The scalar factors converge
absolutely and have nonzero product. This leaves strict slack even at the
endpoint because there is at least one prime outside the finite modulus.
The tensor congruence bound gives positivity on each block, and the
orthogonal block sum gives it for all states.

For any real $1<\sigma<\sigma_*$ choose finitely many primes whose larger
angles sum to more than $\pi/2$. On the unit-invariant register of $p^m$ let
$e_j$ be the normalized sum on residues of order $p^j$. For $j\ge2$,
$P_p e_j=\sqrt p\,e_{j-1}$. A normalized geometric string on $e_2$ through
$e_m$ is an approximate eigenvector of $P_p$ for any point on the circle
of radius $\sqrt p$, with error bounded by $\sqrt{2p/(m-1)}$. Indeed
coefficients $\omega^{j-2}/\sqrt{m-1}$ for $|\omega|=1$ cancel
the interior errors for eigenvalue $\sqrt p\,\omega$, leaving only the
two endpoints. Since $\|(I-p^{-\sigma}P_p)^{-1}\|\le
(1-p^{1/2-\sigma})^{-1}$ independently of $m$, its normalized quadratic
forms tend to $(1-p^{1/2-\sigma}\omega)^{-1}$. These limits give all
arguments between the two tangencies to the disk. Choose local arguments with sum
in $(\pi/2,\pi)$ and tensor the geometric strings. The real part of the
quadratic form is negative for large finite exponents. The operator is
real for real $\sigma$, so the real part or the imaginary part of the
vector has negative real quadratic form. The zero-residue basis state
has positive quadratic form. Interpolating between the two noncollinear
real vectors gives a nonzero real state with a zero at $\sigma$.

## Squarefree moduli on the real axis

The trivial unit block has an exact criterion in the squarefree case. For
$p\mid q$ and real $\sigma>1$, put $r=p^{-\sigma}$ and

$$
\alpha_p(\sigma)=\arcsin\!\left(\frac{r\sqrt{p-1}}{2\sqrt{1-r}}\right).
$$

A finite squarefree modulus supports a real, unit-invariant same-state
zero at $\sigma$ exactly when $\sum_{p\mid q}\alpha_p(\sigma)\ge\pi/2$.
Indeed $A=I-rP$ in the prime trivial block above has rotated Hermitian
part of determinant $(1-r)\cos^2 t-r^2(p-1)/4$ at rotation angle $t$.
Its diagonals are positive for $|t|<\pi/2$. Taking
$t=\pm(\pi/2-\alpha_p)$ gives a positive semidefinite matrix with a
kernel, so the two bounding arguments are attained. The interior angles
are attained by continuity along the unit sphere and strict positivity
of the unrotated Hermitian part. The inverse attains the same angles with
sign reversed. If the sum is smaller than $\pi/2$, tensor congruence rules
out a zero. Otherwise choose local arguments with sum exactly $\pi/2$
and tensor the vectors. At least one nonzero real or imaginary part has
nonpositive form, and the positive zero-residue test state gives a real
zero by interpolation if needed. The omitted scalar Euler factors are
positive real at $\sigma$.

There is a smaller sharp threshold for these squarefree states, defined by
$\sum_p\alpha_p(\sigma)=\pi/2$. Each angle is strictly smaller than the
corresponding angle in the unrestricted bound. At $\sigma=3/2$ each angle
is at least $1/(2\sqrt2\,p)$, so the sum still diverges there. Monotonicity
and uniform convergence to the right give the smaller threshold, and
finite prime support excludes a zero at its endpoint.

## Exact tests at fixed modulus

Here the state is fixed by the units and the question concerns the finite
matrix factor, independent of its scalar L-function. For **real**
$\sigma>1/2$ and each exact prime power $p^a$ in $q$, set $z=p^{-\sigma}$.
Let $J_{p^a}$ be the real symmetric tridiagonal matrix of size $a+1$
with zero diagonal, first edge $z\sqrt{p-1}/(2\sqrt{1-z})$ and any
remaining edges $z\sqrt p/2$. The exact criterion for the existence of a
nonzero real state giving zero is

$$
\sum_{p^a\parallel q}\arcsin\lambda_{\max}(J_{p^a})\ge\pi/2.
$$

In the order basis $e_0,\ldots,e_a$, $P_p e_0=e_0$ and
$P_p e_1=\sqrt{p-1}\,e_0$, with the remaining shift as above. For
$A=I-zP_p$ take the Hermitian part of $e^{it}A$ and apply congruence by
$\operatorname{diag}((1-z)^{-1/2},1,\ldots,1)$. A diagonal unitary removes
the off-diagonal phases successively along the path. The result is
$\cos t\,I-J_{p^a}$. At $t=0$ strict positivity puts the largest
eigenvalue below one. It is positive by testing the first two coordinates.
At $t=\pm\arccos\lambda_{\max}$ a nonzero kernel vector attains the
corresponding bounding ray, since the unrotated real part is positive.
The local angle for the inverse follows by changing variables. Tensor
congruence, followed when necessary by the real interpolation argument
above, proves the criterion. For $a=1$ this recovers the squarefree test.

For **complex** $s$ with $\Re s>1/2$ and **squarefree** $q$, one can also
test at the actual prime phases. Now allow a complex unit-invariant state.
With $z=p^{-s}$, $r=|z|$ and $d=|1-z|$, define $0<\alpha_p<\pi/4$ by

$$
\sin^2\alpha_p=\frac12-\frac14\left(d+\frac{1-pr^2}{d}\right).
$$

The criterion for zero is $\sum_{p\mid q}\alpha_p\ge\pi/2$.
Indeed the centered and scaled two-dimensional matrix from the minimality
argument, after rotation by $t$, has Hermitian part with determinant
$\cos^2t-\sin^2(\theta/2)-r^2(p-1)/(4d)=\cos^2t-\sin^2\alpha_p$.
This gives the claimed angle range by the strict determinant bound at
$\pi/4$. At both first singular rotations the diagonals are still positive
because $\sin^2\alpha_p>\sin^2(\theta/2)$. The two bounding rays are
therefore attained, and every intermediate ray follows by continuity.
The inverse has opposite center angle and the same half-width.

If the angle sum is less than $\pi/2$, rotate by the total center
correction and use tensor congruence. Otherwise choose product inputs
with centered arguments $\pi/2$ and $-\pi/2$ by adding intermediate
local arguments. Their form values lie on opposite rays. To combine
them into a single pure state, use the congruences diagonalizing each
centered factor. In those coordinates the tensor form has values
$\sum_j b_j|w_j|^2$ for diagonal entries $b_j$. Scale the two inputs
so the form values cancel, add their squared coordinate moduli and take
square roots. Undoing the congruence gives a nonzero vector with zero
form. This tests the specified $s$ without approximating its phases by
vertical shifts.

The finite state gives a test case for [branch detection](holonomy-branch-detector.md),
where the order-one jet certifies that the compression zero is simple, and for
[tensor readouts](physics-phase-sector.md), where a product across one cut can coexist
with entanglement across the other. A next question is to minimize the
register dimension for a prescribed zero above one and to determine the
corresponding squarefree bound when unit characters may mix. The construction
uses a chosen phase observation. Its preparation by disk words is a separate
problem.
