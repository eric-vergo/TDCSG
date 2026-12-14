# Reconstructing a radial profile from marked tangent returns

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On the finite tangent subsystem with $M$ winding bins, weight each marked
return by the profile value at the second site and anchor the first site
to bin 1. The $M$ even half-step periods $2,4,\ldots,2M$ recover all $M$
bin weights. [RadialScanRecords](../../TDCSG/Physics/RadialScanRecords.lean)
proves that the decorated record counts determine the weights over any
commutative ring in which two is a unit. [TangentRecords](smoothing-tangent.md)
proves the physical lifts of the selected positive even records in Lean.
The determinant, Smith form and stability bound below have written proofs.

## Which disk returns are counted

Use the [tangent coding](physics-tangent-spectrum.md#an-exact-subsystem-at-finite-width)
with $N=M+2$ and $0<h\le 1/(4096N^3)$. On its shift, keep both choices of
source side on $i+j<M+1$ and keep only the upper side on $i+j=M+1$.
Reject other edges. This gives the matrix
$$
 A_{ij}=\begin{cases}
 2 & i+j<M+1,\\
 1 & i+j=M+1,\\
 0 & i+j>M+1.
 \end{cases}
$$
For a closed label path the source-side multiplicities multiply, including
on the closing edge. Keeping the initial site marked counts all fixed
points of the iterate on this subsystem, including smaller periods dividing
it. The weighted count at physical period $p+1$ is
$$
 y_p=\sum_{i=1}^M w_i A_{1i}(A^{2p+1})_{i1},\qquad 0\le p<M.
$$

The coordinates in the coding swap after one block. At even half-steps
the normalized point is the physical point, and at odd half-steps it is the
physical point reflected by $z\mapsto 1-z$. The anchor test and profile
weight use the distances to zero before the first block and to one
before the second block, respectively. The
reflection reverses the sign of the imaginary part when checking the
upper-side rule at odd half-steps. All winding labels in the coded subsystem
have $x_h$ in the disjoint bands $|Nx_h-j|\le 1/4$, so finite radial
comparisons recognize the bins with clearance. To select the subsystem
from an unrestricted census, check the bands, sides and edge rules around the
whole return, including its closing edge. The coding's uniqueness in these
bands justifies identifying the selected periodic point with its marked
record. The two marked sites give the profile readout on this selected
family. This reconstructs a bin-constant profile. Resolving variation within
a bin would require different data.

## Finite algebra

Write $n=M-1$, $C=A^2+I$, $D=\operatorname{diag}(A_{1i})$, and
$Q=4C^{-1}$. For $i\le j$, the first $M-j$ common entries in
the two rows contribute $4$ each and the last contributes $1$ on
the diagonal or $2$ off it. The identity corrects the diagonal to
$2$. Thus
$$
 C_{ij}=4(M-\max(i,j))+2.
$$
The matrix $Q$ has adjacent entries $-1$, all other off-diagonal
entries zero, and diagonal $2-[i=1]+[i=M]$. Successive column
differences give $CQ=4I$. For $M=1$, this says $2\cdot2=4$.

The first column of $Q^k$ is supported in the first $k+1$ rows
and its last supported entry is $(-1)^k$. Therefore
$L=[e_1,Qe_1,\ldots,Q^ne_1]$ is upper triangular with unit
diagonal entries up to sign. Reversing the columns of $A$ gives a
unit upper triangular matrix. If two is invertible, so are $D$ and
$C$.

For row vector $u=w^\top DA$ the data are $y_k=u(A^2)^k e_1$.
Set
$$
 b_k=\sum_{j=0}^{n-k}{n-k\choose j}y_j,\qquad s=u C^n.
$$
Then $sQ^k e_1=4^k b_k$. Solve $sL=(4^k b_k)_{k=0}^n$
by triangular substitution and compute
$$
 w^\top=4^{-n}sQ^nA^{-1}D^{-1}.
$$
In particular the same scan works in every odd characteristic. In
characteristic two $A$ is reversal and $y_k=w_M$ for all $k$.

### Determinant and Smith form

Reversing both indices of $C$ gives a minimum matrix. It
factors as a lower triangular matrix of ones, diagonal increments
$2,4,\ldots,4$, and the transpose of the first factor. Its
determinant is $2^{2M-1}$. Multiplying
$[e_1,C^{-1}e_1,\ldots,C^{-n}e_1]$ on the left by $C^n$
and reversing the columns gives the Krylov matrix for $C$.
The former matrix has determinant of magnitude $4^{-M(M-1)/2}$
by the triangular matrix $L$. The latter consequently has
determinant of magnitude $2^{(M-1)^2}$. Shifting $C$ by $-I$
changes the columns by a unit triangular binomial transform. The
remaining left factors $A,D$ have determinant magnitudes $1$
and $2^{M-1}$. The observation matrix has determinant of
magnitude $2^{M(M-1)}$.

For the Smith form, set $F=DA$ and $v=Fe_1=(4,\ldots,4,1)^\top$.
Change the columns to $FC^j e_1$, then multiply their generating
series by $\det(I-zC)$, retaining the first $M$ coefficients.
Both changes are integral and unit triangular. The resultant
polynomial has the expression
$$
 \det(I-zC)F(I-zC)^{-1}e_1
     =FQ\operatorname{adj}(Q-4zI)e_1/2.
$$
Indeed $I-zC=(Q-4zI)Q^{-1}$ and $\det Q=2$.
For $j\ge1$, the $z^j$ adjugate coefficient has entries
divisible by $4^j$. The factor $D$ supplies another two in
each of the first $M-1$ entries. After the displayed division by
two, the last entry is divisible by $4^j/2$. Subtract that last
entry times $v$ from column $j$ to clear it. This preserves
divisibility by $4^j$ in the other entries. Dividing each such
column by $4^j$ leaves an integer matrix of determinant magnitude
one by the determinant calculation. This proves the Smith
invariants $1,4,\ldots,4^{M-1}$. The transformed data come from
integer weights exactly when coordinate $j$ is divisible by $4^j$.
The largest possible denominator for integral input data in the
reconstructed rational weights is exactly $4^{M-1}$.

### Stability for raw weighted counts

The inverse from raw data to weights has maximum absolute row sum
exactly $2\cdot 4^{M-1}-1$. To see the signs of its entries, put
$B=A^2$ and $T=AJ=(I+S)(I-S)^{-1}$ where $J$ is reversal and
$S$ is the superdiagonal shift. Every minor of $T$ is nonnegative.
The upper bidiagonal factor $I+S$ has this property since a
nonzero term in any minor must match rows and columns in order.
The factor $(I-S)^{-1}$ is the product in increasing order of
the elementary upper bidiagonal matrices $I+E_{i,i+1}$, where
$E_{i,i+1}$ has a single unit entry. The Cauchy–Binet formula
preserves the property under products. Hence $B=TT^\top$
and $JF=JDJT^\top$ also have all minors nonnegative.

The same holds for the Krylov matrix $[e_1,Be_1,\ldots,B^ne_1]$.
Induct on the number of columns by prefixing $e_1$ to the product
of $B$ with the preceding prefix. A minor that uses $e_1$ is zero
or reduces by expansion to a minor of the product with positive sign.
It follows that reversing the rows of the observation columns
$[Fe_1,FBe_1,\ldots,FB^ne_1]$ gives a nonsingular matrix with
all minors nonnegative. Its inverse has checkerboard signs by
the cofactor formula. Thus the data $y_k=(-1)^k$ attain the maximum
absolute error in every reconstructed weight for errors bounded
by one.

For those alternating data, the triangular inverse has $b_k=0$
for $k<n$ and $b_n=1$, giving $s=(-1)^n4^n e_M^\top$.
Conjugating by the alternating sign diagonal replaces $Q$ by its
entrywise absolute value $Q_+$, and replaces $A^{-1}=JT^{-1}$
by $(-1)^n JT$. The absolute reconstructed weights therefore
form the row $e_M^\top Q_+^n JT D^{-1}$. The columns of
$T D^{-1}$ increase entrywise, so the largest output comes from
the last column. That column, after reversal, is
$(1,2,\ldots,2)^\top$. All row sums of $Q_+$ are four except
the first, which is two. Starting at $e_M^\top$ the first bin cannot
be reached in fewer than $n$ steps. Thus $e_M^\top Q_+^n$
has sum $4^n$ and first coefficient one, giving the claimed norm.
For $M=1$ the observation is the weight itself and the same formula
holds. Consequently raw error at most $\varepsilon$ in each reading
gives worst-case weight error $(2\cdot4^{M-1}-1)\varepsilon$.
Renormalizing each period or sampling counts changes the input error model.

## One-site blindness and the continuum

At finite size the centered single-site counts at all even periods
annihilate exactly the reflection-symmetric profiles. Let
$\theta_j=(2j+1)\pi/(2M)$ for $0\le j<M$. Put
$c_i=\cos((i-1/2)\theta_j)$ and $r=M+1-i$. Summing cosines gives
$\sum_{k=1}^r c_k=\sin(r\theta_j)/(2\sin(\theta_j/2))$. Hence
$$
 (Ac)_i=2\sum_{k=1}^r c_k-c_r
       =\cot(\theta_j/2)\sin((r-1/2)\theta_j)
       =(-1)^j\cot(\theta_j/2)c_i.
$$
Also $\sum_{i=1}^M\cos((2i-1)\theta_j)=\sin(2M\theta_j)/(2\sin\theta_j)=0$.
Therefore the squared norm of $c$ is $M/2$ and the centered squared
coordinates of its normalized vector are $\cos((2i-1)\theta_j)/M$.
The distinct nonzero squared eigenvalues separate the modes by a
Vandermonde system. Reflection of $i$ negates each centered mode. For the first $\lfloor M/2\rfloor$
positions, put $a_i=\cos((2i-1)\pi/(2M))>0$. The first
$\lfloor M/2\rfloor$ modes restricted to these positions are
the odd Chebyshev polynomials evaluated at the $a_i$. Dividing
by $a_i$ gives a polynomial basis in $a_i^2$ at distinct nodes,
so these modes span all antisymmetric profiles.

In the continuum, take a bounded measurable profile $w$. The even
single-site counts isolate the odd cosine
coefficients by successively removing dominant eigenvalues. The
repeated dominance argument is justified by absolute trace
summability from period two onward. For the two-site measurement,
restrict the first coordinate to $[0,\eta]$, divide its weighted
even-return count by $\eta$, and let $\eta$ decrease to zero.
For $Kf(t)=\int_0^{1-t}f(s)\,ds$, the limit is
$\int_0^1 w(t)(K^{2p-2}1)(t)\,dt$ at half-step period $2p$.
Both edges incident to the anchor converge to one almost everywhere.
Bounded convergence in the cycle integral leaves a chain of $2p-2$
kernel edges. Period two reads the mean of $w$. At period four,
the probe is $\int_0^{1-t}(1-s)\,ds=(1-t^2)/2$.
Starting with $1$, applying $K^2$ amounts to taking the second
derivative equal to minus the input with derivative zero at $t=0$
and value zero at $t=1$. It increases the degree of each even
polynomial by two with a nonzero new leading coefficient.
Thus the first $p$ readings span the moments against
$1,t^2,\ldots,t^{2p-2}$. Substitution $u=t^2$ gives ordinary
polynomial moments of the integrable density $w(\sqrt u)/(2\sqrt u)$.
Polynomial density determines this density almost everywhere and
hence determines $w$.

## Concrete checks

For $M=4$, the period-$2,4,6,8$ observations of the profile
$(1,-2,3,-4)$ are $(4,76,1876,47324)$. Triangular substitution
gives $b=(53184,2032,80,4)$ in the binomial step and recovers
the four weights exactly. The observation matrix, with rows ordered
by half-step period and columns by winding bin, is
$$
 \begin{pmatrix}
 4 & 4 & 4 & 1\\
 120 & 104 & 72 & 13\\
 3084 & 2620 & 1756 & 309\\
 78064 & 66192 & 44240 & 7769
 \end{pmatrix}.
$$
Direct enumeration of the cyclic label paths with source-side
multiplicity agrees with the matrix counts for $M=1,\ldots,4$. Exact arithmetic checks the
determinant, maximum entry denominator and inverse norm for
$M=1,\ldots,8$. The gcd of every size of minor gives the stated
Smith invariants for $M=1,\ldots,6$.
