# Spin signs on the saturation line

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Allowing just one source side on the saturation line forces the
signed transfer radius to one at every size. [SignedEdge](../../TDCSG/Physics/SignedEdge.lean)
proves the powers and signed counts on decorated records. Lean gives the
[physical lifts](smoothing-tangent.md) of the selected positive even records.
The spin comparison and perturbation results below have written proofs.

## From records to signs

Use the [tangent subsystem](physics-tangent-spectrum.md#an-exact-subsystem-at-finite-width)
at $N=M+2$, $M\ge1$ and $0<h\le1/(4096N^3)$. Keep both sides when
$i+j<M+1$ and the upper source side alone at equality. The
[radial scan](physics-radial-scan.md) explains the reflection at odd
half-steps and the closing edge. Since $|Nx_h-i|\le1/4$, the lifted
block differs from its shortest turn by the sign $d_i=(-1)^i$.
The auxiliary exchange of centres here changes the coordinates of the
record. Two half-steps give one physical word. Reversing a block inverts
both phases in the comparison and preserves the sign. The closed-path
product compares the actual word with the sequence of blockwise reference
turns. To read that product as a spin phase requires a coherent reference
with the same endpoints and matched remaining phases. The same signs can
be computed from the recorded winding labels alone.

Let $A$ count these sides, $D=\operatorname{diag}(d_i)$, $B=DA$,
$u=D\mathbf1$, $Q=u\mathbf1^\top$ and $\sigma=(-1)^{M+1}$.
In Lean $M=n+1$ and label $i$ has index $i-1$. The theorem
`sum_pathSign` sums over the actual `RadialScan.SidePath` choices,
giving $(B^k)_{ij}$ at length $k$. Thus `cyclic_eq_trace` counts all
marked closed records with their signs, including smaller periods
dividing the specified period. The restriction to selected records
matters. There is no assertion about all isolated points on the plane.

Alternating the entries of each row of $A$ gives $-1$. For $i\le j$
the product of rows $i,j$ is twice row $j$ entrywise, except for a
deficit of one at column $M+1-j$ if $i=j$. Consequently
$B^2=-\sigma I-2Q$ and $BQ=-Q$. By `transfer_pow` and `cyclic_eq`,

| Size | $B^{2p}$ | Signed count |
| --- | --- | --- |
| $M$ even | $I-2pQ$ | $M$ |
| $M$ odd | $(-1)^pI+((-1)^p-1)Q$ | $1+(M-1)(-1)^p$ |

The powers grow at most linearly and $Bu=-u$, giving radius one.
At even size, `prefix_excess` proves that the count starting in the
first $b$ bins minus $b$ is zero for even $b$ and $2p$ for odd $b$.
This is also the centered prefix count, since the total is $M$.
At two bins a cut after bin one gives $2$ at the first physical
period. Doubling to four bins and cutting after bin two gives zero.
Thus the signed prefix counts fail the unsigned doubling law at its
first physical period.
[Unsigned doubling](physics-dyadic-return.md) ·
[Independent review](referee-report-dyadic-spin.md)

## Moving the boundary weight uniformly

Write $J$ for reversal, $B_\eta=D(A+\eta J)$ and $|\eta|\le1$ real.
Only $\eta=-1,0,1$ count selections of zero, one or two sides
literally. Other values weight observations. The transition occurs
at scale $1/M$. Put $L=M|\eta|$. Then
$$
 \rho(B_\eta)\sim 2\sqrt{L/\log L}\quad (L\to\infty),
 \qquad \rho(B_\eta)=O(1)\quad(L=O(1)).
$$

To prove this set $U=AJ$, upper triangular with diagonal one and
twos above it. Alternating summation gives $DUD=U^{-1}$,
$U+U^\top=2\mathbf1\mathbf1^\top$ and $(U^{-1}\mathbf1)_i=(-1)^{M-i}$.
Since $JDJ=\sigma D$,
$$
 \sigma B_\eta^2=(U^{-1}+\eta I)(U^\top+\eta I)
 =(\eta^2-1)I-4\eta K+2(U^{-1}\mathbf1+\eta\mathbf1)\mathbf1^\top,
 \qquad K_{ij}=[j>i,\ j-i\text{ odd}].
$$
With $x=\lambda+1-\eta^2$, let
$F_M=x^{-M}\det(\lambda I-\sigma B_\eta^2)$, $F_0=1$.
The triangular part and the rank-one determinant identity give
$F_M=1-2\sum_{k=0}^{M-1}y_k$ where, indexing from the last row,
$$
 x y_k + 4\eta\sum_{0\le j<k,\ k-j\text{ odd}} y_j=(-1)^k+\eta .
$$
Summing this recurrence at fixed $\eta,x$ gives
$$
 \sum_{M\ge0}F_M w^M=\frac{x+(x+2\eta-2)w}{x(1-w^2)+4\eta w}.
$$
Near $\eta/x=0$ choose $a=\operatorname{arsinh}(2\eta/x)$ near zero.
The two recurrence roots give
$$
 2\cosh(a)F_M=(\cosh a+1-2/x)e^{-Ma}
    +(-1)^M(\cosh a-1+2/x)e^{Ma}.
$$

**Bounded scale.** If $M\eta\to c$ along fixed parity, $F_M$ tends
locally uniformly on the sphere off $x=0$ to
$(1-1/x)e^{-2c/x}+(-1)^M e^{2c/x}/x$. The value at infinity is one.
Thus roots stay bounded, and away from zero converge locally with
multiplicity to the solutions of $x-1=\sigma e^{4c/x}$ by Rouché's
theorem. In particular the limiting **squared** radius is
$$
 \sup\bigl(\{1\}\cup\{|x-1|: x\ne0,\ x-1=\sigma e^{4c/x}\}\bigr).
$$
Indeed roots approaching zero contribute at most one in the limit,
and $|\det B_\eta|^{1/M}=|1+\eta|$ gives the lower bound one.
Taking subsequences gives boundedness for all bounded $L$.

**Diverging scale.** For a root with $|x|\to\infty$, put $u=2Ma$.
The exact equation is
$$
 e^{-u}=\sigma\frac{\cosh a-1+2/x}{\cosh a+1-2/x}
       =\frac{\sigma u}{4M\eta}(1+o(1)).
$$
Here $\cosh a-1=O(|x|^{-2})$ and $u\sim4M\eta/x$ uniformly for
$0<|\eta|\le1$. Hence $e^{-|u|}\le(1+o(1))|u|/(4L)$ and
$|u|\ge(1-o(1))\log L$. This bounds $|x|$ from above.
For a matching root set $H=\log(4L)$, $\epsilon=\sigma\operatorname{sgn}\eta$,
and take $\theta=0$ if $\epsilon=1$, $\pi$ otherwise. Substitute
$u=H-\log H+i\theta+v$ and $x=2\eta/\sinh(u/(2M))$.
Uniformly on $|v|\le1$ we have $|x|\to\infty$. The difference of
the two sides of the exact equation, times $4L/H$, tends along fixed
$\epsilon$ to $\epsilon(e^{-v}-1)$. Rouché gives a root in that disk.
It has $|x|\sim4L/\log L$. Since $|\lambda-x|\le1$, taking square
roots gives the asserted transfer radius, including both endpoints.

## Separated changes and physical periods

Now change only the directed edges $i\to\bar i=M+1-i$ by amounts
$\eta_i$ in the **side count**, with no centre or reversal pair among
the chosen labels. Let $B'$ be the resulting signed transfer. Put
$t=\sigma z^2/(1+\sigma z^2)$ and $P(t)=\prod_i(1-t\eta_i)$. Then
$$
 \frac{\det(I-zB')}{\det(I-zB)}
   =\frac{P(t)+zP(-t)}{1+z}.
$$
Indeed $R=(I-zB)^{-1}=(I+zB-2z^2Q/(1+z))/(1+\sigma z^2)$.
Order the changed labels increasingly. The determinant lemma gives
entries $\delta_{ij}-zR_{\bar i,j}d_j\eta_j$. The separation
hypothesis kills the identity term of $R_{\bar i,j}$. Conjugating
by the diagonal signs leaves a lower triangular matrix with diagonal
$1-t\eta_i$ and entries $-2t\eta_j$ below it, plus the rank-one
matrix with entries $2tz\eta_j/(1+z)$. Solve the triangular system
against ones. Its partial sums $s_i=1+2t\sum_{j\le i}\eta_j y_j$
start at one before the first label and multiply by
$(1+t\eta_i)/(1-t\eta_i)$ at each step. Applying the determinant
lemma again gives the formula, as an identity near zero.

At even size a single change gives ratio $1+\eta z^2/(1+z)^2$.
For nonzero $\eta$ this replaces two copies of $-1$ by the roots
of $(\lambda+1)^2+\eta=0$. Adding a side gives radius $\sqrt2$, deleting
the edge gives radius two. Thus removing records can increase signed
growth.

Multiplying the ratios at $z,-z$ gives the determinant ratio for the
squares at $q=z^2=\sigma t/(1-t)$. Its log coefficient of $q^p$
is $-\operatorname{tr}((B')^{2p}-B^{2p})/p$. Multiply the ratio by
$1-q$ to obtain $H(t)=P(t)^2-q(t)P(-t)^2$. Then
$$
 P(t)^2=\frac{H(t)+q(t)H(-t)}{1-q(t)q(-t)}.
$$
The denominator has constant term one. Taking the square root with
constant term one through degree $k$ recovers $P$ from the first $k$
physical signed counts for at most $k$ changes. Factoring recovers
the multiset of nonzero weights, while their positions disappear.

For comparison, change just one noncentral edge in $A$ by $\eta$.
The changes in traces of powers two and four are respectively
$2\eta$ and $4\eta(4M-3+8(i-1)(M-i))+2\eta^2$.
The perturbation squares to zero. In the fourth power only alternating
placements of two perturbations survive, and the linear term uses
$(A^3)_{\bar i,i}=4M-3+8(i-1)(M-i)$ by summing the
[minimum kernel](physics-radial-scan.md#finite-algebra) against row
$\bar i$. These unsigned measurements locate a nonzero change up to
reversal, which transposes the matrix. A Gram determinant uses a
different product once the perturbation breaks symmetry.
