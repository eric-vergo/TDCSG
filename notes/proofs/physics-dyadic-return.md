# Recovering centered tangent returns at two scales

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A radial cut at the marked site of a periodic trajectory gives a centered
return count. In the saturated tangent subsystem, doubling the number of
bins changes its ordinary generating function by the rational substitution
$z\mapsto 2z/(1-z^2)$. The continuum normalization then recovers the
special values selected by a rational cut from moments of one finite
system. At a quarter cut the alternating disk word gives $L(3,\chi_{-8})$,
$L(5,\chi_{-8}),\ldots$. Observing the auxiliary half-return gives the
even values of $\chi_8$.

Lean proves the equality of the closed side-decorated record count
with the weighted matrix trace, the rational block formula, the
centered substitution, and recovery by its compositional inverse.
The finite quarter-cut examples give $(\Delta_1,\Delta_2)=(1,6)$ at
four bins and $(2,24)$ at eight bins.
[Finite return algebra](../../TDCSG/Physics/DyadicReturn.lean) ·
[Formal series and inverse](../../TDCSG/Physics/DyadicReturnSeries.lean) ·
[Exact finite examples](../../TDCSG/Physics/DyadicReturnExamples.lean)

Build the finite checks with `lake build TDCSG.Physics.DyadicReturnExamples`.

Lean gives the [physical lifts](smoothing-tangent.md) of the selected
positive even records. The continuum limit, Fourier and Dirichlet
character arguments and tangent calibration below have written proofs. The spectral
calculation uses the unit-interval normalization of the
Calabi–Beukers–Kolk kernel whose spectrum was computed by Elkies.
The marked radial cut and its finite return interpretation use the
two-disk coding. [Elkies, §§3–4](https://arxiv.org/abs/math/0101168) ·
[Tangent spectrum and coding](physics-tangent-spectrum.md)

## Mark the start of an unsigned return

Take the identical squared-radius logistic profiles at radius $1/2$ and
centres $0,1$. Use $N=M+2$ and $0<h\le 1/(4096N^3)$. If $A_0$ is
the block of turns about zero, put $T(z)=1-A_0(z)$. The alternating
word is $T^2$. For a code with winding bins $1,\ldots,M$, retain both
source sides for $i+j<M+1$, retain the upper source side for $i+j=M+1$,
and forbid other edges. With $H_M(i,j)=[i+j\le M+1]$ and reversal $J$ the
unsigned transition matrix is
$$
 A_M=2H_M-J.
$$
Each marked closed path has one side choice per edge, including the
closing edge. The coding identifies these paths with fixed points in the
selected subsystem, including points whose least period divides the
counted period. The full-plane isolated-point census has a separate
multiplicity question. A finite census of this subsystem checks bands and sides
around the entire return. Odd powers of $T$ close only after the centre
exchange $z\mapsto1-z$. At an odd half-step the upper-side test in the
normalized coordinates is the lower-side test in physical coordinates.
[Tangent coding](physics-tangent-spectrum.md#an-exact-subsystem-at-finite-width) ·
[Radial scan](physics-radial-scan.md#which-disk-returns-are-counted)

For a cut after bin $B$, put $\beta=B/M$, $d=\min(B,M-B)$ and
$w_i=[i\le B]-\beta$. Its weight has sum zero. The centered count is
$$
 \Delta_p=\sum_{i=1}^B (A_M^p)_{ii}-\beta\operatorname{tr}(A_M^p),
 \qquad G_{M,B}(z)=\sum_{p\ge0}\Delta_p z^p .
$$
Here $\Delta_0=0$. The band bound $|Nx_h-j|\le1/4$ makes
$x_h<(B+1/2)/N$ an exact comparison in the gap. For $B=M/4$ and
$N=M+2$ this is exactly $x_h<1/4$. In general $x_h<b$ means
$|z_1|^2>1/4+h\log((1-b)/b)$. In the full recorded census the
tests $j_1/N<b$ and $x_h<b$ can differ only within $1/N$ of the cut
because $|j_1-Nx_h|<1$. Counting either test has the same normalized
limit. The upper and lower record bounds acquire one more boundary
hyperplane, of volume zero.

## The rational doubling proof

Pair bins $2i-1,2i$. In the ordering with all first children followed by
all second children the finer matrix has blocks
$$
 F=\begin{pmatrix}A_M+J&A_M\\A_M&A_M-J\end{pmatrix}.
$$
Off saturation the child block is constant. On saturation it is
$\left(\begin{smallmatrix}2&1\\1&0\end{smallmatrix}\right)$.
With $Q=\left(\begin{smallmatrix}I&I\\I&-I\end{smallmatrix}\right)$,
$Q^2=2I$ and $QF=\left(\begin{smallmatrix}2A_M&J\\J&0\end{smallmatrix}\right)Q$.
The two children carry the same weight, so the fine diagonal weight
$\operatorname{diag}(W,W)$ commutes with $Q$. Trace cyclicity therefore
preserves the weighted count under this change of basis. Here
$W=\operatorname{diag}(w)$ for any centered weight. This works for any
rational weights of sum zero copied to the two children.

To see why reflection cancels, write $P=A_M^p$ and let
$v_i=e_i+e_{i+1}$, $u_i=e_i-e_{i+1}$. Then $A_Mu_i=Jv_i$ and
$$
 P_{ii}-P_{i+1,i+1}
   =v_i^\top A_M^{p-1}Jv_i\quad(p\ge1).
$$
At the reflected pair $v_i$ becomes $Jv_i$. The resulting value is
identical by transposition. Thus the diagonal of $P+JPJ$ is constant,
also at $p=0$. For a centered weight its weighted sum is zero.

Let $S=(I-2zA_M-z^2 I)^{-1}$. Multiplying blocks shows that the
resolvent in the sum and difference coordinates is
$$
 \begin{pmatrix}S&zSJ\\zJS&I+z^2 JSJ\end{pmatrix}.
$$
Apply the reflection identity coefficient by coefficient to $S$, whose
coefficients are polynomials in $A_M$. The constant term from the
identity block gives $\operatorname{tr}(W)=0$. Hence the doubled readout is
$$
 G_{2M,2B}(z)=(1-z^2)\operatorname{tr}(WS)
            =G_{M,B}\!\left(\frac{2z}{1-z^2}\right).
$$
In particular
$$
 \Delta^{(2M)}_p=
 \sum_{\substack{k\ge1,\ j\ge0\\k+2j=p}}
      2^k\binom{k+j-1}{j}\Delta^{(M)}_k .
$$
The coefficient is positive for each $1\le k\le p$ of the same parity,
and zero for the opposite parity. For example
$\Delta'_2=4\Delta_2$, $\Delta'_3=8\Delta_3+2\Delta_1$ and
$\Delta'_4=16\Delta_4+8\Delta_2$. The linear and quadratic coefficients
at the coarse size are $d$ and $2B(M-B)$. Indeed $\operatorname{tr}A_M=M$
and its first $B$ diagonal entries sum to $B+d$. Also
$(A_M^2)_{ii}=4(M-i)+1$, which gives the second coefficient by summing.

## From one finite system to the continuum

The centered continuum trace for $p\ge2$ is
$$
 C_p(b)=\int_0^1([t<b]-b)K^p(t,t)\,dt
 =\frac{(2/\pi)^p}{\pi}
      \sum_{n>0\ {\rm odd}}\frac{\chi_4(n)^p\sin(\pi nb)}{n^{p+1}},
 \qquad Kf(t)=\int_0^{1-t}f(u)\,du .
$$
The marked-site Riemann sum is the integral of the cyclic kernel with
that site fixed. The squared normalized eigenfunction at odd frequency
$n$ is $1+\cos(\pi nt)$. Centering kills the constant. The resulting
diagonal expansion for $p\ge2$ is uniformly absolutely convergent by the
$O(n^{-p})$ eigenvalue bound and the bounded eigenfunctions. Direct
integration of $K^2(t,t)=1-t$ gives $C_2(b)=b(1-b)/2$. At $p=1$ the
counting limit is $C_1(b)=\min(b,1-b)/2$. Integrating its sine coefficients
on the two half intervals gives $2\sin(n\pi/2)/(\pi n)^2$, proving the
same arithmetic formula at degree one by an absolutely convergent
Fourier series. This argument needs only the marked count at degree one.

At rational $b=B/M$ apply the rational doubling law repeatedly. Write
$M_r=2^r M$, $B_r=2^r B$. Under the substitution
$z=\tan(t/(2M_r))$, the tangent double-angle identity gives
$$
 G_{M_r,B_r}(\tan(t/(2M_r)))=G_{M,B}(\tan(t/(2M))).
$$
The centered moments $\Delta^{(M_r)}_k/(2M_r)^k$ tend to $C_k(b)$:
they are Riemann sums and the reduced multiplicity affects only
boundary cells. The series $2M_r\tan(t/(2M_r))$ tends coefficientwise to
$t$. At every positive degree this proves the exact recovery formula
$$
 C_p(B/M)=[t^p]\sum_{k=1}^p \Delta_k\tan(t/(2M))^k.
$$
The normalization and the infinite tangent series are supplied by the
continuum scaling argument. The generating function of a finite
return matrix is rational. In the substitution the even powers use
only even input moments, and the odd powers use only odd input
moments. The two sectors can be treated separately. A finite table of
even measurements determines the even calibrated coefficients through
its measured order. The even component of the formal substitution is
unchanged by any perturbation supported in odd degrees. This is a
sharp parity limit of the calibration rule. The specified finite
matrix and its full model may independently predict odd moments. Applying the odd calibration as a measurement
requires the auxiliary half-return.

### Finite trigonometric form

For $A_M$, set $\theta_j=(2j+1)\pi/(2M)$, $0\le j<M$.
Summing the first $M+1-i$ cosines twice and subtracting the last shows
that $\sqrt{2/M}\cos((i-1/2)\theta_j)$ is a unit eigenvector with
eigenvalue $(-1)^j\cot(\theta_j/2)$. Summing the squared entries to
bin $B$ gives the centered mass $\sin(2B\theta_j)/(2M\sin\theta_j)$.
Thus the character numerators at rational cuts with denominator dividing
$M$ occur exactly at finite size, with trigonometric denominators.

For the unmodified triangle $H_M$, instead put $h_0=2M+1$ and
$\theta_j=(2j+1)\pi/h_0$. The unit eigenvectors are
$2\cos((i-1/2)\theta_j)/\sqrt{h_0}$, with eigenvalues
$(-1)^j/(2\sin(\theta_j/2))$. Subtracting the constant part
$2B/h_0$ from the first $B$ squared entries gives
$\sin(2B\theta_j)/(h_0\sin\theta_j)$. This finite constant part differs
from $B/M$. The grid permits $2B/h_0=2/3$ when $3\mid h_0$, yielding
the $-3$ character numerator on odds. A quarter can only be approximated
on this odd-denominator grid.

With $u=2\arctan z$, the finite saturated series also has the closed form
$$
 G_{M,B}(z)=
 \frac{\cos((M-2B)u)-\cos(Mu)+\sin(2du)}{4\cos(Mu)} .
$$
To verify it, the cosine resolvent
$R_r=\sum_j\cos(r\theta_j)/(\cos u-\cos\theta_j)$ for $0\le r\le M$
equals $M\sin((M-r)u)/(\sin u\cos(Mu))$. Its recurrence follows from
$R_M=0$, $R_1=\cos u R_0-M$ and the vanishing sum of
$\cos(r\theta_j)$ for $0<r<M$. The homogeneous solution has the form
$R_r^0=c\cos(ru)$ and vanishes at $r=M$ only for $c=0$ near zero.
The singularity at $u=0$ in the displayed fraction is removable.
The odd part uses $(-1)^j\sin(2B\theta_j)=\cos((M-2B)\theta_j)$
and gives $zR_{M-2d}/(2M(1+z^2))=\sin(2du)/(4\cos(Mu))$.
For the even part replace $B$ by $d$ in the sine numerator and use
$\sin(2d\theta)/\sin\theta=2\sum_{i=1}^d\cos((2i-1)\theta)$.
After the constant part cancels, summing the resolvents gives
$\sin((M-d)u)\sin(du)/(2\cos(Mu))$.

## Which Dirichlet values does a cut select?

Let $\chi_D$ denote the quadratic character of discriminant $D$.
At the quarter cut $\sin(\pi n/4)=\chi_{-8}(n)/\sqrt2$ on odds,
and $\chi_4=\chi_{-4}$. Thus even $p$ picks $\chi_{-8}$ and odd $p$
picks $\chi_{-4}\chi_{-8}=\chi_8$. Take $M=4$, $B=1$, $N=6$ to
measure the exact quarter cut at finite width. Here $\Delta_1=1$,
$\Delta_2=6$, $C_1=1/8$ and $C_2=3/32$, giving
$$
 L(2,\chi_8)=\frac{\pi^2}{8\sqrt2},\qquad
 L(3,\chi_{-8})=\frac{3\pi^3}{64\sqrt2}.
$$
This is an unsigned record measurement with one radial comparison and
centering by the total count. At $b=1/3$ the sine numerator is
$\sqrt3\,\chi_{-3}(n)/2$ on odds. For even $p$ the omission of even
terms multiplies $L(p+1,\chi_{-3})$ by $1+2^{-(p+1)}$.

For a single cut, normalize the sequence by $\sin(\pi b)$. Complete
multiplicativity on odds forces the term at nine to be the square of
the term at three. Put $v=1+2\cos(2\pi b)=\sin(3\pi b)/\sin(\pi b)$.
Since $\sin^2(\pi b)=(3-v)/4$, the condition is
$v(3-v^2(3-v))=v^2$, or $v(v-3)(v^2-1)=0$. For interior $b$ this
gives exactly $1/4,1/3,1/2$ and their reflections. Each works by the
character evaluations, with $\chi_{-4}$ at $1/2$. Multiplication by the
spectral parity factor preserves this classification.

For any Dirichlet character $\chi$ modulo $m$, choose
$\epsilon\in\{0,1\}$ with $\chi(-1)=(-1)^{\epsilon+1}$. Then
$\chi\chi_4^\epsilon$ is antisymmetric on the odd classes modulo $4m$.
The sines $\sin(2\pi kn/(4m))$, $1\le k\le m$, form a basis for that
space. Extend antisymmetric functions by zero to even classes and use
finite Fourier expansion. On the odds frequencies $k$ and $2m-k$
give the same sine. The antisymmetric subspace has dimension $m$ since
no odd residue is fixed by negation. The corresponding cuts are
$b=k/(2m)$. For the centered readout of
$\operatorname{sgn}(K)^\epsilon |K|^s$ on $\Re s>1$, choose their
linear combination using these sine coefficients. It gives
$$
 \frac{(2/\pi)^s}{\pi}(1-\chi(2)2^{-s-1})L(s+1,\chi).
$$
Periodic continuation gives the meromorphic identity. The general
character is selected by the coefficients of the combination. Raw
centered disk counts occur at parity-matched integral powers, with
odd powers using $T$. These identities evaluate special values and
supply no operator model for the nontrivial zeros.
[Continuation of periodic series](holonomy-periodic-series.md)

## Recover the scale map from two sizes

For $0<B<M$, the linear coefficient $d$ is positive. Formal inversion
therefore gives
$G_{M,B}^{-1}\circ G_{2M,2B}=R(z)=2z/(1-z^2)$. The inverse of $R$ is
$z/(1+\sqrt{1+z^2})$ with the square root of constant term one.
If only alternating
disk words are measured, use $E_{M,B}(y)=\sum_k\Delta_{2k}y^k$.
Its linear coefficient $2B(M-B)>0$ gives
$E_{M,B}^{-1}\circ E_{2M,2B}=4y/(1-y)^2$. In each coordinate the
resulting map has linear term $kz$ with $k=2$ or $4$. There is a unique
formal series $f(t)=t+\cdots$ satisfying $f(kt)=R(f(t))$ in that
coordinate. At degree $n\ge2$ the recursion divides by $k^n-k$.
The two solutions are $\tan t$ and $\tan^2\sqrt{t}$, respectively.
This extracts the calibration through any measured order after the
linear physical normalization is fixed. Its validity at all scales
comes from the block identity.
[Independent review](referee-report-dyadic-spin.md)
