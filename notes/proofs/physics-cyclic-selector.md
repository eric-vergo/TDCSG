# What simultaneous selectors reveal about a triangle phase

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For three unit left labels with equal absolute overlaps $u$, the least
squared error $E$ of [both action tests](physics-simplex-adjoint.md)
can distinguish the triangle product up to conjugation. It does so for
$0<u\le1/2$. At larger magnitudes there are **two separate intervals**
where a single error can give two answers.

| Magnitude $u$ | $E$ as the cosine of the loop phase increases |
| --- | --- |
| $(0,1/2]$ | strictly decreasing |
| $(1/2,1/\sqrt2)$ | decreases, then increases |
| $[1/\sqrt2,3/4]$ | strictly increasing |
| $(3/4,2^{-1/3})$ | decreases, then increases |
| $[2^{-1/3},1)$ | strictly decreasing |

[Lean](../../TDCSG/Physics/CyclicSelector.lean) checks the reduced
optimization on both branches and at singular inputs.
[The phase file](../../TDCSG/Physics/CyclicSelectorPhase.lean) checks
the complex columns, both invariants, the maximum formula and strict
ordering through $1/2$, and the exact difference at a fixed mixture.
The operator reduction, classification beyond $1/2$, stability and
three-mode positivity arguments below are written proofs.
[Independent review](referee-report-resolvent-selector.md) checks
both phase folds and the singular cases.

## From a coherent code to three real entries

Take the code $u_j\otimes e_j$ with orthonormal right labels $e_j$.
Test every left selector and its ambient adjoint against the same
logical sector projector, requiring the selectors to sum to identity.
By orthogonality, squared error on arbitrary superpositions is a
weighted mean of squared column errors, including leakage. Single
columns attain the maximum. Averaging each map with its adjoint preserves
the sum and cannot increase this maximum.

Rephase the three left labels so their oriented overlaps $01,12,20$
are all $z=u e^{i\theta}$, a cube root of the original product.
Solving along the first two edges forces the third. This changes only
logical basis phases. With $\omega=e^{2\pi i/3}$ set
$$
 p_j=(1+2\Re(z\omega^{-j}))/3,\quad v_j=\sqrt{p_j},\quad
 U=\operatorname{diag}(1,\omega,\omega^2).
$$
The Gram matrix has eigenvalues $3p_j$, so feasibility means all
$p_j\ge0$. Its realization $U^i v$ spans the occupied coordinates by
Fourier inversion. Equal Grams give an isometry of the spans even
when singular, since corresponding linear combinations have equal
norms. Orthogonal compression to the span preserves the identity sum,
symmetry and positivity, and contracts the tested residuals. Conversely
extend by $I/3$ independently on the complement. Thus one can always
work in three coordinates, including when some $p_j=0$.

Average the maps $U^{-k} F_{i+k} U^k$ over $k$ modulo three. Then
$F_i=U^i A U^{-i}/3$, and summing shows that $A$ has diagonal one.
Also average with $\overline{F_{-i}}$, which conjugates the residual
at the reflected column. The seed $A$ is now real symmetric.
Each average is over feasible families and preserves every uniform
bound by convexity. Conversely every such seed defines a resolution.
Write $x_i=A_{jk}$ opposite index $i$ and $s_i=v_jv_k$. With
$D_{ii}=1-p_i$ diagonal and $N_{ij}=v_i v_j$ off diagonal,
$N_{ii}=0$, put
$$
 L(d,x)=2(1+d)-4(1+d)s^\top x+x^\top(D+dN)x .
$$
The correct error times nine is $C=L(1,x)$ and either wrong one is
$W=L(-1/2,x)$. See **column_eq** and **worst_column**. The target is
$\min_x\max(C,W)/9$. The seed scale and the factor nine matter here.

## Exact minimization

Set $P=\sum_{i<j}p_i p_j=(1-u^2)/3$ and
$Q=\prod p_i=(1-3u^2+2u^3\cos(3\theta))/27$.
The correct weight of $L$ is $(1+2d)/3$. On $[-1/2,1]$ the quadratic
matrix $M=D+dN$ is positive semidefinite by the sum of squares
$$
 2x^\top Mx=\sum_{i<j}\big[(1+d)(v_jx_i+v_ix_j)^2+
 (1-d)(v_jx_i-v_ix_j)^2\big].
$$
For $P>0$ it is definite below one. Define
$$
 \Delta=(1-d^2)P+(1+d)^2(2d-1)Q,\qquad
 f(d,Q)=2(1+d)-4(1+d)^2
 \frac{(1-d^2)P^2+(2d-1)^2Q}{\Delta}.
$$
Here $\Delta=\det M$. For $\Delta>0$ the minimizing entries are
$$
 X_i=\frac{2(1+d)s_i}{\Delta}
 \big[(1-d^2)P+(2d-1)p_i(d-(1+d)p_i)\big].
$$
Direct substitution gives $MX=2(1+d)s$ and
$L(d,x)=f(d,Q)+(x-X)^\top M(x-X)$.
Thus $f$ is concave as an infimum of affine functions. Its derivative
is $2(C-W)/3$ evaluated at $X$. At an interior maximum the errors
coincide, and at either endpoint the selected error dominates.
Consequently $9E=\max f$. **optimal** and **optimal_upper** use
the intermediate value theorem for the slope, split at
$$
 f'(1/2,Q)=2-12P+54Q=-2u^2+4u^3\cos(3\theta).
$$
For $0<P$, **floor_iff** gives $E\ge u^2/3$ with equality exactly
when this slope vanishes. At $d=1/2$ the minimizing seed has $X_i=3s_i$.

When $Q=0<P$, cancel before evaluating at $d=1$. Then
$f=2(1+d)-4(1+d)^2P$. With $p_2=0$ set $x_0=x_1=0$ and
$x_2=\min(4\sqrt P,1/(2\sqrt P))$. **two_mode** gives
$$
 9E=\begin{cases}4-16P & P\le 1/8,\\ 1/(4P)&P>1/8.\end{cases}
$$
The uncancelled ratio at $d=1$ is undefined. For $P=0$ the labels
coincide up to phase and $E=4/9$ by **one_mode**. At $u=0$ the three
labels are orthogonal and $E=0$. Neither extreme has a variable phase.

## Two distinct losses of uniqueness

For fixed $0<u<1$, the allowed cosines are those in $[-1,1]$ with
$Q\ge0$. Indeed all one- and two-index principal minors are positive,
and the remaining determinant is $27Q$. Hence
$$
 \max(0,(1-3u^2-2u^3)/27)\le Q\le Q_+=(1-u)^2(1+2u)/27.
$$
For $d<1$, **difference** shows that an increase in $Q$ changes $f$
with the sign of
$$
 -(1-2d)\big(1-2d+(1+d)^2P\big).
$$
The only switches are $d=1/2$ and $d_0=3/(1+u)-1$, the latter
interior only for $u>1/2$. For $0<u<1$ the maximizing $d$ is unique. Indeed
$f''=-2r^\top M^{-1}r$ with $r=2s-NX$. If $r=0$ then $DX=2s$.
For positive weights, substituting in $NX=2s$ requires
$p_i/(1-p_j)+p_i/(1-p_k)=1$ for every $i$. At a smallest weight
both terms are at most $1/2$, with equality in both only for the
uniform triple. The two-mode parabola is already strictly concave.
For $Q>0$, $d=1$ gives zero and cannot maximize.

The first switch occurs at $Q_1=(1-2u^2)/27$. Below $Q_1$ the
maximizer lies below $1/2$, and above it the maximizer lies above.
For $u>1/2$ write $D_0=(2u-1)(1-u)/(1+u)$ and
$D_1=27(1-u)Q/(1+u)^3$. At the other switch,
$$
 f'(d_0,Q)=\frac{(8u-6)D_0-6D_1}{D_0+D_1}.
$$
The maximizer therefore lies above $d_0$ for $Q<Q_2$ and below it
for $Q>Q_2$, where
$$
 Q_2=(4u-3)(2u-1)(1+u)^2/81,\qquad
 81(Q_2-Q_+)=4u(2u^3-1).
$$
The two interior minima in the table occur respectively at $Q_1$
with $E=u^2/3$ and $Q_2$ with $E=(4u-2)/(3(1+u))$.
For a strictly increasing branch, evaluate both values at the
maximizing mixture for the smaller $Q$. For a strictly decreasing
branch, use the maximizing mixture for the larger $Q$. In each case
the strict sign makes one trial value larger than the other optimum.
Continuity extends the ordering to the endpoints. At $Q=0$ use any fixed
$d<1$ for the lower limit and an optimal two-mode seed for the upper
limit, choosing continuously varying Fourier amplitudes. Thus each
interior minimum gives **two** cosines at nearby errors above it.
The minimizing real symmetric seed on the occupied span is unique
by the strict quadratic minimum or the explicit two-mode solution.

## Stability and positivity

Bracket the maximizing $d$ by the slope. At any nonsingular trial,
$f/9$ and $\max(C,W)/9$ at $X$ bound the true answer. Their gap
is at most $|f'|/6$. These bounds permit certified stopping with
outward rounding. Close to $Q=0,d=1$ direct inversion is poorly
conditioned. Use the two-mode expression at $Q=0$. For a branch
away from the switches, the exact difference at a common mixture
bounds the error change on each side by evaluating at the two
optimizers. At either interior switch the inverse loses linear
stability. There $f$ is constant in $Q$ at the switching $d$,
$f_{dd}<0$, and $f_{dQ}\ne0$ by the displayed slope formulas.
Implicit differentiation gives $E''(Q)=-f_{dQ}^2/(9 f_{dd})>0$.
Thus even with a known branch the uncertainty in $Q$ scales as
the square root of the error uncertainty there. Converting to cosine
adds the factor $27/(2u^3)$, and converting cosine to angle loses
further precision near $\pm1$.

With three positive weights, requiring $A\succeq0$ costs strictly
unless all weights agree. The **correct column alone** controls the
positive problem. Write $x,y,z$ for the edges, $r=xyz$, and let
$R$ have diagonal one and opposite entries $-x+yz/2$ and cyclic
permutations. Then $C-W=3v^\top Rv$. The seed minors imply
$|x-yz|\le\sqrt{(1-y^2)(1-z^2)}\le1-|yz|$, and hence
$|x-yz/2|\le1-|yz|/2$. The two-index minors of $R$ are
nonnegative. Expansion gives
$$
 4\det R=(1+2r)\det A+3(1-x^2)(1-y^2)(1-z^2)\ge0
$$
since $1+2r\ge x^2+y^2+z^2$. Hence $R\succeq0$.

For three positive weights the unconstrained optimum has $d<1$
(in the uniform case choose $d=1/2$).
Matching it with a positive seed requires $C=W$ and the normal
equations by the positive wrong weight and strict quadratic minimum.
Then $\det R=0$ forces an edge of modulus one. Permute it to $z$.
If $z=-1$, the seed minors force $x=-y$ and a null vector of $R$
has first two entries summing to zero, impossible for $v$. Thus $z=1$,
the seed minors give $x=y=t$, and $R$ has kernel spanned by
$(1,1,t)$. The positive vector $v$ therefore satisfies
$v\propto(1,1,t)$ with $t>0$. The first normal equation gives
$t(1+t^2+2d)=2(1+d)t$, forcing $t=1$. Conversely the uniform triple admits exact orthogonal
selection. Compactness of the positive seed set makes the gap strict.

With two occupied modes compression leaves just one edge $|x_2|\le1$.
By **positive_two_mode**, minimizing $C$ clips $4\sqrt P$ at one, giving
$9E_+=4-16P$ for $P\le1/16$ and $9E_+=5-8\sqrt P$ otherwise.
**This creates an additional equality range** at small $P$.
For $1/16<P\le1/8$ the gap times nine is $(4\sqrt P-1)^2$.
Above $1/8$ the unconstrained unique edge $1/(2\sqrt P)$ exceeds
one except at the balanced trine $P=1/4$. One mode always has
a positive optimum. Together these give the full equality criterion.

## Disk and decoder controls

For the [controlled order-three orbit](physics-record-radius.md#cyclic-phases-and-a-disk-realization)
keep the orthogonal letter, prepare the orbit in the stated Fourier
superposition and apply the letter-controlled turn. Test selectors on
the orbit before erasure. A common unknown turn gives identical records.
At $z=-1/2$, **trine** gives $E=1/9$. At $z=1/2$ the floor gives
$1/12$ with the same pair magnitudes. For real overlap $17/20$
the [simplex controls](physics-simplex-adjoint.md) give
$289(19-\sqrt{37})/14580$ and $13/45$ with positivity.
The decoder after losing the orbit measures a different quantity,
$g=\max p_i$. It resolves both ambiguities since
$Q=g(P-g(1-g))$ by the characteristic polynomial. Alternatively,
testing repeated letters replaces $z$ by $z^k$. Study which choices
of $k$ break the two ambiguities while retaining adequate sensitivity.
