# Reading three loop counts while keeping a quantum message

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At conductor 25 a primitive input can carry **five logical dimensions**
while identifying zero, one or two turns. Restrict the detector to
primitive output and the answer drops to **four**. A single extra
direction in the detector suffices if we can choose it. Reading one
residue alone never supplies that fifth dimension.

Write $N=5n=5^{e+2}$, $e\ge0$, and $m=\varphi(n)=4\cdot5^e$.
A dimension counts orthonormal message columns whose arbitrary complex
superpositions must survive. The three loop counts are additional labels.

| Conductor $N$ | Fibres $m$ | Primitive input dimension | Full output capacity | Primitive output capacity |
|---:|---:|---:|---:|---:|
| 25 | 4 | 16 | 5 | 4 |
| 125 | 20 | 80 | 29 | 20 |
| 625 | 100 | 400 | 149 | 100 |
| $5^{e+2}$ | $4\cdot5^e$ | $4m$ | $3m/2-1$ | $m$ |

The [Lean module](../../TDCSG/Physics/PrimitiveReadout.lean) proves both
capacity formulas, the Fourier support criterion and an asymmetry between
one and two turns. It constructs an optimal code recursively. The
identification with the primitive Dirichlet character span, a second
construction by interlacing, and the partial detector criterion below
are written proofs. All statements use the coefficient norm on one
period. Preparing these coefficients, implementing a controlled loop
and extracting them from a scalar germ are separate experimental questions.

## What is observed?

The space is $\mathbb C^N$ with counting norm. Restrict the coefficients
to indices coprime to $N$, extended by zero elsewhere. Each surviving
index has the unique form $a+nj$, where $0\le a<n$ is a unit and
$0\le j<5$. Lean uses exactly this $5m$-dimensional Hilbert space
(`Period n`, `unitLift`, `liftEquiv`). Put $\zeta_d=\exp(2\pi i/d)$.
One turn $M$ multiplies the coefficient at $a+nj$ by $\zeta_N^{a+nj}$.
No system bypasses $M$.

The primitive space $H$ also requires Fourier support on the units.
The Fourier coefficient at $5k$ is
$$
 \sum_a \zeta_n^{-ak}\sum_j x_{a+nj}.
$$
These are all the nonunit frequencies. Inversion modulo $n$ gives
$\sum_j x_{a+nj}=0$ separately for each $a$. This is
`primitive_iff_fourier` and `primitive_iff`.
For the character interpretation, the lifts of a fixed unit form a
coset of the kernel of reduction from units modulo $N$ to units
modulo $n$. The characters form an orthogonal basis of functions
on the finite unit group. A character trivial on the kernel is
induced modulo $n$ and has nonzero sum on every coset. Every other
character sums to zero on each coset. Coset averaging is a diagonal
projection in this basis. Its kernel is exactly the primitive
character span because every proper divisor of $N$ divides $n$.
A message can mix those character lines.

For columns $c_i\in H$, the decoder receives $M^r c_i$ with
$r\in\{0,1,2\}$. The criterion `Readable` requires
$$
  \langle M^r c_i,M^s c_j\rangle=\delta_{rs}\delta_{ij}.
$$
This is [ActionReadout.Joint](../../TDCSG/Physics/ActionReadoutBasic.lean)
with one representative per label. Distinct answers require orthogonal
output spaces, and a fixed label acts isometrically on the message.
Conversely the analysis map in `Readable.decode` recovers the whole
array of amplitudes, so it even preserves superpositions of labels.
The tests `Joint.logical` and `Joint.complement` check the two partial
traces on matrix units. In particular discarding a fixed decoded label
leaves every message coherence. The [square action](physics-action-readout.md)
has a further choice of label resolution. Here the labels are three
successive powers and need no quotient.

## The omitted mode and the strict bound

In each fibre use the orthonormal waves
$$
  f_{a,t}(j)=\frac{(\zeta_N^{a+nj})^t}{\sqrt5},\qquad 0\le t<5.
$$
Mode zero is the constant wave. The [Fourier calculations](../../TDCSG/Physics/PrimitiveReadoutModes.lean)
give inverse isometries `modes` and `coefficients`. In modes the turn is
$$
 S(x_0,x_1,x_2,x_3,x_4)=(\Omega x_4,x_0,x_1,x_2,x_3),
 \qquad \Omega_{aa}=\zeta_n^a.
$$
Thus $H$ excludes input row zero, while the full detector sees all five
rows. At higher powers the wrap phase really has order $n$.

Let $P$ project onto a $d$-dimensional code in $H$. Then
$Q=P+SPS^*+S^2P(S^*)^2$ is a projection. The traces of its diagonal
blocks numbered 1, 3 and 4 sum to $2d$, since these three windows
count each nonzero input row twice. Thus $2d\le3m$.
At equality all three blocks are identities. For any orthogonal
projection the sum of squared moduli across a row equals the diagonal
entry. Therefore every off-diagonal entry in those rows vanishes.
No assertion about the other two diagonal blocks is needed.

Comparing $Q_{33}$ and $Q_{44}$ gives $P_{11}=P_{44}$.
Then $Q_{11}=I$ gives $P_{11}+\Omega P_{11}\Omega^*=I$.
No two diagonal phases are opposite, since $n$ is odd. Entrywise,
$X+\Omega X\Omega^*=0$ forces $X=0$, so $P_{11}=I/2$. Also
$$
 P_{12}=0,\quad (P_{24}+P_{13})\Omega^*=0,\quad
 P_{13}+\Omega P_{41}=0,\quad P_{14}+\Omega P_{42}=0
$$
from $Q_{12},Q_{30},Q_{13},Q_{14}$. Hence
$P_{14}=\Omega P_{31}$ and $P_{13}=-\Omega P_{13}\Omega^*$.
Both blocks vanish. Row one of $P$ would now have squared norm
$1/4$ at each coordinate but diagonal $1/2$, a contradiction.
[Code.bound](../../TDCSG/Physics/PrimitiveReadoutBound.lean)
proves $2d<3m$ for arbitrary encoders and every unitary diagonal
wrap without antipodal entries.

## Constructing the extra dimensions

Call $A\subseteq\mathbb C^m$ isotropic if $A\perp\Omega A$.
Use independent messages in modes $1,2,4$ with spaces $A,A^\perp,A$
respectively. The one-step collision tests $A\perp A^\perp$.
The two-step collisions test the same pair and $A\perp\Omega A$.
Thus [attain](../../TDCSG/Physics/PrimitiveReadoutMix.lean) gives
$d=m+\dim A$. A direct sum of codes on single fibres has $d\le m$
since each five-dimensional fibre needs three orthogonal translates.

**A recursive construction in Lean.** Start at $n=5$ with a line
spanned by the vector with entries $\sqrt{3+z+\bar z}$ for the four
nontrivial fifth roots $z$. The radicand is $1+|1+z|^2$ and
$\sum_z z(3+z+\bar z)=-3-1+4=0$. For the step from $n$ to $5n$
the diagonal matrix of the new primitive roots becomes exactly $S$
in the five-mode basis. This auxiliary space has **all five modes**.
Choose the five coefficient spaces in order
$$
  A,\quad A^\perp,\quad A,\quad A^\perp,\quad A .
$$
Every adjacent pair is orthogonal. The wrap uses $A\perp\Omega A$.
The dimension changes from $r$ to $2m+r$ as $m$ becomes $5m$,
preserving $m/2-r=1$. The [lift](../../TDCSG/Physics/PrimitiveReadoutLift.lean)
uses actual unit residues and synthesizes the coefficient vectors
after each step. Now `isotropic_power` and `capacity` give the table.
The construction uses no interlacing or spectral classification theorem.

**A second proof by interlacing, on paper.** Put $l=m/2$. The upper
half of the primitive roots has arguments $\theta_i=2\pi a_i/n$
with $a_i=i+\lfloor(i-1)/4\rfloor$ for $1\le i\le l$.
Write $c_i=\cot\theta_i$ in decreasing order. Rescale each coordinate
and its conjugate by $1/\sqrt{\sin\theta_i}$. The two blocks of the
resulting form are $C+iI,C-iI$ with $C=\operatorname{diag}(c_i)$.
A common compression of $C$ and $-C$ by isometries $V,W$ gives an
isotropic graph $(Vx,Wx)$ after this rescaling.

For $i<l$, choose $\lambda_i$ in the intersection of
$(c_{i+1},c_i)$ and $(-c_{l+1-i},-c_{l-i})$. Indeed
$a_i+a_{l-i}\le(n-1)/2$ and
$a_{i+1}+a_{l+1-i}\ge(n+1)/2$ by the floor formula and
$l\equiv2\pmod4$. These are exactly the strict crossing inequalities.
For each of the two descending lists $b$ expand
$$
 \frac{\prod_i(z-\lambda_i)}{\prod_j(z-b_j)}
 =\sum_j\frac{w_j}{z-b_j}.
$$
The numerator and denominator derivative have the same sign at
each $b_j$ by strict interlacing, and comparison at infinity gives
$\sum w_j=1$. Set $v_j=\sqrt{w_j}$. The vectors
$(\lambda_i I-\operatorname{diag} b)^{-1}v$ lie in $v^\perp$
and are eigenvectors there for the compressed operator. Their
distinct eigenvalues ensure orthogonality. Normalizing gives
the desired isometries and rank $l-1$.

## Which observation loses information?

The projected detector keeps the amplitudes in $H$, with no
postselection or renormalization. In coefficient coordinates this
subtracts each fibre average. The orthogonality and lost squared
norm are `project_perp` and `project_loss`. After $r=1,2$ turns
the lost squared norm is $\|x_{5-r}\|^2$. On all of $H$ the
compressed maps have $m$ singular values zero and $3m$ ones.
Restrictions to smaller codes can have intermediate singular values.

The zero-turn output fixes the input normalization. Since every
turn preserves norm, exact projected joint decoding requires every
output to remain primitive (`projected_joint_iff`). In fact **one
turn alone** forces the smaller bound. Write the encoder as block
rows $B_t$ with $B_0=0$. If $B_4=0$, then
$$
  B_2^*B_1+B_3^*B_2=0,\qquad B_3^*B_1=0.
$$
Thus $B_1+B_2+B_3$ is an isometry into $\mathbb C^m$.
Using mode one alone attains $m$. In contrast, the optimal full
code above has $B_3=0$. Every two-turn output stays primitive.
At one turn the whole mode-four summand goes into row zero and is
lost by projection. The Lean statements are `Readable.one_bound`,
`projected_capacity` and `attain_two_safe`.

A different apparatus might split the two branches and keep an
outcome flag. Even granting access to the state in either branch
after the split cannot improve this $m$ bound for deterministic
recovery of an arbitrary message. At each fixed label both branch
probabilities must be independent of the message. To see this,
purify the decoding and compare basis vectors and their pairwise
superpositions. A pure restored message factors from its environment,
and linearity forces the same environment for all inputs. The flag
copied to the environment therefore has a fixed distribution.
For $d>m$ a branch into the $m$-dimensional discarded row cannot be a
nonzero scaled isometry, so its probability must be zero. This
channel argument is a written corollary. Coherently retaining both
branches without copying a flag is the full detector.

## Partial access to the discarded row, written proof

Retain all nonconstant modes and an $r$-dimensional subspace $K$
of row zero, coherently. Let $0\le r\le m$. As before, exact readout
requires zero leakage outside the accessible subspace, so
$\Omega\operatorname{ran} B_4\subseteq K$ and
$\Omega\operatorname{ran} B_3\subseteq K$.
On $\ker B_4$ the one-turn argument gives dimension at most $m$.
Hence $d\le m+r$. When the detector subspace can be designed, the
exact optimum is
$$
   m+\min\{r,m/2-1\}.
$$
Use an isotropic $A$ of dimension $\min\{r,m/2-1\}$ inside the
recursive construction, and choose $K$ containing $\Omega A$.
The unrestricted upper bound supplies the other inequality.

**Which fixed subspaces reach $m+r$?** Exactly those satisfying
$K\perp\Omega K$. Sufficiency uses $A=\Omega^*K$.
For necessity suppose equality holds. Decompose the message space
as $\ker B_4$ and its orthogonal complement, of dimensions $m,r$.
Write $B_t=[U_t\ V_t]$ accordingly. Thus $U_4=0$ and
$\Omega\operatorname{ran} V_4=K$. Form
$U(z)=\sum_{t=1}^3z^t U_t$, $V(z)=\sum_{t=1}^4z^t V_t$.
For $|z|=1$, $U(z)$ is a square isometry by the one-turn identities
and their adjoints. The two full compression equations are
$$
 B_2^*B_1+B_3^*B_2+B_4^*B_3=0,\qquad
 B_3^*B_1+B_4^*B_2+B_1^*\Omega B_4=0.
$$
Taking the off-diagonal message blocks and their adjoints gives
$$
 U(z)^*V(z)=z^{-2} U_1^*(z^5 I-\Omega)V_4.
$$
Indeed the constant term vanishes by isometry, the first harmonics
by the first equation, and the positive second harmonic by $U_4=0$
in the adjoint of the second equation. Multiply on the left by
$U(z)$, now using surjectivity, and compare Laurent coefficients
at $4$ and $-1$. They give
$V_4=U_1U_1^*V_4$ and $U_1U_1^*\Omega V_4=0$.
Consequently $V_4^*\Omega V_4=0$, proving the criterion.

At 25 a single mixed line $K=\Omega A$ from the seed suffices.
Any one coordinate line is invariant under $\Omega$ and fails.

## Coordinate detectors, written proof

Suppose $K$ keeps a subset of the individual constant-wave coordinates.
Then both $B_3$ and $B_4$ have range in $K$. There is a simple
obstruction for **any pair** of coordinates with distinct,
nonopposite phases $\lambda,\mu$, however close to opposite they are.
Take $L(z)=\sum_{t=1}^4 z^t B_t$ at each of the five roots $z^5=\lambda$.
The two compression equations give
$$
 L(z)^*L(z)=I+tuv^*+\bar t vu^*,\qquad
 t=z^{-2}(\lambda-\mu),\quad u=B_1^*e_\mu,\quad v=B_4^*e_\mu.
$$
Only the $\mu$ coordinate survives the factor $\lambda I-\Omega$
on the range of $B_4$. If $d>m$, every such Gram matrix is singular.
Using $\det(I+AB)=\det(I+BA)$ on the two columns, its determinant is
$$
 1+2\operatorname{Re}(t v^*u)
 -|t|^2\big(\|u\|^2\|v\|^2-|v^*u|^2\big).
$$
The linear term averages to zero over the five roots. But
$Q_{11}\le I$ gives $\|u\|^2+\|v\|^2\le1$, so the mean determinant is
at least $1-|\lambda-\mu|^2/4>0$. This contradiction applies even
without restricting $B_3$.

There is a complementary obstruction for larger clusters. Suppose
some common rotation sends every selected phase to real part $>1/4$.
Choose a unit scalar $w$ whose fifth power is that rotation.
Compress $wS+(wS)^2$ plus its adjoint to the inputs with no
mode four outside the selected coordinates. Its compression to the
code is zero. Use the basis change $w^t$ in mode $t$. On each
unselected fibre the three remaining modes give a three-by-three
matrix with zero diagonal and all other entries one, with eigenvalues
$2,-1,-1$. On a selected fibre the four-by-four Hermitian matrix has
zero diagonal and all other entries one except the corner pair
$z=w^5\Omega_{aa}$ and $\bar z$. The middle two-by-two block has
eigenvalues $1,-1$. Its Schur complement has diagonal $-2$ and
off-diagonal entries $z-2,\bar z-2$, hence is negative definite
because $|z-2|<2$. There is one positive direction per fibre and
no zero eigenvalue. Projection to the positive space is injective
on the code, proving $d\le m$.

**Complete coordinate test at 25.** The optimum is five exactly when
zero lies in the convex hull of the selected phases. Indeed a convex
balance gives an isotropic line supported on those coordinates by
taking square roots of the weights. The construction above then
has $\Omega A\subseteq K$. Conversely a finite set whose convex hull
misses zero lies in an open semicircle by strict separation. For
fifth roots the extreme points of such a set are at most $144^\circ$
apart. Rotate its midpoint to one and apply the cluster obstruction,
since $\cos(72^\circ)=(\sqrt5-1)/4>1/4$. The empty set also has
capacity four. Among the triples of exponents from $1,2,3,4$,
$\{1,2,4\}$ and $\{1,3,4\}$ work, while the two consecutive triples fail.

### Three fixed coordinate directions at any five-power

If the three accessible phases fit in an open semicircle, capacity
remains $m$. A triple surrounding zero gives exactly $m+1$. At
conductor 125 the residues $1,6,12$ modulo 25 span $22\pi/25$ and give
exactly twenty dimensions. The simpler condition that a rotation
make all three real parts exceed $1/4$ does not hold in this example.

For the upper bound let $\lambda$ be the middle phase on a
containing arc and let $\mu_1,\mu_2$ be the two extreme phases.
Use the same polynomial $L(z)$ as in the two-coordinate test.
The compression equations and $\sum_h B_h^* B_h=I_d$ give
$$
 L(z)^*L(z)=I_d+z^{-2}B_1^*(z^5 I-\Omega)B_4
       +\big[z^{-2}B_1^*(z^5 I-\Omega)B_4\big]^*
 \qquad (|z|=1).
$$
Evaluate at the five roots of $z^5=\lambda$. The term from the
middle coordinate vanishes. Put $U=B_1$ and $V=\Omega B_4$ restricted
to the two extreme rows. The assumption
$\Omega\operatorname{ran}B_4\subseteq K$ excludes any other terms.
Write $C=\operatorname{diag}(\lambda\bar\mu_i-1)$, $D=U^*CV$ and
$t=z^{-2}$. Now $L(z)^*L(z)=I_d+tD+\bar t D^*$.
The restriction of the projection block
$Q_{11}=B_1B_1^*+\Omega B_4B_4^*\Omega^*$ gives $X+Y\le I$ for
$X=UU^*$ and $Y=VV^*$.

If $d>m$, all five Gram determinants vanish. With $W=\binom U V$,
the identity $\det(I+AB)=\det(I+BA)$ expresses their values as
four-by-four determinants
$$
 \det\left(I+
 \begin{pmatrix}0&tC\\\bar t C^*&0\end{pmatrix}WW^*\right).
$$
The five $t$ values differ by fifth roots. Averaging kills each
power $t^k$ with $0<|k|\le4$. The degree-two term
$\big[(\operatorname{tr}F)^2-\operatorname{tr}(F^2)\big]/2$ for
$F=tD+\bar tD^*$ contributes
$|\operatorname{tr}D|^2-\operatorname{tr}(D^*D)$ to the average.
The degree-four term is $|\det C|^2\det(WW^*)\ge0$.
The averaged determinant is therefore at least
$1-\operatorname{tr}(D^*D)$.

Write $C=\operatorname{diag}(c_1,c_2)$ with
$\mu_1=\lambda e^{-ia}$ and $\mu_2=\lambda e^{ib}$, where
$a,b>0$ and $a+b<\pi$. The half-angle formula gives
$\Re(c_1\bar c_2)=-4\sin(a/2)\sin(b/2)\cos((a+b)/2)<0$.
Using $Y\le I-X$ yields
$$
 \operatorname{tr}(D^*D)
 \le \operatorname{tr}(C^*XC(I-X))
 =\sum_{i=1}^2 |c_i|^2 X_{ii}(1-X_{ii})
   -2\Re(c_1\bar c_2)|X_{12}|^2
 \le \tfrac14|c_1-c_2|^2<1.
$$
Here $0\le X\le I$ implies $|X_{12}|\le1/2$, since
$\|X-I/2\|\le1/2$. The strict inequality follows from
$|c_1-c_2|=|\mu_1-\mu_2|<2$. This contradicts the vanishing
Gram determinants. The mode-one code always gives $m$.

For a surrounding triple, restrict the message to the kernel of
one chosen row of $\Omega B_4$. This loses at most one dimension
and preserves the orthogonal joint outputs. The two-coordinate
obstruction only requires support of $B_4$ on the two remaining
rows, so the restricted message has dimension at most $m$.
The original dimension is at most $m+1$, attained by the balanced
line. Five-power phases have no antipodal pair, so every accessible
triple falls into one of the two cases.

In general, if $r$ coordinates are accessible and $s$ of them
satisfy an obstruction using only $B_4$, restrict the message to
kill the other $r-s$ rows of $\Omega B_4$. This gives
$d\le m+r-s$. The exact capacity for larger fixed coordinate sets
outside the cluster test remains open.
[Independent review](referee-report-cover-memory-edge.md)

## Replay

Run `lake build TDCSG.Physics.PrimitiveReadout` and
`lake env lean scripts/physics/PrimitiveReadout.lean`. The
[downstream checks](../../scripts/physics/PrimitiveReadout.lean) cover the
three displayed conductors, a compulsory one-turn loss, two-turn
safety, failure of projected decoding at five dimensions, coherent
amplitudes and an off-diagonal matrix unit. They also print the
axioms of the named results.
