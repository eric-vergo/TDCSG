# Recovery when the erased records overlap

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Two logical letters admit a sharp polar decoder. With **three** letters,
each pair can prefer a different rotation of the decoder columns. In a
positive two-sector example the three pairwise optima predict $109/135$.
[Lean](../../TDCSG/Physics/RecordHolonomyThree.lean) proves that **every**
decoder loses at least $154/455625$ from that prediction. A written
calculation below puts the actual loss between $0.00315979$ and $0.00315982$.

## From the channel to two columns

Encode $|i\rangle$ as
$\sum_j\sqrt{x_{ij}}|i,j\rangle e_j$ with probability rows $x_i$,
orthonormal occupied visible labels and unit erased records $e_j$.
For an encoding with mutually orthogonal visible sector ranges and
one fixed record per sector, commuting sector effects have this form.
Diagonalize the effects together and normalize their nonzero visible
images. Orthogonality within a sector follows from this basis choice,
and orthogonality across sectors follows from the assumed visible
ranges. Two effects summing to identity always commute. Absent
visible labels can be added with zero amplitude, extending the decoder
on them with fresh ancilla tags.

Apply a decoding isometry to the visible system, then discard its
ancilla. Let $U_i$ have as column $j$ the component on the **correct**
logical output $i$ of the decoded $|i,j\rangle$. Projection makes $U_i$
contractive. For a maximally entangled logical input and reference,
projection onto that same entangled state leaves the vector
$K^{-1}\sum_i\psi_i$, where
$\psi_i=\sum_j\sqrt{x_{ij}}U_i(:,j)\otimes e_j$ and $K$ is the
number of letters. Its squared norm is entanglement fidelity. Thus
$$
 K^2 F=\sum_{i,k}\operatorname{Re}\operatorname{tr}(U_i C_{ik}U_k^*),
 \qquad C_{ik}(j,l)=\sqrt{x_{ij}x_{kl}}\langle e_l,e_j\rangle.
$$
Conversely any family of isometries $U_i$ works by sending each visible
column to its own logical letter tensored with its ancilla column.
Extend over unused visible dimensions with orthogonal tags. These
channel reductions are written arguments.

## Two sectors and two letters

Make the overlap $c$ real and nonnegative by opposite phases on a record
and its visible labels. Write the amplitude rows as $(x,y),(z,w)$.
For $C=C_{12}$ put
$$
 C=\begin{pmatrix}a&b\\d&e\end{pmatrix}
 =\begin{pmatrix}xz&cxw\\cyz&yw\end{pmatrix},\quad
 r=\sqrt{(a+e)^2+(b-d)^2}
 =\sqrt{c^2+(1-c^2)(xz+yw)^2}.
$$
Since $\det C\ge0$, $r$ is the sum of the singular values by squaring.
The [operator theorem](../../TDCSG/Physics/RecordHolonomy.lean)
`TDCSG.Physics.RecordHolonomy.optimal` proves the greatest fidelity is
$(1+r)/2$. Its hypotheses are normalized real rows, $xy,zw\ge0$,
$c^2\le1$ and one supplied real orthonormal pair in the target space.
It optimizes over all pairs contractive on real coordinates,
which include every physical pair in the underlying real inner product.
For $r>0$ take $(p,q)=(a+e,b-d)/r$. When $r=0$ take $(1,0)$.
The attaining witness rotates an arbitrary orthonormal pair $U$ into
$V=U R$, with $R=\left(\begin{smallmatrix}p&q\\-q&p\end{smallmatrix}\right)$.
Starting with complex orthonormal columns makes this a physical decoder.
This covers $c=0$ as in [orthogonal erasure](physics-qubit-recovery.md),
$c=1$ and vanishing amplitudes. Disjoint rows give $(1+c)/2$.

For $r>0$, `edge_deficit` proves
$$
 r(r-\operatorname{Re}\operatorname{tr}(UCV^*))
 \ge \det C\,(2-\operatorname{Re}\operatorname{tr}(URV^*)).
$$
Indeed $r C=R(C^* C+\det C\, I)$. Bound each of the two row
contributions from $C^*C$ by its squared length using both contractions.
The factor in parentheses on the right is `miss`. Twice this quantity
is $\|UR-V\|_F^2+2-\|U\|_F^2+2-\|V\|_F^2$, with $F$ on a norm
denoting the Frobenius norm.

For this witness the effective channel preserves both basis states and
scales coherences by $r$. It mixes identity with a sign flip of weight
$(1-r)/2$, an upper bound on half the diamond distance to identity.
Every decoder has at least that error by testing the entangled input
and measuring its ideal projector. This distance claim is written.

## A positive triangle

Use $c=7/18$ and probability rows
$(49,1)/50,(1,1)/2,(1,49)/50$. The three blocks have the following data.

| Edge | $r$ | $(p,q)$ | $\det C/r$ |
| --- | --- | --- | --- |
| 12 | $5/6$ | $(24,7)/25$ | $77/1080$ |
| 23 | $5/6$ | $(24,7)/25$ | $77/1080$ |
| 13 | $7/15$ | $(3,4)/5$ | $77/2160$ |

Write $z_{ik}=p_{ik}+\mathrm i q_{ik}$. In
[RecordHolonomyThree](../../TDCSG/Physics/RecordHolonomyThree.lean),
`triangle` gives
$|z_{12}z_{23}-z_{13}|^2\le 3\sum_{i<k}\mathrm{miss}_{ik}$
for arbitrary contractions. Compare $U_1R_{12}R_{23}$ to $U_1R_{13}$
through $U_2R_{23}$ and $U_3$. The squared distance between the ends
is the squared complex mismatch times $\|U_1\|_F^2$. The unused column
norms in `miss` cover the shortfall from two since the mismatch squared
is at most four. Here it is $16/125$. The three diagonal scores are
at most one, so `three_bound` gives
$$
 F\le \frac{3+2(5/6+5/6+7/15)}9-
 \frac29\frac{77}{2160}\frac{16}{375}
 =\frac{109}{135}-\frac{154}{455625}.
$$
No assumption on attainment enters this inequality.

More generally write the strictly positive amplitude rows as
$(\cos\alpha_i,\sin\alpha_i)$. The phase $z_{ik}$ is the normalization
of $\cos(\alpha_k-\alpha_i)+\mathrm i c\sin(\alpha_k-\alpha_i)$.
For ordered distinct angles with consecutive differences $A,B$, the
imaginary part of $z_{12}z_{23}\overline{z_{13}}$ is
$$
 -\frac{c(1-c^2)\sin A\sin B\sin(A+B)}{r_{12}r_{23}r_{13}}.
$$
Thus at $0<c<1$ every such triple forces a positive gap. Repeated rows
give a control case, as do orthogonal or identical records. With at most
two distinct rows reuse the corresponding optimal frames. At $c=0$ use
one frame throughout, and at $c=1$ rotate each row by its own angle.

## The exact simultaneous optimization (written)

In any number of sectors, pad each $U_i$ with $(I-U_i^*U_i)^{1/2}$ in
a fresh orthogonal summand for each letter. Here the original
correct-output blocks are complex contractions. The added summands
preserve cross scores and raise diagonal scores to one. Now $\psi_i$ ranges over purifications
of $\rho_i=\sum_j x_{ij}|e_j\rangle\langle e_j|$. Indeed two
purifications of a fixed state have the same Schmidt coefficients
and differ by an ancilla unitary after padding. It suffices to use
ancilla dimension the number of sectors, as the following argument shows.
For $f(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$,
$$
 \sqrt{F_*}=\max_\sigma K^{-1}\sum_i f(\rho_i,\sigma)
$$
over states on the span of the records. Pair the sum with a unit vector
purifying $\sigma$. The maximum real overlap for each summand is $f$,
by singular value decomposition of the product of the square roots
in canonical purifications. A unitary aligning both singular bases
attains the sum of singular values, and no diagonal entry of a unitary
has modulus above one. For any fixed test purification choose all these
unitaries independently in the stated dimension. Compactness of the
density matrices and continuity then give attainment. This is the
secrecy measure of [Nuradha, Mishra, Leditzky and Wilde, Eq. (5.59)
and Prop. 5.25](https://arxiv.org/pdf/2404.16101). The pairwise
alignments are discrete [Uhlmann parallel transport](https://www.physik.uni-leipzig.de/~uhlmann/PDF/Uh86a.pdf)
of purification amplitudes. Their product tests compatibility around a
finite list of states. No analytic continuation of germs is involved.

For full-rank blocks in any number of sectors, write $C_{ik}=R_{ik}P_{ik}$
with $R_{ik}$ unitary, $P_{ik}>0$ and least singular value $s_{ik}$.
After padding, the edge deficit is exactly
$\|(U_iR_{ik}-U_k)\sqrt{P_{ik}}\|_F^2/2$ by expansion. The triangle
inequality followed by weighted Cauchy–Schwarz now shows the pairwise
fidelity bound overestimates every decoder by at least
$$
 \frac{\|R_{12}R_{23}-R_{13}\|_F^2}
 {K^2(1/s_{12}+1/s_{23}+1/s_{13})}.
$$
Indeed the distance between the two transports from letter one is
at most the sum of the three edge distances. All triangle mismatches
vanish exactly when reference transports $U_i=R_{1i}$ attain every
pairwise optimum, with $R_{11}=I$. Full rank matters here. For three
orthogonal records, take probability rows uniform on the pairs
$12,23,13$. Identity frames attain every pairwise bound. Yet one can
extend the polar isometry for the first two rows by a minus sign on
the first coordinate, absent from the second row, giving a spurious
loop if the other two extensions are identities.

For the positive triangle with $c=7/18$ choose $e_{1,2}=(\sqrt{(1+c)/2},\pm\sqrt{(1-c)/2})$.
Conjugating by $\operatorname{diag}(1,-1)$ exchanges the outside states
and fixes the middle one. Average $\sigma$ with its conjugate to take
it diagonal. This cannot decrease the sum since
$f^2=\operatorname{tr}(\rho\sigma)+2\sqrt{\det\rho\det\sigma}$
for two dimensions, the off-diagonal terms in the outside traces cancel
in their mean, the determinant increases weakly and the square root is
concave. With diagonal $((1+z)/2,(1-z)/2)$ the answer is
$$
 F_*=\left(\max_{|z|\le1}g(z)\right)^2,\qquad
 g=(2f_{7/25}+f_1)/3,\quad
 f_a(z)=\sqrt{(1+cz+a\sqrt{1-c^2}\sqrt{1-z^2})/2}.
$$

Here is a rational check of $0.80424759<F_*<0.80424761$.
At $z_0=0.64759446$, lower bounds for
$\sqrt{1-c^2},\sqrt{1-z_0^2},f_{7/25},f_1$ are respectively
$0.921284663987,0.761985180549,0.851000517945,0.988394544457$.
Add $10^{-12}$ to each for upper bounds, verifiable by squaring in
that order. Substitute in
$4f_a f_a'=c-a z\sqrt{1-c^2}/\sqrt{1-z^2}$ to get
$|g'(z_0)|<2.2\cdot10^{-9}$. Concavity places the maximum between
$g(z_0)$ and $g(z_0)+2|g'(z_0)|$. Square these bounds. This tighter
interval is independent of the Lean deficit estimate.

[Independent review and rational verification](referee-report-jet-record.md)

## Verification

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.RecordHolonomyThree
~~~

~~~lean
import TDCSG.Physics.RecordHolonomyThree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

open TDCSG.Physics.RecordHolonomy

example (U V W : (EuclideanSpace ℂ (Fin 2)) × (EuclideanSpace ℂ (Fin 2)))
    (hu : Contractive U) (hv : Contractive V) (hw : Contractive W) :
    threeFidelity U V W < 109 / 135 :=
  (three_bound hu hv hw).trans_lt (by norm_num)

#print axioms edge_deficit
#print axioms optimal
#print axioms triangle
#print axioms three_bound
~~~
