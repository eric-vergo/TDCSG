# Complementary recovery with nonorthogonal detectors

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take two finite families of vectors $u_a$ and $v_b$ in finite-dimensional
complex Hilbert spaces. Assume each family is linearly independent. The
code is the span of the products $u_a\otimes v_b$ on occupied pairs
$(a,b)\in S$. An operator on the code belongs to the left algebra if it
is the restriction of $T\otimes I$ and $T^*\otimes I$ also preserves
the code. Exchange banks to define the right algebra.

**The two algebras are mutual commutants exactly when**

1. three occupied corners force the fourth, so the support splits into
   complete rectangles on disjoint sets of labels, and
2. distinct rectangles have orthogonal local spans on each side separately.

Thus arbitrary overlaps within one rectangle are allowed under independence.
Even orthogonal *products* can fail the second test. For two isolated
edges it suffices to make one local pair overlap while the opposite
pair stays orthogonal.

## Physical span and coordinates

[Oblique.lean](../../TDCSG/Physics/Oblique.lean) proves the criterion as
`complementary_iff` in `TDCSG.Physics.Holography.Oblique`.
`independent_record` checks that the occupied products form a basis of
their span. An isometry from an abstract register onto this span exists
by choosing an orthonormal basis. Preparing the prescribed products
from orthonormal inputs by a linear isometry requires those products
themselves to be orthonormal. Their Gram matrix has entries
$G_{ab,cd}=\langle u_a,u_c\rangle\langle v_b,v_d\rangle$.

In product coordinates `restricts_iff_tensor` identifies the slice
equations with
$(T\otimes I)(u_a\otimes v_b)=\sum_{(c,d)\in S}O_{cd,ab}\,u_c\otimes v_d$.
Apply the same equations to the physical adjoint with a second matrix
$P$. The inherited inner product then gives $GP=O^*G$, so imposing
$P=O^*$ in these coordinates could exclude valid operators.

## Proof of the criterion

Let $U_b$ be the span of the $u_a$ neighbouring $b$. Independence on the
opposite bank makes each $U_b$ invariant under both $T$ and $T^*$.
Hence $T$ commutes with the orthogonal projection onto $U_b$.

Every diagonal test of one first label $a$ commutes with the right
algebra because the right action preserves first labels. If the left
algebra is that commutant, its physical realization fixes $u_a$ when
used and kills all of $U_d$ whenever $(a,d)$ is absent. Projecting
$u_a$ onto $U_d$ must then give zero. This is `separated_of_left_eq`.
The equivalent Gram test `separated_iff_inner` reads

$$
(a,b),(c,d)\in S,\quad (a,d)\notin S
\quad\Longrightarrow\quad \langle u_a,u_c\rangle=0.
$$

With this test, each column projection acts by its membership bit on
every used vector. A left action commuting with all column projections
can therefore mix only labels with identical neighbours. Conversely any
matrix within those classes acts on the used span and extends by zero
on its orthogonal complement. It commutes with all column projections,
so both it and its adjoint preserve every column. Thus `left_eq` gives
the full [twin algebra](physics-rectangle.md) even before rectangularity
is known. Apply this argument on both sides. The existing rectangularity
theorem now applies, and for rectangles the two Gram tests say precisely
that distinct blocks have orthogonal local spans. Unused labels impose
no cross-block constraints.

## Detector tests

[ObliqueApplications.lean](../../TDCSG/Physics/ObliqueApplications.lean)
shows that the [three disk inputs](physics-holography.md) at $r>1$
fail for every independent choice of both local alphabets. In contrast,
a complete two-by-two rectangle always passes. On the two endpoints
take $u_0=e_0$, $u_1=t e_0+e_1$ and the standard orthonormal right
alphabet. The vectors stay independent for all complex $t$.
`endpoints_iff` gives complementary recovery exactly at $t=0$, and
`arbitrarily_small_overlap` checks the small perturbation obstruction.
Normalizing $u_1$ preserves the span and gives overlap magnitude
$|t|/\sqrt{1+|t|^2}$.

## A sharp two-edge error bound (written proof)

Let $p,q$ be unit left vectors and $e,f$ orthonormal right vectors.
On the span of $p\otimes e,q\otimes f$, target the projector $D$ onto
the first product. For each left operator $T$, take the larger operator
norm error of $T\otimes I$ and $T^*\otimes I$ against $D$ on this span,
including leakage into the ambient space. Call this error $\delta$.
Then the minimum over $T$ is $|\langle p,q\rangle|/2$.

Indeed $\|p-Tp\|,\|T^*q\|\le\delta$, so
$|\langle p,q\rangle|\le\|p-Tp\|+\|T^*q\|\le2\delta$.
For equality take $T=(I+P_p-P_q)/2$ with $P_p,P_q$ the orthogonal
line projectors. This self-adjoint effect has errors $-P_qp/2$ and
$P_pq/2$ on the two left vectors. Their products with $e,f$ are
orthogonal and have equal norm, giving the bound on every unit input.
This measures simultaneous action and adjoint errors for one observable.
A uniform stability theorem for the whole algebra and dependent
alphabets remain open here.
