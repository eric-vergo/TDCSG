# Complementary reconstruction for paired records

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The [paired disk detectors](physics-holography.md) motivate a finite
operator question. Fix a finite logical alphabet and a jointly injective
pair of finite readouts $x\mapsto (Ax,Bx)$. The basis is identified with
the occupied pairs $S$, and $V$ sends each pair to its product basis
vector. We take the first tensor factor to be $A$. This just exchanges
the display order in the [original record definition](../../TDCSG/Physics/Holography.lean).
In [Rectangle.lean](../../TDCSG/Physics/Rectangle.lean),
`equivEdge` does the basis identification and `encode_isometry` checks $V^*V=I$.

## The algebras and their commutants

An operator $O$ is strongly reconstructible on $A$ if an operator $U$
satisfies $(U\otimes I)V=VO$ and $(U^*\otimes I)V=VO^*$.
The first equality fixes each logical entry to
$O_{(a,b),(c,d)}=\delta_{bd}U_{ac}$. If $d$ neighbours $c$ and fails to
neighbour $a$, the ambient entry $U_{ac}$ would leak into an unoccupied
pair. The adjoint equation excludes the opposite mismatch. Thus $U_{ac}$
can be nonzero only for twin rows, those with the same neighbour set.
Within each class of used twin rows the entire matrix is free and acts
identically at every common neighbour. Zero entries at unused labels
suffice for this extension. This is `strongLeft_iff`, and the same
argument applies after exchanging the banks in `strongRight_iff`.

Commutation with each first-label projector forces a logical matrix
to preserve the first label. Commutation with a matrix unit linking twin
rows equates their operators on the common neighbours. These conditions
suffice because the two possible orders of applying a first-side matrix
entry and a neighbour matrix entry give the same scalar product. In
`mem_commutant_left_iff`, the commutant therefore has an independent full
matrix on the common neighbours of each twin class, with identity on
the rows of that class.

When two second labels share a first label but have different first-side
neighbour sets, such a commutant can mix the second labels in that row's
twin class. A second-side operator cannot realize the nonzero entry
because its own twin rule forbids the mixing. Conversely, when every
three corners force the fourth, two first labels with a shared neighbour
have identical neighbour sets. Every connected component is then a
complete product $A_k\times B_k$. On the component, the two algebras
are $\operatorname{End}(\mathbb C^{A_k})\otimes I$ and
$I\otimes\operatorname{End}(\mathbb C^{B_k})$. They are mutual commutants,
with one central summand per component. See `rectangular_iff_connected`
and `mutual_commutants_iff`.

For general support the two algebras still commute. Their overlap,
which is also the intersection of their centers, is precisely the
diagonal functions constant on support components. A common observable
is diagonal because it preserves both labels. Each local diagonal is
constant on edges sharing its label, so simultaneous locality forces
constancy along a path. This is `mem_both_iff` and
`mem_both_centers_iff`.

## Detectors, cuts and compression

With $r>1$, the inputs $-r,0,r$ give $(1,0),(1,1),(0,1)$. The
neighbour sets on each side are different and the graph is connected.
Both algebras have just the diagonal functions of their own bit. The
commutant of the left algebra includes arbitrary operators on the two
inputs with left bit $1$. The right algebra cannot supply all of them.
Each adjacent two-input promise gives one complete rectangle. The
two endpoints give separate singleton rectangles and only a shared
diagonal observable algebra. Their coherence remains accessible with
joint access. Co-location of the detector positions changes the
integrated cut observable without changing these algebras.
[Lean applications](../../TDCSG/Physics/RectangleApplications.lean) ·
[Placed cut](physics-holography.md#a-placed-tensor-measurement)

For every ambient $U$, `compress_left` gives
$V^*(U\otimes I)V$ the same entry formula. Thus the two operators have
equal expectations for all states on the code. For the three disk
inputs, take $U=|0\rangle\langle1|$ at the left detector. Its compression
maps the middle input to the right input. It also sends the left input
to the unoccupied pair $(0,0)$ before compression. The surviving matrix
unit is not strongly reconstructible by any operator on the left
detector, as `detectors_compressed_single_not_left` shows. The difference
is whether a local operator and its adjoint preserve the image of $V$.

## Shared indices and Taylor records

The [shared index cut](../../TDCSG/Tensor/Shared.lean) separates left-only
indices, crossing indices and right-only indices. Their assignments
index respectively the row choices inside a block, the block label and
the column choices inside a block. `mem_left_blocks_iff` explicitly
identifies the left algebra with one full internal matrix per crossing
assignment. Each such matrix is replicated at every right internal
assignment. The right algebra exchanges these roles. Relative
coherences between distinct crossing assignments require joint access.

For the [order-ten Taylor tensor](tensor-taylor.md), the roles of the
indices are played by the strict motion components of the sample. On
the earlier core, the degree cutoff $D$ gives $11^{\lfloor D/h\rfloor}$
choices on a component of return order $h$. Transport and zero padding
are injective local relabellings, so they preserve the support blocks
and the algebra result. A component restricted to one side gives that
side a full internal matrix factor. A split component contributes its
free record to the shared center. If $D<h$, the sole free record
contributes a scalar factor. For a two-mark cut in a single component,
both internal spaces are one-dimensional. The center has
$11^{\lfloor D/h\rfloor}$ symbols. Two marks in different components
instead give two internal matrix spaces and scalar center.
The Lean applications are `shared_rectangular` and `taylor_rectangular`,
with the same earlier-core hypothesis as `Taylor.blocks`.

## Entropy of the record cut

The following are finite-dimensional consequences of the support
description, written here as ordinary proofs. Let $\rho$ be any density
operator on a rectangular code and let $p_k$ be its weight in block $k$.
Terms between different blocks vanish after either partial trace because
their complementary supports are disjoint. Within a block, taking the
usual partial trace and normalizing yields $\rho_A^k$ or $\rho_B^k$
when $p_k>0$. Hence
$\rho_A=\bigoplus_k p_k\rho_A^k$. Listing its eigenvalues blockwise gives
the von Neumann and Rényi-2 entropies, with one fixed base for the logs,

$$
S(\rho_A)=H(p)+\sum_{k:p_k>0}p_k S(\rho_A^k),\qquad
S_2(\rho_A)=-\log\sum_{k:p_k>0}p_k^2
                 \operatorname{tr}\bigl((\rho_A^k)^2\bigr).
$$

The corresponding identities hold for $B$. For a pure total input,
each normalized block is pure on $A_k\times B_k$, so the two internal
entropies in that block agree. For the equal positive amplitude state
on every occupied pair, each normalized block is a product of uniform
vectors. Then $p_k=|A_k||B_k|/|S|$. In shared and Taylor records all
blocks have the same size, giving entropy $\log|K|$ where $K$ is the
set of crossing assignments. That is also the log Schmidt rank. This
identity uses the uniform state and equal block sizes.

For the general $0/1$ incidence matrix $M$, flat nonzero Schmidt weights
are equivalent to $MM^*M=cM$ for a scalar $c>0$ when $M\ne0$, by singular
value decomposition. On a missing corner, the three occupied corners
supply a positive term in the corresponding entry of $MM^*M$. Thus
flatness requires rectangular support. On a complete rectangle of
size $m\times n$, the product is $mnM$ on that rectangle. Therefore
flatness also requires equal block areas, while complementary
reconstruction alone permits unequal areas. In the three-detector-input
example the normalized nonzero eigenvalues are
$(3+\sqrt5)/6$ and $(3-\sqrt5)/6$. The order-two purity is $7/9$
whereas the Schmidt rank is two.

These exact tests are for a finite record made of orthogonal labels.
They give a state-dependent entropy decomposition for a fixed cut.
A boundary ordering derived from disk transports and a quantitative
stability theorem under approximate labels remain separate problems.
