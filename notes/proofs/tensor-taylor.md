# What a Taylor record reveals about order-ten returns

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Two marked registers suffice to distinguish the four possible orders of
the strict return slopes, provided the marks belong to the same orbit.
The [Lean proof](../../TDCSG/Tensor/Taylor.lean) also gives the rank of
every cut of a finite sample. Its namespace is `TDCSG.Tensor.Taylor`.
[Independent review](referee-report-taylor-separation.md)

## Which data go into the tensor?

Take the two order-ten disks with centres $-1,1$ and radius $r$. Sample
positions $z_i$ in the [earlier cores](walls-golden-isotropy.md)
$E_r=\bigcup_{U_{10}\le s<r} K_s$. Repeated positions are allowed. A
component is an equivalence class of marks connected by strict
[affine motions](../../TDCSG/Continuation/GermMotion.lean). Paths may
visit unmarked points. At $r=U_{10}$ the earlier cores are empty, so
this argument gives no assertion about nonempty samples there.

In each degree $j=1,\ldots,D$ choose a coefficient from
$L=\{0\}\cup\{v\in\mathbb C:v^{10}=1\}$. Each distinct list has its own
orthogonal basis vector. Even lists that differ by an overall phase are
distinct labels here. For **every** strict motion $i\to k$ of slope $u$
require
$$
a_{k,j}=a_{i,j}u^{-j}.
$$
The inverse comes from pulling back by the inverse affine map. This is
the [germ coefficient rule](../../TDCSG/Continuation/GermTaylor.lean).
The tensor has coefficient one on compatible assignments and zero
elsewhere. In particular the all-zero assignment has amplitude one.

## How many choices survive a loop?

The [six exceptional orbits](../../TDCSG/Walls/GoldenIsotropyGerm.lean)
have orders $10,2,2,2,5,5$. Elsewhere the order is one. For each sampled
component $C$, `period_class` and `loop_order_iff` identify a single
$h_C$ such that the strict return slopes at every mark are **all**
$h_C$th roots of unity. A primitive return forces every coefficient
with $h_C\nmid j$ to vanish. Conversely every list supported on multiples
of $h_C$ is fixed by all returns (`fixed_iff`).

Choose a base mark and a path from it to each other mark of $C$. A base
list fixed by all returns extends uniquely by transport. Indeed following
one path and reversing another gives a loop, so the two paths give the
same list (`move_pad_eq`). This also checks arrows between nonbase marks
by comparing the chosen path with a path extended by the arrow.

Thus there are $11^{\lfloor D/h_C\rfloor}$ choices independently on each
component. The local map `encode` inserts zero slots and transports the
list. It is injective since the reverse motion undoes transport. The
theorem `compatible_iff` proves that these maps give the entire support in
the original record bases.

## Cut ranks and a two-register decoder

In the matrix with rows on $A$ and columns on its complement, each
assignment to the split components gives a rectangle of ones. Choices
internal to $A$ index its rows and choices internal to the other side
index its columns. Different rectangles have disjoint rows and columns,
and all other entries vanish (`blocks`). Hence `rank_tensor` gives
$$
R(A)=11^{N(A)},\qquad
N(A)=\sum_{C\text{ meeting both sides}}\lfloor D/h_C\rfloor.
$$

At $D=10$ the result for two registers (`rank_pair`) reads as follows.

| Relation | Rank across the two registers |
| --- | ---: |
| Different components | $1$ |
| Same component, $h_C=1$ | $11^{10}$ |
| Same component, $h_C=2$ | $11^5$ |
| Same component, $h_C=5$ | $11^2$ |
| Same component, $h_C=10$ | $11$ |

For $R>1$, divide ten by $\log_{11}R$ to read the order. At $R=1$,
`decode_pair` returns zero using natural division by zero. The ranks
cannot separate different return orders on a component represented only
once in the sample. They also lose the selected path slopes.

At $D<10$, every degree in an order-ten component is forced to zero.
That component contributes a factor of one across every cut. A sample
confined to one such component has the same collection of cut ranks as
a sample with the same number of mutually disconnected marks.
Thus $D=10$ is the smallest cutoff at which these ranks distinguish
connected from disconnected marks for every return order.

With the [binary logarithm and line measure](../../TDCSG/Tensor/Cut.lean)
of the continuation tensor, `cutValue_tensor` gives
$$
H_{\rm cut}=(\log_2 11)\sum_C
   \lfloor D/h_C\rfloor\,\Delta(\{z_i:i\in C\}),
$$
where $\Delta$ is half the integral of directional width over $[0,\pi]$,
the half-perimeter of the convex hull. Co-located registers can have
large cut rank and zero integrated value.

## Consequence for entropy

The following is a matrix argument beyond the Lean rank and integral
statements. Every occupied rectangle has the same size $a\times b$,
since the internal assignments are independent of the crossing labels.
Its unique nonzero singular value is $\sqrt{ab}$. The rectangles occupy
disjoint rows and columns. Normalizing the tensor by $\sqrt{R(A)ab}$
therefore gives $R(A)$ equal squared Schmidt coefficients $1/R(A)$ and
entropy $N(A)\log 11$ in the selected log base. For regional recovery,
each side can read a split component's free labels. Tracing out the
registers on either side removes off-diagonal terms between distinct
values of those labels. [Regional observables](physics-holography.md)
