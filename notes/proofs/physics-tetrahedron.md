# A six-edge test for a hidden group table

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Three randomizations preserve respectively a row, a column and a symbol.
Even the joint spectrum of **all words** in them cannot tell a cyclic
table of order four from the Klein four table. Multiplying six entries
with four shared indices gives **two and four**. No graph with fewer edges
works. The same test works if the apparatus supplies only the equal
mixture of all three randomizations, with a smaller gap.

[Finite group theorem](../../TDCSG/Physics/Tetrahedron.lean) ·
[Signed disk words](../../TDCSG/Physics/TetrahedronDisk.lean) ·
[Replay](../../scripts/physics/Tetrahedron.lean) ·
[Plate generator](../../scripts/plates/TetrahedronPlate.lean)

![Cyclic and Klein four tables, with the opposing pairs of edges in a tetrahedron.](../figures/physics/20-tetrahedron.svg)

## Two kinds of observation

Let $A$ be any finite group, in additive notation even when the operation
is noncommutative. Choose a nonempty finite replica set $H$. Put
$n=|A|$, $h=|H|$, $m=n^2h$ and $X=A\times A\times H$. On $(r,c,u)$
the three labels are
$$
 R=r,\qquad C=c,\qquad D=-r+c .
$$
Write $P_i(x,y)=[i(x)=i(y)]/(nh)$ for $i=R,C,D$ and $U(x,y)=1/m$.
Entries are transition probabilities from the row state to the column
state. We know which matrix we use. In the spectral experiment the
basis is unknown up to a single unitary. In the graph experiment the
same microscopic state can be used at several ports. Its name may be
unknown up to a **common permutation**.

**Word theorem.** Each $P_i$ is a symmetric stochastic projection.
Two different labels specify a cell uniquely, with $h$ replicas. Thus
$P_iP_j=U$ for $i\ne j$ and $P_iU=U$. Empty, nonempty monochromatic
and mixed words have traces $m,n,1$. For the joint spectrum split off
the constants. The three spaces of centered functions of one label
are orthogonal by the product rule. Each has dimension $n-1$ and is
killed by the other two projections. Their joint orthogonal complement
inside the centered functions is killed by all three. Thus the eigenvalue
triples $111$, $100,010,001$ and $000$ have multiplicities $1$,
$n-1$ each and $m-3n+2$. Matching orthonormal bases gives one unitary
for the whole menu, hence also for all words at once.

**Four shared indices.** Use ordered assignments with repetitions. Put
$$
 T(P)=m^2\sum_{x,y,z,w\in X}
 P_R(x,y)P_R(z,w)P_C(x,z)P_C(y,w)P_D(x,w)P_D(y,z).
$$
Then
$$
 T(P)=|\{d\in A:d=-d\}|.
$$
Indeed the first four edges force cells
$(r,c),(r,t),(s,c),(s,t)$. Put $d=s-r$. The last two conditions say
$t=d+c$ and $t=(-d)+c$ respectively. For each $d=-d$ and $(r,c)$
take $s=d+r$ and $t=d+c$. There are $n^2$ choices of the anchor
and $h^4$ independent lifts, even at $d=0$. The remaining factor
$m^2/(nh)^6$ cancels both. This argument keeps the order of operations
throughout.

For $C_4$ only $0,2$ survive. For $C_2^2$ every element survives.
A simultaneous relabelling preserves the scalar by changing the four
summation variables. Hence no such relabelling exists. Every unknown
unitary preserving the additional trilinear operation
$\sum x_i y_i\overline{z_i}$ preserves coordinatewise multiplication,
by nondegeneracy of the inner product. It permutes the minimal nonzero
idempotents, exactly the coordinate vectors. Sharing a classical label
has supplied information absent from the word traces.

In a Latin square the nonconstant configurations are the familiar
**intercalates**, two-by-two subsquares with equal opposite symbols.
See [Cameron on orthogonal partitions](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/encyc/latinsq/p/)
and [Kwan and Sudakov on intercalates](https://people.math.ethz.ch/~sudakovb/random-latin-squares.pdf).
Each intercalate accounts for four ordered assignments. Here the numbers
are $(32-16)/4=4$ and $(64-16)/4=12$. The group law made the count
explicit. The word theorem and the next reduction use just the Latin
property.

## Exactly which small graphs work?

A graph specifies one of the three matrix entries per edge, multiplied
and summed over all microscopic vertex labels. This is a coloured version
of a [weighted graph homomorphism count](https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf#page=88).
Fix the same $n,h$ on both sides. Remove the common factor
$h^{|V|}(nh)^{-|E|}$ first. The remaining sum counts valid assignments
of cells. This order matters when a pair of vertices is identified.

* Delete loops and duplicate edges. Two different colours on one pair
  force equal cells, so merge the vertices.
* Remove isolated vertices with factor $n^2$ and leaves with factor $n$.
* At degree two, two different labels determine exactly one cell.
  Delete the vertex and both edges. Two identical labels give $n$
  choices just when the neighbours agree in that label. Replace the
  two edges by one of their colour and multiply by $n$.

These operations never increase either size. A nonempty remaining
simple graph of minimum degree three requires at least four vertices
and six edges. With just six edges, after ignoring isolates it must be
$K_4$. If two edges at one vertex have the same colour, replace one
by the edge of that colour between the two other endpoints. The equality
predicate is unchanged by transitivity. This creates parallel edges
and the reductions now give a tie. In a proper colouring the three
colours form three perfect matchings, in one of six orders. A permutation
of the four vertices induces any permutation of the matchings, as the
permutations fixing the first vertex already suffice. All six therefore
give the same gap. In particular a proper tetrahedron is the unique
minimal shape up to isolates and naming. The lower bounds also hold
for injective assignments by inclusion-exclusion over equal microscopic
indices **before** passing to the cells.

**Mixing the controls.** Suppose the three buttons actually apply
$Q_i=b_iU+\sum_j a_{ij}P_j$, with common nonnegative coefficients in
the two experiments and each row of coefficients summing to one.
The spectra still agree. The difference $T(Q)_{\rm Klein}-T(Q)_{\rm cyclic}$
is exactly
$$
 2\sum_{\pi\in S_3}\prod_{i=1}^3 a_{i,\pi(i)}^2.
$$
Expand independently on the six edges. A uniform edge is a scalar
times a deleted edge. Only the six proper colourings remain and each
uses its coefficient twice. Thus a gap survives precisely when the
positive coefficients admit a matching of buttons to colours. In
particular uniform replacement with probability $\epsilon$ per edge
multiplies the gap by $(1-\epsilon)^6$. If only
$Q=(P_R+P_C+P_D)/3$ is available, use that **same** matrix on all
six edges. The gap is $12/3^6=4/243$. The replay sums the complete
colourings to $41{,}856$ and $42{,}048$ before dividing by $16\cdot3^6$.
This is an exact statement about the specified mixtures. It does
not give a noise bound for arbitrary biased estimates of entries.

## Two realizations and their costs

**Stochastic strides.** Use the [stride extension model](holonomy-stable-stride.md)
at the squarefree level $N=510510=2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17$.
The microscopic states are the $92{,}160$ units. On factors $3,5,7,13$
use the exponents $(a,b,c,d)$ to the bases $2,2,3,2$, of orders
$2,4,6,12$. The two maps onto $A^2$ are
$$
 (b,d\bmod4),\qquad ((a,b\bmod2),(c\bmod2,d\bmod2)).
$$
They are surjective homomorphisms. Each cell has $h=5760$ lifts.
Pull the three label kernels back to subgroups of the full unit group,
indexed respectively by the marked primes $2,11,17$.

Unit strides act by their true multiplication permutations. A stride
divisible by any of $3,5,7,13$ acts by $U$. Otherwise for a nonunit
translate by its four retained residues, lifting with ones at the
marked coordinates, and average over the product of the kernels for
the marked primes dividing the stride. The rule is independent of the
lift because each kernel contains all three marked factors. Products
of uniform subgroup averages average uniformly over the product
subgroup, by constant fibre size. Translations commute with these
averages, supports combine by union, and $U$ is absorbing. This proves
the monoid law including zero.

Observe **only** the three twelfth powers of the marked strides.
All retained translations disappear since their orders divide twelve.
These are the three $P_i$. Extra measurements of unit translations
can change the answer. For example, the unit with retained exponents
$(1,0,0,0)$ fixes the cyclic row label and changes the Klein row
label. Its product with $P_R$ has trace four versus zero. The
[one-flag construction](physics-pulse.md) motivates indexing by
strides. The extension at nonunits and the menu restriction are
experimental choices.

**Signed words.** A second experiment uses actual disk powers and a
chosen registration. With centres at $-1,1$, take $1<R<2$, left order
$m+1$ and right order $M\ge2$. The [contact compiler](physics-spin-mask.md)
gives $m$ working sites and two spares, with one strict contact and
the two strict exits required by its commutator. For the stride-sized
example the left order is $92{,}161$, distinct from the stride modulus.
A bijection from $X$ to the nonzero left labels can be chosen once
on a common contact. For each colour enumerate each fibre cyclically
by $\mathbb Z/(nh)$. Compile its simultaneous successor permutation.
At every integer power $j\ge0$ the signed word advances each working
state by $j$ with the spinor unchanged in the transported frame. This
includes the wrap. Choosing $j$ uniformly from $0,\ldots,nh-1$ gives
the desired row of $P_i$.

The two experiments realize the same finite kernels. The compiler
does not implement the whole arithmetic semigroup autonomously.
Power selection, reading the final label, reusing labels and
contracting entries are external. Coherently clearing a power register
would require additional apparatus. An equality of class supports
alone gives no control of arbitrary independent preparation phases.
The result counts edges of a specified tensor contraction, with no
claim of optimal sampling cost, clearance or word length.

## Beyond order four

Here is a written extension for finite abelian groups. Use a vertex
with three ports $R,C,D$ subject to $R+D=C$. Edges copy the same
named port. To detect $k$-torsion, take an addition chain from one to
$k$. Make one anchor $(R_0,C_0,D_0)$ and for each variable $u$ use
$(R_u,C_u,D_0)$ and $(R_0,C_u,D_u)$. Their common displacement
$R_u-R_0=C_u-C_0=D_u-D_0$ represents $u$. A gate $w=u+v$ uses the
vertex $(R_u,C_w,D_v)$. Identify the last column with $C_0$.

Connect all occurrences of each named port by a monochromatic tree,
using them as leaves and introducing trivalent internal vertices.
Singletons need no edge. Each new internal vertex has one fixed port
and contributes $n$ choices. With $J$ new vertices the quotient count
is $n^{2+J}|A[k]|$, since the anchor and the input determine every
gate. Binary doubling and addition use at most $2\lfloor\log_2 k\rfloor$
gates. The number of edges and vertices is therefore $O(\log k)$.
For primes $p\mid n$ and $1\le j\le v_p(n)$, successive differences of
$\log_p|A[p^j]|$ give the numbers of cyclic $p$-factors of order at
least $p^j$, by the finite abelian group decomposition.

The largest required graph has logarithmic size in the worst case.
Compare $C_{p^2}$ and $C_p^2$. Each edge gives one integral equation
on row and column variables of Euclidean coefficient norm at most two.
At rational rank $r$ a nonzero maximal minor has modulus at most $2^r$
by Hadamard. If $2^{|E|}<p$, that minor is a unit modulo both $p$ and
$p^2$. Pivoting on it solves $r$ variables uniquely. All remaining
equations follow because the larger minors vanish over the integers.
Thus both counts are $n^{2|V|-r}$, also at rank zero. The chain for
$k=p$ separates the two. The same lower bound applies to any collection
of graphs below that edge threshold.

For $C_9$ versus $C_3^2$ the tetrahedron ties at one.
The [hexagon](physics-hexagon-tensor.md) gives a ten-entry separation
in Lean, with a written proof of minimality.

**Next tests.** Determine how the gap behaves under an
unknown change of the mixing coefficients between the two tables.
For the disk implementation compare uniform sampling of powers with
a coherent register whose power label is retained.

## Verification

Lean proves the entry formula for the contraction, the product rule,
all word traces, separation and failure of relabelling, and the
single-word implementation on a contact. Use
`TDCSG.Physics.Tetrahedron` for the matrix results and
`TDCSG.Physics.TetrahedronDisk` for the signed realization.
The simultaneous eigenspace decomposition, graph minimality, mixing
formula, stride construction and addition chains above are written
proofs. The replay counts the fibres, rectangles and all $4^6$ simple
graphs on four labelled vertices. It translates the first cell to
zero and restores its 16 choices. All $3{,}367$ graphs missing an
edge tie, as do 723 of the complete colourings.

```sh
lake build TDCSG.Physics.TetrahedronDisk
lake env lean --run scripts/physics/Tetrahedron.lean --check
lake env lean --run scripts/plates/TetrahedronPlate.lean --check
```
