# Independent review of the six-edge group table test

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [group table result](physics-tetrahedron.md) passes review.
The joint spectrum of the three resampling operators agrees for the
two groups of order four, while their six-edge correlations are two
and four. Six edges and four vertices are both necessary in the stated
model. Requiring distinct microscopic states preserves both lower bounds
but allows other separating shapes with six edges.

## What the measurements retain

The [matrix theorem](../../TDCSG/Physics/Tetrahedron.lean) uses an
arbitrary finite group and a nonempty replica set. Write the group
multiplicatively. Starting at $(r,c)$, opposite symbol equalities give
$t=sr^{-1}c=rs^{-1}c$. Thus $d=sr^{-1}$ satisfies $d=d^{-1}$ and
determines $(s,t)=(dr,dc)$. On the six permutations of three letters
I enumerated all $6^4$ row and column choices. The 144 successes give
$144/36=4$, including the identity. Replacing $sr^{-1}$ by $r^{-1}s$
in the formula for $t$ fails on 72 successes.

For group order $n$ and replication $h$ the raw count has a factor
$n^2h^4$ multiplying the number of roots. Four independent replicas
remain even when all cells coincide. The entry weights and normalization
cancel that factor exactly. With $n=4$ the constant cells contribute 16
and each genuine rectangle contributes four assignments. The 4 and 12
rectangles give 32 and 64 before replication.

Any two labels specify one cell. Hence distinct projections multiply
to the projection onto constants, and each has rank $n$. Subtract
the constant projection from each. The three differences are pairwise
orthogonal projections of rank $n-1$, leaving a common nullspace
for the original three of dimension $n^2h-3n+2$. This proves the
simultaneous unitary equivalence for fixed $n,h$, including the words
and common mixtures. Sharing indices in the state basis calls for
extra data. A unitary preserving the trilinear form in the note must
preserve multiplication of functions, hence the primitive idempotents.
These are precisely the singleton indicators. The scalar obstructs a
permutation, with phases already excluded by the form.

[Cameron's partition description](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/encyc/latinsq/p/)
and [Kwan and Sudakov's definition of an intercalate](https://people.math.ethz.ch/~sudakovb/random-latin-squares.pdf)
give the incidence interpretation. For a single equal mixture on
unreplicated cells, multiplying by 12 gives $3I+B$, with $B$ the
adjacency matrix of the Latin square graph. Its off-diagonal entries
are one for a shared label and zero otherwise. See
[Bailey, Cameron, Praeger and Schneider, §2.2](https://arxiv.org/pdf/2007.10726#page=11)
for the two order-four graphs and their complements. Enumerating all
four-element subsets gives 16 and 24 cliques, including the twelve
whole rows, columns and symbol classes on each side.

## Sharpness and mixing

After extracting the common replica and entry factors, two different
labels on parallel edges force equality of the endpoint cells. A loop
then costs nothing. For two neighbours, two different incident labels
determine one cell and a repeated label gives $n$ choices conditional
on neighbour agreement. Applying these reductions until none remains
leaves only a simple graph of minimum degree at least three or an empty
graph. At six edges the only possible nonempty remainder is $K_4$.
A repeated colour at a vertex of $K_4$ allows the equality to be routed
through the other endpoint of the same colour, creating a parallel
edge. This reduces the edge count. All proper colourings differ by
permutations of vertices.

I enumerated the $16^4$ assignments on each side without fixing an
origin. For each of the six pairs I allowed absence or any label shared
by that pair. Accumulating counts over their Cartesian product recovered
all 4,096 graphs. Exactly six had a gap, all with 32 and 64 assignments.
The totals over complete colourings were 41,856 and 42,048. The
equal-mixture gap is $192/(16\cdot3^6)=4/243$. More generally, any
term with a uniform edge reduces to a smaller graph. Each surviving
matching of the three buttons to three labels contributes twice the
product of the three squared coefficients. I checked this against direct
rational sums using rows in the order row, column, symbol, uniform.
The rows $(1,2,1,1),(2,0,1,2),(1,1,2,1)$ divided by five give gap
$146/15625$. The rows $(3,0,0,1),(2,0,0,2),(0,1,3,0)$ divided by four
give zero, as the first two buttons require the same colour.

For **injective** assignments, inclusion-exclusion identifies microscopic
vertices before extracting replica factors. The quotients cannot gain
edges or vertices. Uniqueness at six edges needs care. In
[plate 20](../figures/physics/20-tetrahedron.svg) replace just the row
edge $xy$ by $vy$ for a new vertex $v$. Take $h=1$ and require five
distinct states. Choose $y,z$ distinct with the same symbol in
$16\cdot3=48$ ways. The row of $z$ and column of $y$ fix $w$, and the
column of $z$ and symbol of $w$ fix $x$. These four cells are distinct.
There are three choices of $v$ in the row of $y$ other than $y$,
except that $x$ is also forbidden when it lies in that row. Those
exceptions are precisely the 16 and 48 nonconstant ordered rectangles.
The injective counts are $144-16=128$ and $144-48=96$, confirmed by
enumeration. For unrestricted assignments summing out the leaf instead
gives a tie.

## Realizations and larger groups

I recomputed the four discrete logarithm tables and enumerated all
units modulo 510510. Each quotient map has 16 fibres of size 5,760.
The three marked bases $2,11,17$ have twelfth power one modulo
$3\cdot5\cdot7\cdot13$. Uniform averaging over a product of two
subgroups follows from the constant multiplicity of the product map.
At any nonunit stride either a retained prime forces full averaging or
the active kernels absorb all marked coordinates. This verifies the
product rule with arbitrary unit lifts. Restricting the menu matters.
The unit 170171 is one at every prime factor except three, where it is
two. Its translation times the row projection has traces four and zero.

The [disk theorem](../../TDCSG/Physics/TetrahedronDisk.lean) conjugates a
cyclic shift through a fibre chart. One power modulo $nh$ reaches any
given state of the fibre. The [compiler](../../TDCSG/Physics/SpinMaskCompiler.lean)
works for an arbitrary permutation of the nonzero labels on a single
contact. Its spare extension preserves that set. Iterating the same
signed word therefore preserves the spinor in the transported frame
at every power. A contact with the required strict exits exists for
$1<R<2$ and right order at least two. The left order is $n^2h+1$.
The result presupposes registration, random choice of the power and
classical label access. It supplies neither autonomous stride dynamics
nor a coherent procedure to erase a power register.

For the abelian extension the two variable vertices force the same
displacement at all three ports. A sum gate adds those displacements.
An internal vertex of a monochromatic tree fixes exactly one port and
therefore contributes $n$ free cells. This gives $n^{2+J}|A[k]|$
including the free anchor. The differences of consecutive logarithms
for $k=p^j$ count cyclic factors of order at least $p^j$. For the
lower bound, every relation row has norm at most two. At positive
rational rank $r$ a nonzero maximal minor smaller in modulus than $p$
is invertible over both residue rings. After solving the pivot equations
all remaining constraints vanish by the larger minors. At rank zero
all variables are free. This proves the claimed logarithmic worst-case
order for the largest test. An exact minimum for $C_9$ versus $C_3^2$
remains a separate problem.

## Verification and replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/physics/Tetrahedron.lean --check
caffeinate -i lake env lean --run scripts/plates/TetrahedronPlate.lean --check
~~~

The library and all 23 example modules built in 11,850 jobs. Twenty
existing unused-tactic warnings came from the eightfold and twelvefold
critical-radius modules. All 4,654 self-tests passed. The engine checked
16 animations with no errors and no labels closer than three pixels.
The [counting script](../../scripts/physics/Tetrahedron.lean) and
[plate generator](../../scripts/plates/TetrahedronPlate.lean) passed. I
regenerated the SVG in a separate directory, compared it byte for byte
and inspected an offline render. Both files had SHA-256
`519209590bda301376fb47b93cb738f22045ce3625e73f0e9c0efd783e216d7d`.

Fresh clients compiled through `TDCSG`, `TDCSG.Physics` and both new
module imports. They exercised word traces, the two groups of order
four and the odd cyclic group of order nine. The disk clients also
instantiated the noncommutative result on permutations of three letters
and applied the power theorem on a contact of orders 17 and 3 at radius
$3/2$.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with the [root kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) :=
    [`TDCSG.Physics.Tetrahedron, `TDCSG.Physics.TetrahedronDisk].contains m
~~~

All 53 public roots passed `#check` and `#print axioms`. These comprised
26 theorems, 22 definitions, one inductive type, three constructors and
one recursor. Lean 4.36.0's default kernel accepted the 87,354,334-byte
export from an empty environment. I matched every root by name and
kind. The closure contained 12,819 theorems, 4,898 definitions, 609
inductive types, 684 constructors, 611 recursors and two opaque
constants. The only axioms were `propext`, `Classical.choice` and
`Quot.sound`. The two modules and scripts contain no proof placeholders,
native decision shortcuts or new axioms.

I checked 490 local links and anchors in the two articles, review,
figure guide and role index. All eleven role files parsed with their
expected names. The portable goal matched byte for byte.

The formal results cover the projection identities, word traces,
six-entry formula, separation, obstruction to relabelling and signed
implementation. The joint eigenspace calculation, minimality, mixing
law, arithmetic construction and larger-group estimates have written
proofs. The finite counts are independent computational checks.
