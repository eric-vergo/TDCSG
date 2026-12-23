# Cut tensors on finite orbit windows

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

## The tensor and its cut

Fix an order $n$, an equal radius $r$, and one seed $p$. A window is a
finite set $S$ of distinct points of the orbit of $p$ under the two disk
rotations. Let $f=\mathrm{permA}(n,r)$ be the actual left generator. At
each point of $S$ use the four basis vectors labelled by a pair of bits
(incoming, outgoing). The coefficient of a basis assignment is one if the
outgoing bit at each $z$ equals the incoming bit at $f(z)$, and zero
otherwise. Take both bits at every point outside $S$ to be zero. Thus an
edge with one endpoint outside $S$ forces the bit at its sole endpoint in
$S$ to zero. The window need not be invariant under either generator.

For a cut, group the point indices on its two sides into the row and column
indices of a complex matrix. The Lean construction `orbitCutTensor` uses
the cut $\operatorname{Re}z\le -1$ versus $-1<\operatorname{Re}z$.
The two ports at a point are separate. A point can receive one bit and
send another, and distinct directed edges have independent bits even when
they share a point. Permutation injectivity ensures that every incoming
port has exactly one matching outgoing port.
[Permutation wires](../TDCSG/ForMathlib/PermutationWires.lean) ·
[Orbit windows](../TDCSG/CriticalRadius/OrbitTensor.lean)

## The rank criterion in Lean

For a finite window, let $c$ be the number of directed edges with both
endpoints in the window and on opposite sides of the cut.
`PermutationWires.rank_tensor_eq` proves that the cut rank is $2^c$,
counting both crossing directions. A row and column give a nonzero entry
exactly when each satisfies its internal and boundary wire equations and
their crossing bits agree. The matrix therefore factors through the
$2^c$ crossing assignments. Extending each such assignment by zero on
all other wires selects an identity submatrix of size $2^c$.
[Exact rank theorem](../TDCSG/ForMathlib/PermutationWires.lean)

For any $k$ distinct left-to-right $f$-edges, take any window containing
all their endpoints. Keep the outgoing port at each chosen source and the
incoming port at its target, with all other ports fixed at zero. These
coordinate projections act at individual points. Their products on the
two sides give the matrix indexed by two assignments of the $k$ chosen
bits, with entry one exactly when the assignments agree. This is the
$2^k$-dimensional identity. A complex linear map on each side can only
decrease the matrix rank, so the full cut matrix has rank at least $2^k$.

An infinite orbit has infinitely many distinct left-to-right sources, by
the orbit crossing theorem. For each $k$ one can use the finite window
consisting of the chosen sources and their targets. Conversely, an orbit
with $m$ points has at most $4^m$ column labels in every window, which
bounds the ranks of the flattenings and of every two-sided linear
restriction. Thus the following are equivalent for every $n,r,p$.

1. The orbit of $p$ is infinite.
2. Its finite windows have unbounded cut ranks over $\mathbb C$.
3. For every $k$, one finite window gives the $2^k$-dimensional
   identity by the specified products of pointwise projections for $k$
   distinct left-to-right sources.
4. The same identities can be obtained by arbitrary two-sided complex
   linear restrictions, with the window and restrictions allowed to
   depend on $k$.

The group is infinite exactly when there exists a single seed $p$ for
which these conditions hold. The seed is chosen before any rank bound,
so the windows always come from one orbit. If the set of infinite-group
radii at order $n$ is nonempty, such a seed exists exactly when
$r\ge r_c(n)$, including at $r=r_c(n)$.
[Orbit crossing theorem](../TDCSG/CriticalRadius/OrbitCrossings.lean) ·
[Rank and critical-radius theorems](../TDCSG/CriticalRadius/OrbitTensor.lean)

## Exponential growth on word balls

Let $S_m$ consist of all points reachable from $p$ by at most $m$ moves,
each applying the left generator $A$ or the right generator $B$. If the
orbit is infinite, then

$$
\operatorname{rank}(\operatorname{orbitCutTensor}(n,r,S_m))
\ge 2^{\lfloor m/(4n)\rfloor}.
$$

Both generators have period dividing $n$. Every right-generator cycle
in an infinite orbit meets the left disk away from the left center.
Otherwise $A$ fixes the whole cycle and $B$ preserves it, giving a finite
orbit. The left cycle of a point in the left disk away from its center
has a left-to-right crossing. Its source and the starting point can
therefore reach each other in at most $2(n-1)$ forward moves each way.

The balls grow strictly because equality of successive balls makes the
smaller one invariant under both generators. For every $d\ge 0$, take
$x\in S_{d+2n}\setminus S_{d+2n-1}$ and a nearby crossing source $z$.
If $z\in S_d$, the return path would put $x$ inside $S_{d+2n-1}$.
The forward path puts both $z$ and $Az$ inside $S_{d+4n}$.
Using $d=0,4n,8n,\ldots$ gives the distinct directed crossing edges
counted in the bound. Consequently the ranks on the word balls alone
are unbounded exactly when the orbit of $p$ is infinite.
[Word-ball rank growth](../TDCSG/CriticalRadius/OrbitRankGrowth.lean)

## Connections with Arithmetic tensor geometry

Each edge with both endpoints in $S$ contributes a shared binary
index, and all boundary ports in $S$ give fixed coordinates. Omitting
the fixed coordinates leaves a product of shared indices grouped by
point. The same tensor is the indicator tensor of a finite abelian code.
The local groups are $(\mathbb Z/2\mathbb Z)^2$, and the code is the
subgroup of assignments satisfying the linear equality and zero
constraints. A loop keeps one binary index at a single point. The
paper's shared-index rank formula gives the same cut rank. For nonempty
$S$ placed at its points in the plane, the paper's Gaussian cut formula
gives a common spectral value equal to the sum of lengths of the directed
edges wholly in $S$. Each crossing
contributes one to the base-two log rank. The expected interval length of
thresholds separating two placed points is their distance times
$\sqrt{2/\pi}$, which cancels the normalizing factor in the formula.
[Shared-index rank formula](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L455) ·
[Gaussian cut formula for abelian codes](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7046)

The paper also gives a conditional bound with two errors. Write the
window tensor as $Y=Z+G+E$, where the entries of $Z$ belong to
$2^{-b}\mathbb Z$, the entries of $G$ belong to $2^q\mathbb Z$, and
$\lVert E\rVert_F\le\epsilon\lVert Y\rVert_F$ in Frobenius norm. Assume
integers $b\ge0$ and $q\ge1$ and $0\le\epsilon<1$. At a nontrivial
cut let $\rho$ be the rank of the flattening of $Y$. The paper
bounds the rank of the flattening of $Z$ below by

```math
\rho(1-\epsilon^2)
  \frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}.
```

One can first delete the labels violating the fixed boundary bits.
This keeps the norm of $Y$, can only reduce the error norm, and
preserves the two entrywise lattice conditions. When the displayed
factor multiplying $\rho$ is positive and uniform across windows,
the bound transfers unbounded cut ranks to the corresponding
flattenings of $Z$. This is an application of the preprint's theorem.
The Lean results here concern the exact complex tensors and exact
linear restrictions.
[Rank under a norm error and a divisible error](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L476)

## Identifying a tensor from a sequence of cuts

Fix the [two summands on four sites](proofs/crossing-power.md). Use
$n$ copies and specify one summand at each copy by a word $w$ of $n$
bits. This construction uses the orbit for the locations. The chosen
coefficients are additional data.

In the [separated placement](proofs/separated-masks.md), the $4n$
sites are distinct points of one fivefold orbit. Among the cuts that
apply one of the two designated oriented partitions to each copy,
varying one shared affine half-plane realizes precisely the words
$1^k0^{n-k}$.
The measured rank for $w$ is $4^{d_H(w,1^k0^{n-k})}$, where $d_H$
counts the positions at which two words disagree. Increasing $k$ by
one multiplies the rank by four if the next bit of $w$ is zero and
divides it by four if that bit is one. The labelled profile recovers
every bit. The two endpoint cuts alone recover only the number of
ones.

For example, $10$ and $01$ have rank four at both endpoints.
At the middle cut the ranks are one and sixteen. Yet among all terms
the largest achievable worst-case rank fraction remains
$4^{-\lceil n/2\rceil}$, just as for the two endpoint cuts. Alternating
bits attain it. This illustrates how the worst-case rank can miss
information carried by the sequence. The statement concerns only
this expansion and these labelled partitions.

## Reversing the two sides locally

Suppose that at each copy the observer may exchange the two sides
of either designated partition. The same affine line still acts on
every copy. For every $m>0$ there is a placement of $4m$ distinct
sites in one fivefold necklace orbit where the attainable partition
words are exactly the $2m$ rows
$$
B(i,j)=[j<i\le j+m], \qquad 0\le i<2m,\quad 0\le j<m.
$$
All rows have strict witnesses. The characterization persists on an
open set of placements. The [geometric construction](proofs/cut-synthesis.md)
uses ordered directions for the two differences per copy. This
placement and the prefix placement above are chosen separately.

Reversing sides transposes a single factor's flattening, preserving
its rank. In this placement a term chosen before the line is known
can guarantee rank $4^{\lfloor(m-1)/2\rfloor}$, and no term can
guarantee more. At four copies this gives rank four out of 256.
The [sharp fraction](proofs/cut-synthesis-rank.md) multiplied by the
number $2^m$ of terms is $1/4$ for even $m$ and $1/2$ for odd $m$.
The profile of labelled ranks determines every bit of the term.
With one reading per row and the labels removed, a term and its
bitwise complement give the same multiset of ranks. Lines outside
the two-partition menu are excluded from this guarantee.

The same rows form a [quantum code dictionary](proofs/pattern-capacity.md).
For any placement the term indexed by $v$ attains rank one on some
admissible line exactly when the word $v$ is realizable. This
[rank test](../scripts/reviews/CutReview.lean) checks the support of the
encoder. Recovery after erasure also depends on its amplitudes.

### A bound for all placements

For arbitrary positions of the $4m$ sites, one term chosen after
seeing the placement still guarantees at least
$4^{\lfloor(m-1)/2\rfloor}$ on every admissible line. A word selects
one partition per group. At most $2m$ such words occur, since they
lie on a walk in which each bit switches twice. Pair successive
switches and choose one switch per pair and one per bit. Such a
choice exists because any $k$ pairs involve at least $k$ bits.
The resulting signs keep the running sum within one of zero.
This yields a term whose mismatch count never drops below
$\lfloor(m-1)/2\rfloor$. The proof implements the two-color
case of [balanced interval coloring](https://doi.org/10.4230/LIPIcs.STACS.2011.531)
by Hall's theorem. [Sharp bounds and controls](proofs/cut-discrepancy.md)

For a particular placement, one can beat this floor precisely
when the realized words fail to cover the Boolean cube by Hamming
balls of radius $\lfloor(m-1)/2\rfloor$. If there are no admissible
cuts, every uniform lower bound holds vacuously. The sharp example
above uses strict physical cuts at every row.

### Identifying a term from labelled ranks

Fix one unknown binary term $w$. Choose all the lines in advance and
retain their individual ranks. The rank $4^{d_H(w,u)}$ at partition
$u$ gives its Hamming distance from $w$. On five copies one orbit
admits two stable placements with ten distinct partitions each. The
least numbers of measurements are **four and five**.

For the cheaper placement the bits $a,b,c,d,\ell$ flip in the order
$a,\ell,d,\ell,b,a,c,b,d,c$. Starting at the empty set, use the other three
queries $\{a,d\},\{b,d\},\{c,d\}$. If two candidates agree, their
coordinate differences satisfy
$$
y_a=y_b=y_c=-y_d,\qquad y_\ell=2y_d .
$$
The only solution with all entries in $\{-1,0,1\}$ is zero.
Three queries would leave only two bits of variation per column
after normalization. Among five columns two must coincide, making
their exchange undetectable. The [proof](proofs/rank-gaps.md)
realizes the four queries by actual lines. For the other placement
the prefix and suffix order needs one read per boundary.

At width $m$, one read per bit suffices on every stable switch table.
For every $k>0$ with $2^k+2k\le m+1$, a placement with all $2m$
rows distinct uses at most $m+1-k$ reads. The proof groups short
intervals under long ones, so a collision would give a signed sum
of increasing weights with each weight larger than the sum of
its predecessors. The sharp saving when intervals overlap is open.
[Construction](../TDCSG/Tensor/RankGapsDesign.lean) ·
[Downstream checks](../scripts/tensor/RankGaps.lean)

Can all five bits still carry quantum information? In a second
four-read placement the rows before flips $1,6$ and $3,8$ form
two complementary pairs. They have no single-bit neighbors among
the four rows. Superpose each pair with equal amplitudes. Every
bit varies, and losing any known bit leaves the qubit recoverable.
The [joint example](proofs/referee-report-rank-code.md) and the
[general dimension bound](proofs/switch-code.md) show that a qubit
is optimal for this five-bit register.

## Further questions

- Relate the cut ranks of word balls to the lengths of crossing edges
  with both endpoints in those balls. Over arbitrary finite crossing
  sets, the sum of lengths is unbounded exactly when the orbit is infinite.
  [Length-sum criterion](../TDCSG/CriticalRadius/OrbitOperator.lean)
- Investigate whether there are natural approximations of these orbit
  tensors satisfying the preprint's two error hypotheses uniformly in
  the window. A connection to algebraicity would additionally require
  finite arithmetic control over when a single orbit can have unbounded
  ranks.
