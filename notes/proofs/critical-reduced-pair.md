# A bit for the turn and a field test for triples

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For the [sevenfold palindromes](critical-restricted-cycle.md), cancelling
adjacent equal switches leaves a common substitution on **overlapping
pairs with one bit of lookahead**. Plain pairs fail a length test,
even if taken in disjoint pairs starting at even offsets. Full laps
still repeat vertices. Routing along the shorter arc removes those
laps within each individual gap and gives a second legal substitution.
Both rules have infinite range. Neither requires a new radius estimate.

For mixed orders we let each small set of tests choose its own
isometry, model triple **and disk center**. A discounted compact
family fitting at the first radius forces the square of that radius
into the common rotation field. There is a genuine obstruction to
trying this with all triangles in a disk.

## Cancelling the palindromes

**Written argument and exact replay.** Use normalized centers $-1,1$,
physical radius $r=1.6235761558844$, folded radius $R=r/2$ and
$\zeta=\exp(2\pi i/7)$. Write $s_i(z)=\zeta^i-z$ and read switches
in chronological order. Retain the exact $q=1/2+c$, $D=2c$ and
bridge $H$ of the [construction](critical-restricted-cycle.md#the-sevenfold-input).
Thus $0<|D|<1$ and $H$ goes from $q$ to $\zeta^2q$ with
every norm at most $R-|D|R$. Form a line of copies of $H$ by
adding $2t$ to the digits in copy $t$, starting with copy zero.
All digit calculations are modulo seven.

Mark the last edge of each prefix of $l_i=7+3i$ copies for
$i=0,\ldots,6$. Its digit is $a_i=-i$. Write $T_i$ for this
prefix **excluding** the marked edge. A palindrome reduces first
to $T_i\,[a_i]\,T_i^{\rm rev}$ by replacing three identical
switches by one. The [replay](../../scripts/critical-radius/ReducedPair.lean)
checks that $H$ has length $L=117942$, no adjacent equals, first
digits $1,2$ and last digits $0,1,2$. There is no cancellation
between consecutive copies on the line.

For $i<j$ put $T_j=T_i\,[a_i]\,G_{ij}$ and set
$G_{ji}=G_{ij}^{\rm rev}$. The direction $d_{ij}$ is positive
when $i<j$, negative otherwise. Add a separate initial and final
symbol $*$ at depth zero with $G_{*i}=T_i$, $G_{i*}=T_i^{\rm rev}$
and signs $+,-$, respectively. For a nonempty input without
adjacent equals, pad by $*$ at both ends. The freely reduced
image consists of the successive gaps $G_{ij}$ in order. At
each actual digit $j$ between two gaps insert $[a_j]$ exactly if
the sign changes.

Indeed, cancel the common prefix in each
$T_i^{\rm rev}T_j$. A forward gap contributes an extra $a_i$
at its start, a backward gap an extra $a_j$ at its end.
At every mark the original central letter plus these contributions
have odd multiplicity precisely at a turn. In sign $d=\pm1$,
the gap ends at $j$ with $a_j-d$, and the next gap of sign $e$
starts with $a_j+e$. For $d=e$ the two digits differ. For $d\ne e$
the surviving $a_j$ separates them. All gaps are nonempty, so
the reduction is complete. Erasing a pair before substitution
also leaves the reduced image unchanged, since every palindrome
concatenated with itself cancels. Thus iterating the rule gives
the free reductions of the finite palindrome iterates.

### Closing the lap

Seven rotated copies form a closed even walk. Their translations
sum to zero by the geometric series. In the line rule even the
first gap $G_{*1}$ includes a complete lap. Hence cancelling
all immediate reversals does **not** give an injective walk
in center and label.

For the second rule replace $3(j-i)$ copies by its representative
in $[-3,3]$ modulo seven, using the sign of that representative.
Use the same trimming rule on the forward arc, or its reverse
for a negative arc. Use the position of mark zero for $*$.
Our finite iterates start and end with digit one, so the first
and last arcs use $+3$ and $-3$ copies. They produce words
starting and ending in one again. The gap lengths for either rule
are $L$ times the absolute copy count minus one. The neighboring
digits still have the formulas above, proving reduction. The shorter
route can reverse orientation. It is an alternative walk with the
same endpoints, not necessarily a subsequence of the first one.

**Lean.** The [arc proof](../../TDCSG/CriticalRadius/ReducedPair.lean)
works at arbitrary order. Write
$$
 A_i(z)=\overline{\zeta^i}q-D\bar z,\qquad
 B_i^+(z)=A_i(z),\qquad B_i^-(z)=A_i(s_i z).
$$
For an even forward bridge from $\overline{\zeta^i}q$ to
$\overline{\zeta^j}q$ ending with $a_j$, add the alternating
offset starting at $-D\bar z$. This preserves the budget whenever
$|z|\le R$. Removing the last switch gives the endpoint
$s_{a_j} A_j(z)=A_j(s_j z)$. Reversing proves the negative
orientation. Thus `both_arcs` gives
$$
 B_i^d(z)\xrightarrow{G_{ij}} B_j^d(s_j z).
$$
The change from $B_j^d$ to $B_j^e$ uses exactly the stated turn
rule by `Arc.splice`. Taking $i=0$ for the initial $*$ uses
$A_0(1/2)=1/2$. On the final negative arc the fictitious
$s_0$ is undone by $B_0^-$, giving $A_0$ of the true endpoint.
This proves legality for both constructions. The data identifying
the last digits and the combinatorial reduction above are outside
the kernel proof.

## The common substitution

Decorate the edge $(i,j)$ by the sign $e$ of the following edge.
Its output block is $G_{ij}$ followed by the turn at $j$, if any.
The next block starts with $a_j+e,a_j+2e$, independently of the
next mark. Hence adjoining those two digits to the block and
reading the decorated triples starting inside it defines one
substitution. The [theorem](../../TDCSG/CriticalRadius/ReducedPair.lean)
`encode_flatMap` checks concatenation for any compatible sequence
of blocks. Its hypothesis `FitsNext` is just the two-digit condition.
Use one distinguished initial symbol for $(*,1,+)$ and prepend this
symbol to its own image to account for the initial edge. At the
right end of a finite word use only positions with full lookahead.

**Written limit argument.** The reduced iterate of $[1]$ begins
with the first twelve digits
$1,2,3,2,1,0,6,5,4,3,1,0$ of $H$. In particular the initial
symbol is stable. Each complete decorated prefix extends at least
through the images of all its edges with a known successor gap.
Equivalently, two finite inputs sharing their first $b\ge2$ digits
share at least the first $(b-1)(L-1)$ output digits by taking
the gaps up to their penultimate common digit. Consecutive iterates
therefore converge by expanding common prefixes, and every finite
prefix of the limit is legal. In the limit the distinguished
symbol followed by the overlapping pairs is fixed by the substitution.

Two visits after digits 5 and 11, counted from one, have the same
mark $(1,0,e)$, since the next digit in each case is 6.
Between them the six digits $0,6,5,4,3,1$ have a nonzero alternating
sum in the seventh roots. Their coefficient row is nonzero and
balanced, so cannot be a multiple of the all-ones relation.
The two child cuts after the first digit of each corresponding gap
again have the same mark. Their distance is $|D|$ times the parent
distance by `dist_child`. Iteration gives infinitely many distances
and hence infinitely many folded visits. Only two signs occur, so
the signed pulled-back centers also have infinite range.

### Why plain pairs fail

The following are zero-based occurrences in $H$. Count only the
interior gaps and interior turns of each word. Any costs determined
separately by the first and last pair cancel in the rectangle test.

| Input words in order | Offsets | Interior lengths in either rule |
| --- | --- | --- |
| $121,323,123,321$ | $80,57,0,2$ | $707651,707651,707650,707650$ |
| $5432,1234,5434,1232$ | $24,40,362,0$ | $1061475,1061475,1061476,1061476$ |

The first row has two overlapping pairs per word. The second row
has two disjoint pairs at even offsets. In either case the sum
of lengths in the first two columns of the word list differs by
two from the sum in the last two. Independent pair images would
force equality. The abstract turn obstruction is
`no_additive_lengths`, with the columns interchanged for the second
row. This excludes an additive pair rule for the specified
one-round reduction with these cuts. It leaves other recodings,
higher powers and alternative loop erasures open.

**Additional checks.** The script adds alternating signed units to
the seven coefficients, packed in radix $2^{22}$, on the whole lap.
The radix exceeds twice the number of steps, so equal packed rows
are equal coefficient by coefficient. At a fixed parity the rows
have equal sum, hence equality in the field is equivalent to equality
of rows. All 825594 vertices before return are distinct in center
and label. A corrupted first digit is rejected. An independent
stack cancellation of the original palindromes for the first row
gave complete lengths $3066489,4481795,3774141,3774141$ and the
same reduced words as the gap calculation.

In a separate exploratory test I took every length-eight factor
of $H$ up to translation of all digits modulo seven (48 classes),
expanded its seven interior gaps with the shorter rule and checked
for a repeated signed row by direct accumulation. None occurred.
This only tests short runs in a single bridge. A next test is to
look for collisions across different substitution levels using
the other two complex embeddings of $D$ to bound the differences
between possible ancestor positions.

## The mixed triple criterion

**Lean.** Let $m,n\ge3$ with $N=\operatorname{lcm}(m,n)$ equal
to five or at least seven. Put $K=\mathbb Q(\zeta_N)$,
$F=F_{m,n}$. Use the [finite frame tests](critical-projection-height.md)
at one common closed radius. A compact set $M\subset\mathbb C^3$
models ordered triples, allowing repetitions.

1. For every $k$ and $\varepsilon>0$, require a finite set $A$ of
   pulled-back tests supporting at least $k+2$ distinct affine frames.
   For each subset of at most three tests there must be a tuple in
   $M$ and a plane isometry taking each test within $\varepsilon$
   of some coordinate of that tuple.
2. Each tuple fits a closed disk of radius $t$, with its own center.

Then $F\le t$ by `Registered.first_le`. For each small subset,
pull back the chosen disk enlarged by $\varepsilon$. Helly's theorem
applied to the possible centers gives a disk enclosing all of $A$.
Let the tolerance tend to zero, then take the
[supremum of finite thresholds](../../TDCSG/CriticalRadius/ProjectionHeightThreshold.lean).

Suppose $t=F$. There is an **extreme** tuple in $M$ of minimum
enclosing radius exactly $F$. Here extreme means that it lies on
no open segment between two distinct members of $M$, even when
$M$ is nonconvex. In the sup metric on triples the minimum radius
is the distance to the diagonal of constant tuples. This continuous
function has maximum $F$, since any smaller maximum would give a
smaller common budget. The compact set of maximizers is extreme
in $M$. Indeed, a strict convex combination involving one tuple
with smaller budget fits a smaller disk by combining centers.
Take an extreme point of the maximizer set by the compact extreme
point theorem. It is extreme in $M$ by the preceding observation.
See [Registered.extreme](../../TDCSG/CriticalRadius/ReducedPairTriples.lean).

Let $M$ be one of finitely many states $S_i\subset\mathbb C^3$.
Require at each extreme tuple $x\in S_i$ a representation
$$
 x=a+\sum_j b_j y_j,\qquad a\in K^3,\quad b_j\in K\cap\mathbb R_{>0},
 \quad \sum_j b_j<1,\quad y_j\in S_{J_j},
$$
where for each $j$ and every $z\in S_{J_j}$ we have
$x+b_j(z-y_j)\in S_i$. There are finitely many summands at
a time. The same weight acts on the three coordinates of a child.

Fix an extreme root $x\in M$. At each state $U$ keep points
$y\in U$ admitting some $b>0$ with $x+b(U-y)\subseteq M$.
There is at most one. Two distinct points with this property
would give two opposite nonzero perturbations of $x$ by inserting
each point in the other's homothety. A kept point is extreme in
its own state by mapping any segment through it to the root.
All of its chosen children are kept by multiplication of the
positive scales. Project the retained states to one coordinate.
Each nonempty projection is a singleton, exposed even by the
zero functional, and satisfies the [scalar discount criterion](critical-restricted-cycle.md#discounted-sums-with-several-successors).
That argument puts every coordinate of the root in $K$.
No common supporting direction on the original tuple states is
needed. This proves `sources_subsingleton` and `Discounts.mem`.

Apply this to a maximizing extreme tuple. Its minimum circle
has either an antipodal pair or three contacts. The midpoint or
circumcenter lies in $K$, which is stable under conjugation, giving
$$
 F^2\in K\cap\mathbb R.
$$
This is [Discounts.first_sq_mem](../../TDCSG/CriticalRadius/ReducedPairTriples.lean).
Algebraicity follows immediately. If the common budget is larger,
the same reasoning applies to the attained maximum tuple radius
by taking that radius as the minimum uniform budget, using the
extreme-set argument directly. It gives no equality with $F$.

### A mixed family with an upper certificate

**Written application.** Either reduced rule gives a model when
both orders are divisible by seven, for example $(7,14)$. Let
$z_b$ be the folded visit after $b$ digits of the fixed word,
and put $u_b=1-2(-1)^b z_b$. The physical tests are $u_b-1$.
They have norm at most $r$, and
$u_{b+1}-u_b=2(-1)^b\zeta^{i_{b+1}}$. At step $b$ the current
frame takes the test $u_b-1$ to the physical center $-(-1)^b$.
Rotate there until the slope is $\zeta^{-i_{b+1}}$. This is
possible by divisibility and the incoming slope being a seventh
root. The frame then takes $u_{b+1}-1$ to the opposite center.
All rotations at this step use the same current test. Starting
with the identity, these are paths of [mixed frames](../../TDCSG/CriticalRadius/ProjectionHeightPaths.lean).
Infinitely many tests force infinitely many frames. This works
for any disk containing all the tests, using its center as seed.

For precision about the discount, let $d_b$ be the sign of the
gap starting just after the $b$th digit, using $d_0=+1$ at the
left sentinel. Each gap is odd, with one extra switch at a turn.
The child index $b'$ just after the first switch of this gap
therefore has
$$
 (-1)^{b'}=-(-1)^b d_b .
$$
The map from $z_b$ to $z_{b'}$ has conjugate-linear coefficient
$d_bD$ by the side formula and the first switch. Consequently
$u_{b'}=v-D\overline{u_b}$ with $v\in\mathbb Q(\zeta_7)$
depending only on the decorated pair and the parent parity.
Every other cut assigned to that block adds its fixed prefix
displacement. The initial sentinel cut maps to itself at zero
and may use the same coefficient. Include parity in the state,
which also determines each child parity by the displayed equation.

Take the compact closures of positions $u_b$ of each state.
All positions arise from blocks of the fixed word, including
the sentinel. An occurrence in a block sends the whole parent
state into the corresponding child state by the indicated affine
map. The unions are finite, so the same decompositions hold on
closures. Two rounds give a positive common factor
$\lambda=|D|^2<1$. Include the union of the states as another
state, using all incoming pieces. Cartesian products of three
states now give the required tuple system. Each tuple chooses
one incoming piece per coordinate. Since all have factor
$\lambda$, the product is one allowed successor with one
translation tuple. Register tests by translation by one.
Every tuple fits at $r$ and finite prefixes supply arbitrarily
many distinct frames.

The least uniform tuple budget is the enclosing radius of the
whole set of positions by Helly, including compactness for the
infinite intersection. It is attained, positive, and its square
lies in the real cubic field for seven by the preceding written
argument applied over $\mathbb Q(\zeta_7)$. The radius thus
has degree at most six. This is an attained algebraic **upper
witness**. Even for seven, equality with the first radius is
open. Attainment of the actual first threshold follows separately
from [FirstRadius](../../TDCSG/Supercritical/FirstRadius.lean).
Neither that attainment nor the upper witness settles algebraicity
of the infimum.

### A failed universal model

**Written obstruction.** A compact discounted state over a countable
field cannot fit at $t>0$ and represent every triangle from the
disk of radius $t$, even with a separate isometry for each.
Approximate matches at every precision suffice for this obstruction.
For a fixed triangle pass to a convergent subsequence of model
tuples with fixed coordinate assignments. Pairwise distances in
the limit give exact congruence.

Take two antipodes and a third point moving on the rim. A tuple
realizing this triangle has a unique center fixed by the diameter.
Fix its three centered vectors. The nonempty compact subset of
tuples with exactly those centered vectors is extreme in the
state. For any strict convex combination giving such a tuple, the
combination of enclosing centers must be its unique center, and
strict convexity of the disk forces both centered vectors at
each coordinate to agree. An extreme point of that subset is
therefore extreme in the state. Its coordinates lie in the field
by `Discounts.mem`. This allows only countably many mutual
distances, a contradiction as the third site moves.

Thus any successful critical model must discard most possible
shapes. A useful next test for mixed orders is to isolate limiting
right or acute support triangles from actual short attaining
frame transcripts, and measure the variation of their side
lengths across competing transcripts. Many contacts in one
particular realization alone cannot exclude other witnesses.

## Replay and context

~~~sh
export GIT_ALLOW_PROTOCOL=file
caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.CriticalRadius.ReducedPair \
  TDCSG.CriticalRadius.ReducedPairTriples
caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/critical-radius/ReducedPair.lean
~~~

The [script](../../scripts/critical-radius/ReducedPair.lean) also checks the conditional
mixed algebraicity implication at $(5,10)$, rejects a unit budget
there and exercises a two-successor discount. The ten printed
axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

For related approaches see [Coulbois and Lustig on long turns](https://arxiv.org/abs/1506.04532)
and [Vass on convex hulls of iterated function systems](https://arxiv.org/abs/1502.03788).
The switch reduction here uses involutions and explicit marked
edges. The extreme-point argument permits sums of several
independently varying successors. No external cancellation
bound or fractal hull theorem enters.
