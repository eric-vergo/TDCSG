# Referee report on sparse triangle rank and square action readout

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The triangle sampling bound applies to arbitrary even residuals and complex
summands. The square readout statements apply to a single unknown action
on distinguishable parallel slots. At nine slots the Lean upper bound of
52 logical dimensions is unconditional. Achievability has one finite count
as a hypothesis, proved in the guide and verified by exact enumeration.
I found no gap in the stated bounds within these models. The two results
are exposed through `TDCSG.Tensor` and `TDCSG.Physics`, respectively, and
through `TDCSG`. [Triangle guide](tensor-laminar-sparse.md) ·
[Readout guide](physics-action-readout.md)

## Square motion and readout

I checked the chronological composition against `dest_append` and
`ticks_append`. The second permutation and phase both read the site reached
by the first word. The one-site action multiplies by an eighth root of unity
on each signed move and by one at a fixed site. At the tuned smooth orders
three and four, `action_eq_table` identifies the signed table with the full
set of actions from actual forward words for each fixed pair of orientations.
Its reverse implication uses the forward replacement for an opposite
turn. The linear map `act` uses the product of the actual one-site phases,
with multiplicities when a letter occurs more than once. [Square lift](../../TDCSG/Smoothing/SquareLift.lean) ·
[Collective action](../../TDCSG/Physics/ActionReadoutSquare.lean)

The destination of an ordered triple identifies the entire permutation.
The finite opposite table commutes with each signed generator and recovers
the other three images. Triple transitivity gives all 120 destinations.
Returning words have even counters at every site and total counter zero
modulo eight. The first condition follows from the two colors, the second
from the sign of the permutation. The pair returns give a basis of the
allowed diagonal counters by setting the first five and forcing the sixth.
There are 1024 diagonals. A common even counter has six times that counter
zero modulo eight exactly at counters zero and four, giving the scalar
subgroup of order two. The distinct and covering representatives give
61440 projective actions, and `same_projective` matches proportionality
of the six-level unitaries. Enumeration starting with the identity and
postcomposing the two actual positive generators independently returned
120 planar, 122880 lifted, 1024 diagonal, 61440 projective and 3840
sign-quotient labels. In chart order the identification
$(1,2,4,3,0,\infty)$ sends the generators to $x\mapsto 2x$ and
$x\mapsto 2+3/x$ over the field of five elements. [Diagonal kernel](../../TDCSG/Physics/ActionReadoutDiagonal.lean) ·
[Quotient representatives](../../TDCSG/Physics/ActionReadoutLabels.lean)

In `Readout`, the compression is scalar for **every** pair of words
and zero across distinct cosets. The erased subgroup consists of witnessed
diagonal words, contains the common scalar, and is invariant under
the planar action. The definition keeps every physical slot.
For a decoder returning a pure logical output, comparing basis states
and their superpositions forces the environment vector to be independent
of the logical state. Conversely one can take the environment vector
for a word from the Gram family of the first message column inside its
coset. The represented joint outputs give the promised isometry on the
occupied span. This channel proof is written. In Lean, `Readout.restrict`
constructs another code of the same dimension in one erased-subgroup
character, and `Pure.readout_iff` gives orthonormality of the translated
columns for the selected representatives. The projection argument constructs
a code of equal dimension by projecting the known encoder. The analysis map
and the two trace formulas give coherent decoding on the representative
span, including the off-diagonal logical matrix units and coherence
of representative-label superpositions. Changing the representative
can change the phase of a coherent spelling. [Restriction and compression](../../TDCSG/Physics/ActionReadoutQuotient.lean) ·
[Decode and traces](../../TDCSG/Physics/ActionReadoutBasic.lean)

The upper bound pairs projected output translates with their unprojected
counterparts. The Gram diagonal is the number of erased subgroup elements,
and the rejected cosets vanish even after inserting a diagonal word.
This argument applies to arbitrary columns and permits an empty sector.
The lower bound uses Hall selection across all extensions. Each orbit
contains at most the restricted character's stabilizer size in compatible
strings, and each chosen free string has 120 distinct planar images.
Disjoint translated supports handle distinct planar labels and messages.
For the same planar label the common lift phases cancel and quotient
character orthogonality handles distinct residual labels. The same factor
is the stabilizer order in both bounds. At the planar quotient the three
slots of an ordered triple attain exact identification, with the
smaller-slot dimension obstruction in Lean. The four-slot six-dimensional
construction preserves equal phases across its six column patterns.
The full planar maxima through nine slots use the finite census and
the sector bounds. [Bounds](../../TDCSG/Physics/ActionReadoutBounds.lean) ·
[Hall selection](../../TDCSG/Physics/ActionReadoutPacking.lean)

For projective readout at eight, the five pair tests in `Eight.impossible`
force occupancies congruent to $(0,0,0,2,2,2)$ up to common shift, and
each residue representative with total congruent to eight has minimum
length twelve. This obstructs even a one-dimensional message in the
parallel model. At nine the 512 compatible odd characters are multiplicity
residues modulo four up to a common shift. Pair loops distinguish all
classes, and half the classes have odd sum. In each class two shifts
can have total congruent to nine modulo four. Their smaller sum is at
most twelve, so the case split is over totals one, five and nine. The
total-one shape has exactly $\binom{5}{2}9!/(4!4!)=6300$ free strings.
Checking the occupancy table by multinomial counting gives at least
8640 in every other class. I checked the table and independently reproduced
the minimum, the six tied classes and the 6976 unrestricted strings
in the distinguished class. Lean's `projective_optimum` still takes
the bound of 6300 for **each** frequency as a premise. The Lean scripts
calculate census values as experiments and do not discharge that premise.
[Eight-slot obstruction](../../TDCSG/Physics/ActionReadoutEight.lean) ·
[Nine-slot theorem](../../TDCSG/Physics/ActionReadout.lean)

For the unconditional nine-slot converse, the signed sums have disjoint
coefficient blocks indexed by the preimage of zero and the logical
column. A lift is divided by its gain at the input constant string,
which makes transport independent of the chosen lift on the distinguished
sector. An odd conjugate fixing zero and one other letter with net
amplitude one forces the sums to vanish on short strings. The other
strings have one zero and two distinct nonzero letters appearing four
times each. A zero position and the three positions sharing one fixed
anchor determine a representative, so at most $9\binom73=315$ coordinates
determine the signed vectors. Lean proves independence of the $6b$
vectors, the cancellation, and the cover, giving $6b\le315$.
[Signed transport](../../TDCSG/Physics/ActionReadoutSign.lean) ·
[Coordinate cover](../../TDCSG/Physics/ActionReadoutCover.lean)

For discrimination alone, the eight-call adaptive bound is a written
amplitude-span argument. A purified protocol with a fixed number of
uncontrolled forward calls has amplitudes linear in the matrix-entry
functions of the collective eight-slot representation. Classical early
stopping can be padded using fresh unused query registers. Controlled or
inverse oracles, postselection and coherent changes in query count lie
outside the argument. The scalar sign cancels in eight calls. Ten even
frequencies are absent, leaving 501 nontrivial occupied sectors contributing
at most 120 dimensions each. The trivial sector consists of one-letter
or two-letter strings. After the bipartite fourth-power phase change of
basis, its matrix entries are those of the action on letters or distinct
ordered pairs. The stabilizer of a pair contains an odd permutation,
so every such matrix entry is orthogonal to sign. The upper bound is
$501\cdot120+119=60239$. For the converse the nontrivial free sectors
have enough strings to allocate distinct planar orbits by Hall's theorem,
and 35 two-block patterns include room for all 30 ordered pairs. The
resulting pair Gram matrix with entries $f(f-1)$ has rank 119 modulo
101 in the finite check, so a 119-minor is nonzero over the complex
numbers. Orthogonal sector projection gives a single orbit spanning
all 60239 dimensions. The covariant square-root measurement yields
the success probability $60239/61440$ at every label, matching the
average trace bound on the state span. This calculation concerns
identification with a fixed probe. [Written adaptive and attaining arguments](physics-action-readout.md#6-how-close-eight-queries-come) ·
[Exact pair Gram rank](../../scripts/smoothing/CollectiveRanks.lean)

For the 3840-label quotient by the 32 product-one signs, I checked the
stabilizers $120,20,8,12$ for empty, singleton, pair and triple parity
classes, each understood up to complement. The exact arithmetic gives
a missing sector for every restriction at six and for singleton parity
at seven. Triple parity has smallest free and total count 140 at seven.
At eight the pair restriction first meets 1120 and the empty restriction
still has an absent sector. At nine the least triple-parity sector is the
$(3,1,1)$ residue shape, with $3\cdot2520+2\cdot504+72=8640$ free strings,
and singleton parity is bounded by $\lfloor6976/20\rfloor$. Together
with the two bounds this gives capacities 11, 140 and 720 at seven,
eight and nine. The sign-specific results use the written counts and
their independent finite checks. The next test is whether a known
lost slot can be tolerated. It requires conditional inner products
and off-diagonal tests on the lost letter. [Sign calculation](physics-action-readout.md#7-intermediate-readout-up-to-product-one-signs)

## Sparse triangle rank

The three local ports are $(i,j),(j,k),(k,i)$, and every singleton
flattening of the target has $n^2$ nonempty rows with disjoint supports.
There are $n^3$ target entries of squared modulus one. The theorem
assumes entrywise even residual after subtracting the arbitrary complex
sum and the dyadic error. This makes the dyadic mesh of the sum
equivalent to that of the error. At a healthy centre the real dyadic
$1-E$ is strictly between zero and two. Removing the full power of two
from its numerator needs an **integral** multiplier because the numerator
is strictly below $2^{b+1}$. For example $E=1/2$ and $E=-3/4$ can use
multipliers two and four, giving one and seven. The different exponents
are used together, one per retained site-zero coordinate. All residual
coefficients stay even. The pullback is a submatrix and the local
scaling is diagonal on the row or column side of every chosen flattening.
The clean diagonal bound uses the compatible family of singleton cuts
and the existing modular theorem on one shared label. [Normalization and rank](../../TDCSG/Tensor/LaminarSparseBasic.lean) ·
[Modular theorem](../../TDCSG/Tensor/LaminarField.lean)

The averaging proof uses product weights on independent Boolean decisions
per wire-symbol and per site-pair. The wire identifier matters when the
same symbol appears on different wires. The marginals used in the proof
are exactly $s^3p^3$ for one triangle, $s^4p^5$ for a pair competing
at a site, and at most $s^4p^3$ for any address outside the support.
The finite Lean inequality for the competing pair only needs the lower
bounds four and five on distinct requirements. A competitor can be an
unhealthy consistent address. There are at most $3n$ competitors per
healthy centre. After deleting all such conflicts, each site-zero pair
belongs to at most one retained centre, so each surviving outside error
charges at most one deletion. Every mixed address assembled from retained
coordinates uses only retained choices. For a consistent mixed address
isolation forces all three contributors to coincide. Outside the support,
the site-zero deletions ensure zero error. These arguments require only
linearity of expectation among the counted events. [Product averages](../../TDCSG/Tensor/LaminarSparseSampling.lean) ·
[Event counts](../../TDCSG/Tensor/LaminarSparseEvents.lean) ·
[Pruning](../../TDCSG/Tensor/LaminarSparsePrune.lean)

The factor $6nsp^2\le1$ keeps at least half of the expected healthy
count after the competitor charge. An unhealthy centre costs at least
one unit of squared mass. A nonzero outside entry costs at least $4^{-b}$,
and the sets of charged entries are disjoint. This yields the budget
coefficient $\max(1/2,s4^b)$. If every term has some cut strictly below the
claimed simultaneous bound, assigning those cuts violates the assigned
rank inequality. The square-root regime uses $s=1/(2\cdot4^b)$ and
$p=\sqrt{4^b/(3n)}$, so $nsp=\sqrt{n/(12\cdot4^b)}$ when $3n\ge4^b$.
The numerical downstream guarantees at $n=2^{28}$ with two terms
were 61440 and 17045651456 on the same term across the three cuts.
With sublinear mesh bits, vanishing relative error and a subexponential
number of terms, the logarithmic ranks retain three quarters of the
target leading coefficient. This conclusion is about cut ranks.
[Assigned and simultaneous bounds](../../TDCSG/Tensor/LaminarSparse.lean) ·
[Numerical and nonzero-error examples](../../scripts/tensor/LaminarSparse.lean)

The written ceiling uses a fixed choice of $R$ triples with distinct site
pairs and no additional induced triples. The middle-site pairs form a
simple bipartite graph. The number of available mismatches with the
other two wire equations intact is exactly the sum of degree products
over edges minus $R$. Jensen's inequality for $x\log x$ and the
arithmetic–geometric mean give at least $R^3/n^2-R$ mismatches.
The unit Bernoulli errors have expected mass at most one quarter of
the budget. For the stated $R$, multiplying the per-choice exponential
bound by $n^{3R}$ gives the exponent $-13R\log n+\epsilon^2R/(4n)$.
A clean larger diagonal would contain a clean choice of size $R$.
This bounds the size of clean induced diagonals after coordinate deletions,
including the size allowed by the parity test under odd rescalings.
[Written ceiling](tensor-laminar-sparse.md#ceiling-for-clean-diagonal-pruning-written)

For the integral one-wire estimate, I checked the written lexicographically
weighted elimination. The sum initially lies in the valuation ring and
reduces to zero at positive weights. The weights add by site. A pivot
maximizing the valuation size makes all ratios integral. If a ratio
survives reduction, its source row has valuation size tied with the
destination row, and choosing the largest site weight for the pivot
preserves the positive-weight vanishing. The zero-weight slices therefore
see only tied weights. At either end of the mismatched wire a pivot can
change at most $n$ matrices by rank-one updates, and at the middle
it can change one matrix of rank at most $n$. The selected summand's
assigned rank strictly decreases from clearing a nonzero column. All
other ranks are nonincreasing. The initial slice ranks are at least
$n^3-\|E\|_F^2$ and the potential drops by at most $n$ per step.
For dyadic error with the even residual also supported on the designated
one-wire set, the same weight argument compares complex block ranks.
Common row and column sampling in each block retains a healthy diagonal
entry at rate $4^{-b}$ and a specified mismatch at its square. Once
errors are pruned, one may scale each matrix by its own integral
row multipliers before reducing. The stronger one-wire bounds are
written arguments. For a half-integral error, scaling the entire sum
by two makes it integral but kills the target coefficient upon reduction,
so it does not supply the initial rank estimate. With unrestricted even
residuals the unscaled complex tensor can also have positive weights.
Those are distinct obstructions for the two elimination arguments.
[Written one-wire bounds](tensor-laminar-sparse.md#one-mismatched-wire-admits-a-stronger-test-written)

The sparse result supplies a lower bound on regional dimensions despite
two arithmetic errors. The readout argument additionally needs phase
relationships and the Gram conditions across logical columns. Testing
one lost physical slot for square motion and half-integral error with
unrestricted even residuals for triangle rank would probe the two
remaining boundaries directly.

## Reproduction and kernel review

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed -e 's|/|.|g' -e 's|\.lean$||')
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test
lake env lean --run scripts/physics/ActionReadout.lean
lake env lean --run scripts/smoothing/CollectiveRanks.lean
lake env lean scripts/tensor/LaminarSparse.lean
```

Lean 4.36.0 built the aggregate and 23 example modules in 10,740 jobs.
It replayed existing unused-tactic warnings in the critical-radius
modules `Eight` and `Twelve`. `lake test` passed 4,654 orbit self-tests
and 16 animation checks, with zero engine errors and zero label gaps
below three pixels. The three scripts passed, including the
119-mod-101 rank, the nine-slot free-string census, and both large
modulus-two rank examples. Twelve examples compiled in fresh clients.
With `TDCSG.Physics` these included the actual forward spelling of
`[A, B]` at order four with arbitrary fixed orientations, projective
equality, a representative, the four-slot code, and the eight- and
nine-slot obstructions. With `TDCSG.Tensor` they checked target mass,
negative fractional error normalization and an instance of the simultaneous
bound at a half-unit error. The aggregate client checked the projective
label count, conditional optimum and a simultaneous modulus-two bound
at zero error. The export review used the
[replay procedure](referee-report-physics-kernel.md#reproducing-the-replay)
and the [definition and inductive declaration inventory](referee-report-walls-star.md#reproducing-the-replay)
with this defining-module selector.

```lean
  let selected (m : Name) :=
    m.toString.startsWith "TDCSG.Physics.ActionReadout" ||
    m.toString.startsWith "TDCSG.Tensor.LaminarSparse"
```

The 181 physics and 45 tensor roots exposed via their umbrella imports
matched the 226 roots exposed via the aggregate. Every root passed
`#check` and `#print axioms`. The default Lean kernel accepted the
235,660,146-byte export from an empty environment. The exported names
and declaration kinds matched the inventories. The closure contained
27,201 theorems, 9,101 definitions, 918 inductive types, 1,015
constructors and 920 recursors. The only printed and exported axioms
were `propext`, `Classical.choice` and `Quot.sound`.
