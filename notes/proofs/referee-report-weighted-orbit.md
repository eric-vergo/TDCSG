# Independent review of weighted cuts and the orbit budget

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The finite inequality and the written capacity law pass review. For
$m$ ordered point registers, a budget $e=s+2t$ and $b$ available
infinite orbits, the optimal number of logical bits is
$(m-2e)_+\log_2(m/(1+\log_2(m/b)))+O(m)$. The upper bound requires
joint finite matching across the allowed sites, including rim sites
for the disk application. The construction allows arbitrary common
monomial motion preserving each site's orbit. The finite matrix
inequality is proved in Lean. The reductions from the error model
and the capacity estimates have written proofs.
[Orbit budget](physics-weighted-orbit.md) ·
[Collective memory model](physics-collective-memory.md)

## The two weighted cuts

The marginals are row Gram matrices for the corresponding flattenings.
A null marginal weight forces all associated coefficients to vanish.
On the remaining rows, inverse square-root scaling gives the squared
operator norm bound because the nonzero eigenvalues of the two Grams
of a finite matrix agree. The second flattening acts linearly on a
conjugate column space. Invariance of the state and pointwise fixation
of its retained cut imply invariance under precomposition by the
conjugate action. Distinct translates of the last-register basis string
are orthogonal, so there is one orthonormal preimage per distinct
translate for every unit vector in the other column factor. Summing
those vectors gives their common image multiplied by the orbit size
and a squared input norm equal to that size. This proves the column
gain even when the weight basis differs from the site basis.

For a slice with mass array $W$, Cauchy–Schwarz applies to the arrays
$W t_y/s_x$ and $W s_x/t_y$. The trace budgets bound their sums by $a$
and $a/h_z$, where $a=1/(Kp)$ and $h_z$ is the number of distinct
translates of the slice index. The resulting slice mass is at most
$a/\sqrt{h_z}$. Summing normalized masses gives
$Kp\le\sum_z h_z^{-1/2}$. The operator theorem uses a common preimage
count and the variable-orbit theorem starts at the scalar column
bounds. Applying `commonImage` separately for each slice connects the
two. The trace bounds matter even for real coefficients. For two
$x$-values and one $y$-value, take mass $1/2$ at each entry,
$s_x=t_y=1$, $a=1$ and $h=2$. Both column bounds hold but the claimed
slice bound fails because the sum of the $s$-weights is two.
[Lean module](../../TDCSG/Physics/WeightedOrbit.lean)

I checked a complex three-slice vector with $X$ of dimension two
and $Y$ trivial. In the original $X$ coordinates the three coefficient
columns are $(2i,2)$, $(i,i)$ and $(-1,1)$, divided by $\sqrt{12}$.
The action $(u,v)\mapsto(iv,-iu)$ fixes the first column and swaps the
other two, with the corresponding two-cycle on the slice indices.
In the complex eigenbasis $(i,\pm1)/\sqrt2$, the first marginal has
weights $5/6,1/6$ and the first weighted column sums are
$4/5,3/5,3/5$. Each free slice gives a second weighted column sum
$1/12$. The fixed slice gives $2/3$ in the positive eigendirection,
which exceeds the hypothetical uniform gain $1/2$. Conversely, for
the normalized Bell vector on $Y,Z$, simultaneously swapping both
basis labels leaves the state invariant and acts freely on $Z$.
After row scaling the second flattening is the identity, with
squared column norm one. This isolates the need to fix the retained
cut pointwise.

## Capacity on the selected orbit family

The relative error span contains every local matrix unit on up to
$e$ slots times a common relative motion. A common erasure flag covers
up to $s$ positions and two disjoint fault sets cover the rest.
Projection to an exact support and, in the signed case, its parities
has positive scalar compression for some profile. The surviving
filter for a local matrix unit uses both reinsertions, with the
relative permutation applied to the output survivors. It is a finite
sum of profile projections even when reinsertion restores an absent
letter. A fixed implementing word then carries the selected survivors
to the output. This step uses both the finite diagonal tests and literal
relabelling in the transported frames. The words need only implement
the permutation group on the chosen finite alphabet.

Each matrix unit on the coherent group register contributes one
relative permutation on the untouched slots. Thus the required
marginals factor for every erasable cut before branch selection.
Averaging over subsets selects $f=\lfloor ck/(2m)\rfloor$ letters
with mean occupancy at most $c/2$, where $c=(m-2e)_+$ and $k$ is the
profile alphabet size. At least half the probability is on strings whose selected letters
fit within a $c$-set. Averaging over all such sets gives one fixed
set with probability at least $1/(2\binom mc)$. Projecting onto
absence of the selected letters outside those slots introduces one
factor of $1/p$ in the combined estimate.
Every selected letter must then occur in the remaining string, so the
group action there is free. The complement's two cuts each use $e$
slots if $c>0$. For $c=0$ the unweighted argument takes two disjoint
cuts of sizes at most $e$ covering all positions and gives exactly one
dimension under matching.

The group preserving colour and parity has size at least
$f!/(2b)^f$. For $L=1+\log_2(m/b)$ and $u=kL/m$, the ordinary rank bound
covers $u\le1$. If $f<\sqrt{mb}$ the excess $c\log_2u$ is $O(m)$,
since $L\sqrt{mb}=O(m)$. Above that threshold,
$\log_2(f/b)\ge(L-1)/2$. Stirling's estimate and the floor in $f$
leave at most $c(\log_2u-u/8)+O(m)$ excess, bounded by $O(m)$
uniformly. For the construction with block size $q=\lceil L\rceil$,
the product of within-colour factorials costs at most $kL$ bits.
Greedy separation and balancing each cost at most $m'+e\log_2 k$
bits up to a constant, with $m'=qk$. The padding costs at most
$(q-1)\log_2m=O(m)$ bits. Once $2e\ge m'$, the one-dimensional code
supplies the lower bound with the stated remainder.

I enumerated 640 partition-and-erased-set tables for ten partitions
into two triples of one colour and 2,880 tables for 45 partitions
into three pairs of two colours. For every subset of slots I ran all
seven and fourteen colour-preserving partial injections respectively,
with an undefined target representing an output site outside the
alphabet. I counted collisions over both assignments, indexed by both
erased lists and the survivor phase exponents. All tables agreed
within each fixed erased coloured pattern, and the numbers of
extensions and features obeyed $k^d$ for $d$ erased slots. This includes
whole-block loss, when the erased source and target labels can differ
independently of the relative motion. Padding can be chosen from the
used sites and contracted in the relative operator, even for faults
acting jointly on data and padding.

Separate matching in each orbit cannot substitute for joint matching.
Applying the same signed permutation on many copies of an alphabet
preserves arbitrary superpositions of the copy index at zero loss,
even when each input string uses just one orbit. The capacity estimate
under the per-string promise uses joint probes across the entire
allowed site set. Its application to actual disk words requires
verifying that premise at the radius and for the site family in use.
The finite bound also applies to states obtained after selecting a
branch with positive probability. Approximate recovery would require
separate error estimates on that selected state.

## Verification and replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/physics/WeightedOrbit.lean
~~~

Replay all public roots using the
[empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
and [root kinds](referee-report-walls-star.md#reproducing-the-replay).
The module selector is

~~~lean
  let selected (m : Name) := m == `TDCSG.Physics.WeightedOrbit
~~~

The library and all 23 example modules built in 11,760 jobs. The 20
unused-tactic warnings came from the existing eightfold and twelvefold
critical-radius modules. All 4,654 self-tests passed. The engine
checked 16 animations with zero errors or labels closer than three
pixels. The weighted script passed. Fresh clients
compiled through `TDCSG`, `TDCSG.Physics` and
`TDCSG.Physics.WeightedOrbit`. They applied the scalar theorem to
three equal slices and the variable-orbit theorem to slice sizes
$1,9,9$. I checked 386 local links and anchors, parsed all eleven
role files and compared the portable goal byte for byte.

All seven public roots passed `#check` and `#print axioms`, including
six theorems and one definition. This includes the generated equation
for `weightedSq`. Lean 4.36.0 accepted the 63,941,708-byte export from
an empty environment. I matched every root by name and kind. The
closure contained 10,061 theorems, 4,120 definitions, 541 inductive
types, 613 constructors, 543 recursors and two opaque constants. Its
axioms were `propext`, `Classical.choice` and `Quot.sound`. The new
Lean module and example script contain zero proof placeholders,
native decision shortcuts or new axioms.
