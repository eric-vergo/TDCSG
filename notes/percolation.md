# The critical radius as a percolation threshold

Authors: Eric Vergo, Claude

**Question.** Is it useful to read r_c(n) as the threshold at which a graph acquires an infinite
cluster, and does the dimension of the internal space explain the size of r_c(n)?

**Answer.** The threshold statement is an exact theorem, once the graph is chosen correctly, and it
gives a practical algorithm that estimates r_c(n) for every n without knowing a good seed, and agrees
with the paper's table. The size of r_c(n) correlates with φ(n), but in these data an effect of φ(n)
cannot be separated from divisibility by 2, 3 and 4, and nothing singles out the internal dimension. The
dimension does explain why the finiteness proofs for n = 5, 8, 10, 12 do not carry over to other orders
all the way up to r_c(n).

Labels: **[Lean]** machine-checked, **[proved]** written proof below, **[computed]**
floating-point computation, **[exact]** exact-engine run, **[conjecture]**, **[refuted]**. The [computed]
runs use 64-bit linear hashes of exact coordinates and double-precision positions; the [exact] runs use
the engine of [`engine.md`](engine.md). "Exhausted" and "finite" mean a search ended by itself. "Cap
reached" means it was stopped, and nothing is claimed about finiteness. The
[referee report](proofs/referee-report-percolation.md) covers the proofs, the Lean file and the numerics.
Proposition 6 and the proof that s_k(n) ≤ r_c(n) follow repairs proposed there, which the authors checked.

Infinite groups exist only for n = 5 and n ≥ 7. The other orders have r_c(n) = 0 in the Lean file, by
convention, and are excluded from every statement about radii above r_c(n).

| Claim | Verdict |
|---|---|
| A. Group infinite ⇔ infinite cluster | [Lean] for the switch graph. [refuted] for `NormalizedStep` at odd n, where the threshold is r_c(2n) |
| B. One counter for φ(n) = 4, closed curves for φ(n) = 6 | For φ(n) ≥ 6 and r close enough to r_c(n), no barrier at the levels of one counter exists, for any fixed bounded correction and fixed number of rounds of leaf removal [proved]. Such barriers may exist at smaller r. The internal space has dimension φ(n) − 2, so curves suffice only after a projection. For n = 7 the projected thresholds are estimated near 1.6156, with no sign of the known 1.621 up to memory 20 [computed] |
| C. φ(n) explains r_c(n) − g(n) | Not separable from divisibility by 2, 3 and 4 in these data. φ(n) stays significant given n ≡ 4 mod 8 alone. No evidence for an effect among odd n [computed] |
| D. Sharper predictions | Same threshold for every offset, n = 5 or n ≥ 7 [Lean]. One infinite cluster per class [conjecture, passed every test]. Invasion finds r_c [conjecture, supported by the table]. Size exponents universal in the dimension [refuted, computed] |

## 1. The graph (claim A)

Let R = r/2. The **switch graph** joins x and w when |x| ≤ R, |w| ≤ R and (x + w)ⁿ = 1. This is the
folded form of the two-layer graph in which steps alternate between v ↦ v − u and v ↦ v + u: put
x = v on the left layer and x = −v on the right layer. The physical point of x is 2x − 1.

**Theorem 1 [Lean].** For n ≠ 0 the group GG_n(r) is infinite if and only if the switch graph has an
infinite cluster at R = r/2. For |x| ≤ r/2 the orbit of 2x − 1 is infinite if and only if the
cluster of x is.
[`infinite_GG_iff_exists_infinite_switchCluster`, `infinite_orbit_physical_iff`](../TDCSG/CriticalRadius/SwitchGraph.lean)

*Proof.* Let C be the cluster of x. The set of points ±(2ux' − 1) with uⁿ = 1 and x' ∈ C is preserved
by both rotations: in its own disk a point only changes u, and lying in the other disk as well is
exactly the condition for a switch x' ↦ u⁻¹ − x'. So the orbit has at most 2n|C| points.
Conversely a switch is a rotation about the left centre followed by the symmetry z ↦ −z, which
exchanges the two generators, and the inverse rotation. So 2x' − 1 lies in the orbit of 2x − 1 or of
its negative for every x' ∈ C, and |C| is at most twice the size of the orbit. So orbits and clusters are finite together. That the
group is finite once all its orbits are finite is a separate theorem
(`infinite_GG_iff_exists_infinite_orbit` [Lean]). ∎

**Theorem 2 [Lean].** The graph of `NormalizedStep n`, which allows both signs of every root from
every vertex, has an infinite cluster at R = r/2

- for even n, if and only if GG_n(r) is infinite,
- for odd n, if and only if GG_{2n}(r) is infinite.

[`exists_infinite_normalizedWalk_iff_even`, `exists_infinite_normalizedWalk_iff_odd`](../TDCSG/CriticalRadius/SwitchGraph.lean)

For odd n the signed n-th roots of unity are the 2n-th roots of unity, which gives the second case.
So the sign matters: for √(4 − φ) ≤ r < √(3 + φ), that is 1.5434 ≤ r < 2.1490, the group GG_5(r) is
finite although the graph of `NormalizedStep 5` has an infinite cluster
(`finite_GG_five_and_exists_infinite_normalizedWalk` [Lean]). The implication "all normalized walks
finite ⇒ group finite" is true for every n, but for odd n it can prove no lower bound beyond r_c(2n).

**Theorem 3 [Lean].** For n ≠ 0 every cluster is finite below r_c(n). Let n = 5 or n ≥ 7. Above r_c(n)
every dense set of points contains one with an infinite cluster, and so does every translate
x + ℤ[ζ_n].
[`finite_switchCluster_of_lt_criticalRadius`, `exists_mem_infinite_switchCluster_of_dense`,
`exists_infinite_switchCluster_add_adjoin`](../TDCSG/CriticalRadius/SwitchGraph.lean)

The proof is that an infinite cluster of x at R gives one for y at R + |x − y|. So the threshold is
the same for every offset x. At r = r_c(n) itself some point has an infinite cluster, but the offset can
matter: it is not known whether every translate of ℤ[ζ_n] contains such a point. A single *seed* can
have a larger threshold: for n = 9 and 11 the physical origin does (about 1.42626 and 1.31498, from
the runs of Section 3). The points of ℤ[ζ_n]
together have threshold exactly r_c(n), so a search needs no denominators.

## 2. Barriers and dimension (claim B)

Write L = ℤ[ζ_n], d = φ(n). A coset x + L is dense in the disk and discrete in ℂ × ℝ^{d−2}, so the
switch graph is a cut-and-project graph with the disk as window. It extends in the **internal space**
of dimension d − 2, which is 2 for n = 5, 8, 10, 12 and 4 for n = 7, 9, 14, 18.

The proofs for the four quadratic orders use a homomorphism ℓ : L → ℤ (a counter) and find heights h
such that every edge from ℓ = h to ℓ = h + 1 is absent or ends in a leaf, after a bounded correction
of ℓ near the rim.

In this section ℓ : L → ℤ is a **surjective** homomorphism; any nonzero one becomes surjective after
division by a constant.

**Proposition 4 [proved].** If φ(n) ≥ 6, then ker ℓ is dense in ℂ for every ℓ, so every level set of ℓ
in x + L is dense in ℂ. If φ(n) = 4 there is an ℓ with ker ℓ not dense.

*Proof.* If G = ker ℓ is not dense, its closure is a proper closed subgroup of ℂ, and there is a
nonzero real-linear f : ℂ → ℝ with f(G) ⊆ ℤ. Since L/G is infinite cyclic, f(L) has rank at most 2. Let
W be the kernel of f on K = ℚ(ζ_n). Then dim W ≥ d − 2. If 0 ≠ w ∈ W, then w⁻¹W ⊆ K ∩ ℝ, because W
lies on the real line ker f, so dim W ≤ d/2. Hence d − 2 ≤ d/2 and d ≤ 4. For d = 4 the values Im v,
v ∈ L, form a group A ℤ + B ℤ of rank 2 for suitable A, B. The coefficient of A is an ℓ whose kernel
has imaginary parts in Bℤ. ∎

**Corollary 5 [proved].** Let φ(n) ≥ 6 and let R be such that some walk x₀, …, x_k of the two-layer
graph stays in the open disk of radius R, with displacements δ_i = x_i − x₀. Then for every offset,
every ε > 0 and every height h there is a walk with the same displacements δ_i which starts within ε
of x₀ at ℓ = h. Consequently:

1. if the walk is a geodesic with 2m + 1 edges, then for every ℓ and every h some edge
   leaving height h is the middle edge of a geodesic with 2m + 1 edges;
2. if a function c with |c| ≤ M is added to ℓ and some such walk has |ℓ(δ_k)| > 2M + 1, then every
   level of ℓ + c is crossed.

*Proof.* The set of starting points that keep the walk in the open disk is open, so Proposition 4 gives
the first statement. For (1), take the middle edge of the geodesic. Some root u has ℓ(u) ≠ 0,
and rotating the walk by a root of unity gives its middle edge the direction u. The translated walk
is still a geodesic for small ε: only finitely many shorter walks have the same total displacement,
each of them leaves the closed disk from x₀, and hence also from nearby points. For (2), a walk
starting at height h, taken upward, goes from at most h + M to at least h + |ℓ(δ_k)| − M, and these
intervals cover every level as h varies. ∎

The proofs for the quadratic orders use a bounded correction and leaf removal together. That case is the
next statement. One **round** of leaf removal deletes all vertices of degree at most 1.

**Proposition 6 [proved].** Let φ(n) ≥ 6. For all ℓ, m and M there is R' < r_c(n)/2 such that for
R' < R ≤ r_c(n)/2, every function c with |c| ≤ M, every offset and every height t, some edge of the
two-layer graph that survives m rounds of leaf removal crosses the level t of ℓ + c. For m = 0 and c = 0
this holds for every R > 1/2.

*Proof.* Put R_c = r_c(n)/2. The case m = 0, c = 0 is Corollary 5 (1) for a single edge, which lies in
the open disk for suitable endpoints as soon as R > 1/2.

(a) *Clusters become arbitrarily large below R_c.* The radius r_c(n) is attained
(`criticalRadius_mem_infiniteRadii` [Lean]), so there is an infinite cluster C at R_c. Suppose that for
some N all clusters at all R < R_c have at most N points. Take a connected set of N + 1 points of C. Its
least enclosing circle has radius exactly R_c, because a smaller circle could be moved to centre 0, and
translations preserve the steps. The least enclosing circle is unique, so its centre is 0. There are
finitely many shapes of connected (N + 1)-sets up to translation, hence finitely many positions, and C
is finite, a contradiction. Since degrees are at most n, geodesics become arbitrarily long as well.

(b) *They spread along ℓ.* The functionals v ↦ ℓ(ζ^k v) span the dual space of K, because their span is
a nonzero K-subspace of a one-dimensional K-space. So for every B only finitely many v ∈ L satisfy
|ℓ(ζ^k v)| ≤ B for all k. By (a), for R < R_c close to R_c some cluster, after a rotation, contains two
points with |ℓ(v − v')| > B. Raise R slightly, still below
R_c. Then the self-avoiding path that joins them lies in the open disk.

(c) *They survive leaf removal.* Delete the first and last m edges of the path. The rest survives m
rounds, and its ℓ-displacement is more than B − 2m·max|ℓ(u)|, which exceeds 2M + 1 for B large. The path
survives in every larger disk. Now translate the whole path, so that it stays in the open disk and its ends
still protect the shortened part, and prescribe the height at the first vertex of the shortened part
(Corollary 5). The argument for Corollary 5 (2) then shows that the shortened part crosses every level. ∎

**What this excludes and what it does not.** It excludes an argument that blocks the levels of one
counter, with a fixed bounded correction and a fixed number of rounds of leaf removal, for all
r < r_c(n). It does not exclude:

- such an argument at a radius a definite distance below r_c(n), which would still give a lower bound;
- a number of rounds or a correction that grows as r → r_c(n);
- several counters at once, or real-valued functionals instead of homomorphisms to ℤ;
- arguments that the components between levels are finite although the levels are crossed.

The second half of claim B needs a correction. A closed curve can confine a walk only in a plane. The full
internal space for n = 7 has dimension 4, where the enclosing set has dimension 3. Two counters
appear after projecting to one real coordinate, whose values on L have rank φ(n)/2 = 3. This loses
information, and the loss can be measured.

**Shadow graphs.** Keep only y = Im v (or Re v) and the last k steps, and allow a block of k steps when
*some* value of the forgotten coordinate keeps its k + 1 points in the disk. The threshold s_k(n) of
this graph is at most r_c(n) [proved]. It is nondecreasing in k. Its internal space has dimension φ(n)/2 − 1.

*Proof of s_k(n) ≤ r_c(n).* The shadow of an infinite walk can be finite: a walk of the n = 5 critical
interval exchange, turned so that its segment is vertical, takes finitely many values of Re. But let ρ
be an infinite ray without repeated points at some r > r_c(n), and ζ^j ≠ ±1. If the coordinate took
finitely many values on ρ and on ζ^jρ, then ρ would have finitely many points, since the two coordinates
determine a point. So ρ or ζ^jρ has an infinite shadow. One offset y₀ is enough: moving y by η costs at
most η in R, and the values of y in one class are dense. ∎

Estimates [computed, `shadow.cpp`, one offset y₀ = 0.1234, caps 10⁶ to 1.5·10⁷ blocks]:

| n | coordinate | k = 1 | 2 | 4 | 6 | 8 | 12 | 20 | r_c |
|---|---|---|---|---|---|---|---|---|---|
| 5 | Re | **2.148960** | 2.14892 | 2.14887 | | | | | 2.148961 |
| 5 | Im | 1.54336 | 1.70582 | | | | | | 2.148961 |
| 10 | Im | **1.543361** | 1.54331 | 1.54322 | | | | | 1.543362 |
| 8 | Re, Im | 1.70709 | **1.711409** | 1.71119 | | | | | 1.711412 |
| 12 | Re, Im | 1.36600 | **1.376545** | 1.37648 | | | | | 1.376547 |
| 7 | Re | 1.4734 | 1.4734 | 1.5796 | 1.5856 | 1.6090 | 1.6154 | 1.6149 | ≈ 1.62357 |
| 9 | Re | 1.2653 | 1.2693 | 1.3894 | 1.4042 | 1.4042 | 1.4042 | 1.4058 | ≈ 1.40848 |

The entries are finite-size estimates and usually a little low, more so for larger k because a cap
then covers fewer values of y. That is why some rows decrease. They are not upper bounds for s_k(n).

- For the four quadratic orders a one-dimensional problem with memory of one or two steps already
  has the full threshold, to about 3·10⁻⁶, with a suitable coordinate. For n = 5 this is Re. With Im the
  estimates at k = 1, 2, 3 are 1.54336, 1.70582, 1.98837, and the first agrees with r_c(10).
  **Conjecture:** s_1(5) = r_c(5) for Re, s_1(10) = r_c(10) for Im, s_2(8) = r_c(8), s_2(12) = r_c(12).
- For n = 7 and 9 the estimates stay below r_c up to k = 20. For n = 7 they are near 1.6156 at k = 12
  (1.6154 to 1.6156 for two offsets), and nothing up to k = 20 comes near the proved bound 1.621. Blocked
  closed curves in the counter plane exist only below s_k. So we expect, but have not shown, that this
  route gives no better lower bound at moderate memory.

## 3. Invasion percolation computes r_c

Start from a seed and always accept the undecided neighbour x of least |x|. Let m be the limsup of
2|x| over the accepted points.

**Proposition 7 [proved].** Let n = 5 or n ≥ 7. If the invasion never ends, m ≥ r_c(n). For every N, the greatest value
of 2|x| among the first N + 1 accepted points is the least radius at which the seed's cluster has
more than N points.

*Proof.* If m < s < r_c(n), all but finitely many accepted points have 2|x| ≤ s. The accepted set is
connected and vertices have at most n neighbours, so removing finitely many points leaves
finitely many connected pieces, and one is infinite. This contradicts Theorem 3. The
second statement is the usual property of a least-first search. ∎

Equality m = r_c(n) needs the invasion to find the lowest infinite cluster. It is a **[conjecture]**.
In a finite run the reported number is the greatest value accepted after a quarter of the steps. It is
neither an upper nor a lower bound for r_c(n). It can be too low, because of finite size, or too high,
because a lower region was not found.

**Procedure** ([`search.cpp`](../scripts/percolation/search.cpp)). For every n ≤ 100 with an infinite
group take 100 random seeds in ℤ[ζ_n] with 10⁶ steps each, and continue the five lowest runs for 10⁷
more. The estimate is the least continued value. The results, with a late point
of the best run in exact coordinates, are in
[`thresholds.tsv`](../scripts/percolation/data/thresholds.tsv) [computed], and the raw output is in
[`scans.txt`](../scripts/percolation/data/scans.txt). Each scan of 100 seeds is fixed by the number h given
to the random generator:

| orders | h | seeds |
|---|---|---|
| 27, 29, 33, 53 | 1 to 5 | 500 |
| 11, 13, 17, 19, 21, 22, 23, 24, 32, 37, 38, 45, 47, 48, 49, 51, 52, 55, 59, 61, 63, 64, 65, 66, 67, 77, 81, 83, 93, 94, 95, 96, 98 (few seeds near the minimum, or large noise) | 1, 6, 7 | 300 |
| all others | 1 | 100 |


- **Known values.** For n = 5, 8, 10, 12 the estimates are 1.4·10⁻⁵ to 2.4·10⁻⁴ low. For n = 7 the estimate is
  1.623556, against the proved interval (1.621, 1.6235762).
- **No special seed is needed.** From the origin at n = 9, whose own threshold is about 1.42626, the
  accepted values fall back to 1.40848 within 3·10⁶ steps. The paper has 1.408482.
- **The estimates agree with the paper's table for every n ≥ 13**, to 3.6·10⁻⁶, and to 10⁻⁶ except at
  n = 14, 16, 18, 20, 24, 28. This is agreement of two numerical methods, not a proof.
- **Good regions can be rare.** Most seeds lead to a region whose own threshold is higher. The number
  of seeds whose first 10⁶ steps end within 10⁻⁶ of the estimate, out of 500 (about 45 of 100 seeds
  have small finite clusters and drop out):

| n | 27 | 29 | 33 | 53 |
|---|---|---|---|---|
| seeds near the minimum, of 500 | 22 | 12 | 6 | 37 |
| estimate | 1.0526682 | 1.0457306 | 1.0355125 | 1.0139424 |
| paper | 1.052668 | 1.045731 | 1.035512 | 1.013942 |

  So a dozen seeds are too few, and agreement of the two best seeds shows nothing. A lower region that
  500 seeds miss cannot be excluded.

**Exact runs for these four orders.** The starting points are late points of low runs, in ℤ[ζ_n]. The
first two columns come from `tdcsg-orbit`, which counts points of the physical orbit. The last comes
from [`cluster.cpp`](../scripts/percolation/cluster.cpp), which counts points of the switch cluster C
with integer positions in units of 2⁻⁶² and a rounding bound that certifies every decision
([output and starting points](../scripts/percolation/data/clusters.txt)). The two counts are related as follows.

**Proposition 8 [proved].** Let O be the orbit of 2x − 1, let C be the cluster of x, and let 0 ∉ C. Suppose
that no two different points of C have a ratio ω with ωⁿ = 1 ("no rotates").

1. If F is a finite connected subset of C that contains x, then O has at least n|F|/2 points.
2. If C is finite and bipartite, then O has exactly n|C| − |edges of C| points.

Both hypotheses of 2 hold when C is a finite tree.

*Proof.* Give each x' ∈ F a sign ε(x') = ±1, the parity of a path in F from x to x', and call
B(x') = {ε(x')(2ux' − 1) : uⁿ = 1} its block. As in Theorem 1, B(x') ⊆ O. It has n points, since x' ≠ 0, and
lies in the left disk for ε = 1 and in the right disk for ε = −1. Two blocks of the same sign that meet
belong to rotates, hence to the same vertex. So a point lies in at most two blocks, which gives 1.

For 2 the parity is the colour, and the blocks of C cover O by the proof of Theorem 1. A point in two blocks
has the form 2ux' − 1 = −(2u'w − 1), so ux' + u'w = 1. Then w̃ = u⁻¹u'w satisfies x' + w̃ = u⁻¹, so w̃ is a
neighbour of x' and a rotate of w, and w̃ = w. Conversely an edge {x', w} with x' + w = u⁻¹ gives the common
point 2ux' − 1, and only that one. So the shared points correspond to the edges.

A finite tree is bipartite. If it contained x' and ωx' with ω ≠ 1, then multiplication by ω would map C to
itself. An automorphism of finite order of a finite tree fixes a vertex or reverses an edge. The first gives
0 ∈ C. The second gives an edge {v, −v}, whose sum 0 is not a root of unity. ∎

The hypotheses are needed: for n = 5, r = 2.05 and x = 2 − ζ + 2ζ² the cluster has 20 vertices and 20 edges, but
the orbit has 32 points and not 80. `cluster.cpp` tests them. In every run listed there for the ten orders
27, 29, 31, 33, 35, 40, 41, 53, 80, 81 the points found contain no rotates and not 0, so the orbit has at
least n/2 times as many points as the part of the cluster that was explored. In these cases a cap on the
cluster is a stronger test than the same cap on the orbit. For general starting points this fails. In the four finite
cases compared the two programs agree exactly with 2 (n = 27, 29, 33, 53).

| n | exact engine, finite below | exact engine at | cluster search |
|---|---|---|---|
| 27 | 1 892 316 at 1.052668 | 1.0526684: cap 6·10⁷ reached | 364 556 (finite) at 1.0526681; cap 10⁸ reached at 1.0526682 and 1.0526684 |
| 29 | 13 105 at 1.0457304 | 1.045731: cap 4·10⁷ reached | 468 (finite) at 1.0457304; cap 10⁸ reached at 1.0457306 and 1.045731 |
| 33 | 4 942 017 at 1.0355124 | 1.0355125: cap 8·10⁷ reached | 41 690 612 (finite) at 1.03551247; cap 10⁸ reached at 1.03551248 and 1.0355125 |
| 53 | 526 761 at 1.0139423 | 1.0139424: cap 2.5·10⁷ reached | 10 130 (finite) at 1.0139423; cap 10⁸ reached at 1.0139424 |

A cap says nothing about finiteness. The row n = 33 shows why this matters: 10⁻⁸ below a radius where
the cap of 10⁸ is reached, the cluster is finite with more than 4·10⁷ points. The same happens at n = 31,
where all five clusters tried are finite at 1.0401585, with 2.9·10⁶ to 1.1·10⁷ points, and reach the cap
of 5·10⁷ at 1.040159. The estimate from 10⁷ steps, 1.0401583, is therefore too low, by up to 7·10⁻⁷.
The orders 35, 40, 41, 80, 81 are treated in [`large-n-table.md`](computations/large-n-table.md).

**What this says about the table.** A cap at the upper end of the rounding interval of an entry is evidence
that r_c(n) is not above the interval. It says nothing about the lower side. That r_c(n) is not below the
interval is proved for n = 33, 80 and 81, because r_c(n) ≥ g(n) and g(n) lies in the interval. For other
orders it rests on searches that found nothing lower.

## 4. What sets the size of r_c(n) − g(n) (claim C)

Regressions of log(r_c(n) − g(n)) on log n and one more predictor, using the estimates of Section 3
instead of the table ([`fit.py`](../scripts/percolation/fit.py),
[output](../scripts/percolation/data/fit.txt)) [computed]. LOO is the leave-one-out error of the
logarithm, and "forward" is the error for n = 45..100 after fitting n ≤ 44. **Noisy** orders are those
where the distance to the second-best seed, or the change on continuing the run, exceeds a third of the
gap: n = 59, 61, 64, 67, 81, 83, 94, 95, 96. The last two columns leave them out.

| second predictor | R², 7..44 | R², 7..100 | LOO, 7..100 | forward | R², not noisy | forward, not noisy |
|---|---|---|---|---|---|---|
| none | 0.773 | 0.872 | 1.639 | 1.785 | 0.888 | 1.356 |
| log φ(n)/n | 0.873 | 0.902 | 1.447 | 1.713 | 0.913 | 1.459 |
| n even | 0.865 | 0.894 | 1.501 | 1.778 | 0.912 | 1.430 |
| n even, 4∣n, 3∣n | 0.878 | 0.903 | 1.473 | 1.724 | 0.921 | 1.376 |
| log σ(n)/n (sum of divisors) | 0.875 | 0.900 | 1.464 | 1.771 | 0.913 | 1.488 |
| n ≡ 4 mod 8 | 0.823 | 0.907 | 1.399 | **1.483** | 0.922 | **1.053** |
| n ≡ 4 mod 8, and log φ(n)/n | 0.886 | **0.920** | **1.310** | 1.550 | **0.932** | 1.284 |

The coefficient of log φ(n)/n, with standard error and t-value (coefficient divided by standard error;
beyond about 2 counts as significant). In brackets, the 5% to 95% range of t when every threshold is
redrawn within its noise and moved up by as much as 7·10⁻⁷, the largest bias seen above:

| given log n and | 7..44 | 7..100 | 7..100, not noisy |
|---|---|---|---|
| nothing else | −2.65 ± 0.51, t = −5.2 | −1.95 ± 0.37, t = −5.3 [−5.7, −4.3] | −1.75 ± 0.36, t = −4.9 |
| n ≡ 4 mod 8 | −2.27 ± 0.52, t = −4.3 | −1.39 ± 0.36, t = −3.9 [−4.4, −3.0] | −1.19 ± 0.34, t = −3.5 |
| n even | −1.80 ± 1.01, t = −1.8 | −1.85 ± 0.72, t = −2.6 [−2.6, −1.5] | −1.07 ± 0.68, t = −1.6 |
| n even, 4∣n, 3∣n | −2.31 ± 2.31, t = −1.0 | −2.08 ± 1.52, t = −1.4 [−1.7, −0.5] | −0.52 ± 1.42, t = −0.4 |

- **φ(n) is not separable from divisibility by 2, 3 and 4.** log φ(n)/n is a sum over the primes
  dividing n, and log n with the three flags determines it to R² = 0.94. Given the flags, its coefficient is
  consistent with 0 and equally with its value without them. The data neither show nor exclude an
  effect of φ(n) beyond the flags.
- **Given only n ≡ 4 mod 8, φ(n) stays significant**, in both ranges and under the noise.
- **Among odd n there is no evidence for an effect**: −0.90 ± 0.95. That is also consistent with a
  substantial one. Among even n, φ(n) is significant given n ≡ 4 mod 8 (t = −3.4).
- **This is not evidence for the internal dimension.** The sum of divisors does as well as φ(n).
- **The table's own gaps** give R² = 0.913 with φ(n) and 0.806 without, for the 37 orders with n ≤ 44 and
  gap above 2·10⁻⁶. The figures here are lower for n ≤ 44 because n = 33, with gap 4·10⁻⁷, is included.
- **The orders p and 2p** (p an odd prime) have the same field, φ and internal dimension, but not the same
  n. The size law alone predicts a ratio of gaps of about 77, and the fit with φ(n)/n about 21. The
  geometric mean of the 13 ratios for p = 5, …, 47 is 32. So this comparison does not count against an
  effect of φ(n) at fixed n. It shows that φ(n) alone does not determine the gap, which is clear from
  the dependence on n. The ratios run from 1 to about 670, so much of the variation is unexplained.

**What does organise the data.** Put κ(n) = (r_c(n) − g(n)) n⁶ / (256π⁶). The constant is the
leading term of the origin's second threshold r₁ for n ≡ 4 mod 8
([`engine.md`](engine.md), result (ii)). For the twelve orders 12, 20, …, 100 κ(n) lies between 1.07
and 2.12. For the other n ≥ 31 it lies between 0.0014 and 1.06. The separation is narrow (1.053 at n = 42
against 1.07 at n = 76), and it fails for smaller n: κ(24) = 4.2 and κ(30) = 2.9 exceed the whole
family. With these exceptions, the proved bound O(n⁻⁶)
([`long-lens-returns.md`](critical-radius/long-lens-returns.md)) appears to have the right order along n ≡ 4 mod 8.
**Conjecture:** r_c(n) ≥ r₁(n) for n ≡ 4 mod 8, so that r_c(n) − g(n) ≥ (256π⁶ + o(1)) n⁻⁶ there. One
order n ≡ 4 mod 8 with an infinite orbit below r₁(n) would refute it. All twelve estimates are above
r₁(n) = √(25 − 20cos θ − 16cos 2θ + 16cos 3θ − 4cos 4θ), θ = 2π/n, and some are very close: the
excess is 1.0·10⁻⁷, 1.2·10⁻⁷ and 4·10⁻⁸ for n = 76, 84, 92, where the whole gap is 1.4·10⁻⁶, 8.2·10⁻⁷ and
4.5·10⁻⁷. This indicator is also the best single predictor over the full range, although it was
suggested by earlier notes on this family and not chosen blind.

## 5. Predictions that could have failed (claim D)

**Uniqueness of the infinite cluster.** Two steps change x by a difference of roots of unity. So x + a
and x + b with a, b ∈ L can be joined by an even walk only if a − b ∈ (1 − ζ_n)L. This ideal has index
p if n is a power of a prime p, and index 1 otherwise. **Conjecture:** for n = 5 or
n ≥ 7, every r > r_c(n) and every x the coset x + (1 − ζ_n)L meets exactly one infinite cluster.

Test [computed, [`unique.cpp`](../scripts/percolation/unique.cpp),
[output](../scripts/percolation/data/unique.txt)]: take up to 600 seeds in one class, keep
those whose cluster reaches 10⁶ points, and grow these together. In every run that had at least two
large seeds (n = 5, 7, 8, 9, 10, 12, r − r_c from 3·10⁻⁴ to 3·10⁻²) all of them merged, usually within
a few thousand points and in these runs always within 1.4·10⁵. No run left two classes. Seeds came from offsets
0.1234 + 0.0567i (up to 4 differences of roots) and 0.31 + 0.0567i (up to 300). The runs for n = 12
with r − r_c ≤ 3·10⁻³ and for n = 9 with r − r_c ≤ 10⁻³ had at most one large seed and test nothing.
The referee's runs, with separate code and wider seeds, fill these cases and go closer to r_c: one class
for n = 7 at + 10⁻⁴ (30 large seeds, last merge at 1.4·10⁶ points), n = 9 at + 3·10⁻⁴ and + 10⁻³, and
n = 12 at + 3·10⁻⁴. Small separate invariant regions could be missed.

This is not a formal consequence of known results: the uniqueness theorems for random percolation
use independence, and there is none here.

**Exponents.** Let D_j be the largest extent of a cluster in the internal plane of ζ ↦ ζ^j at
distance δ below the threshold.

- *Extents.* The written proof for n = 5 gives D = O(1/δ). Sampled clusters give slopes 0.95, 0.94,
  0.97, 0.94 for n = 5, 8, 10, 12 [computed]. For n = 7, scaling by the unit u of
  [`rank-conjecture.md`](computations/rank-conjecture.md) predicts exponents 0.43 and 0.57 in the two planes, with
  sum 1 because u has norm ±1. A fit over 4·10⁻⁵ ≤ δ ≤ 4·10⁻³ from random seeds gives 0.43 and 0.56.
  The guess that the product of all D_j grows like 1/δ for every n is not established: the slopes
  are 1.03 (n = 7), 1.17 (9), 1.19 (11), 1.17 (13), 0.74 (14), 1.16 (15), 1.11 (16), 1.23 (18),
  with visible steps. ([data](../scripts/percolation/data/scaling.txt))
- *Sizes.* The orbit-size factors per period in [`engine.md`](engine.md) and
  [`rank-conjecture.md`](computations/rank-conjecture.md) give size exponents log(factor)/log(unit):

| n | 5 | 10 | 8 | 12 | 7 |
|---|---|---|---|---|---|
| exponent | 1.80 | 1.89 | 1.91 | 1.67 | 1.60 |

  A size exponent that depends only on the internal dimension is **[refuted, computed]**. Orders 5
  and 10 even share the field and the scaling unit φ³, with factors 13.5 and 15.4.

## 6. Related work

Only sources that were opened are listed (abstracts, except where noted).

- A. Hof, [Percolation on Penrose tilings](https://www.cambridge.org/core/product/E51D837CFA4DC76BBB43672FB4E1A0B0)
  (1998): for random site percolation on almost all Penrose tilings two definitions of the critical
  probability agree, and there are almost surely 0 or 1 infinite clusters. Theorem 3 and the
  uniqueness conjecture are the analogues without randomness.
- A. Ya. Maltsev, [On the level lines of two-layer symmetric potentials](https://arxiv.org/html/2501.15867v1)
  (2025, text consulted) and [On the Novikov problem for dihedral symmetry potentials](https://arxiv.org/abs/2505.07657)
  (2025): quasiperiodic functions on a plane with open level lines at a single level. The first bounds
  the size of closed level lines by |c − c₀|^(−1−ε) for almost all angles and contrasts this with the
  exponent 4/3 of random percolation. The extents for φ(n) = 4 above show the same exponent 1. This is
  the closest existing theory found, for internal dimension 2.
- W. P. Hooper, [Renormalization of polygon exchange maps arising from corner percolation](https://arxiv.org/abs/1105.6137):
  a deterministic percolation model and a family of piecewise isometries studied by renormalization.
- W. Bock and M. Damron, [The acceptance profile of invasion percolation at p_c in two dimensions](https://ar5iv.labs.arxiv.org/html/1904.08893)
  (text consulted): the definition of invasion percolation used in Section 3, for random weights.

No earlier treatment of a deterministic threshold in the window radius of a cut-and-project graph
was found in this brief search.

## 7. Commands

```sh
cd scripts/percolation
for f in search cluster invade shadow unique scaling; do clang++ -O3 -march=native -std=c++17 -o $f $f.cpp; done
./search scan 33 1.039063200 100 1e6 5 1e7 1                  # 100 seeds; the last argument is h
python3 collect.py data/paper-table.txt data/scans.txt > thresholds.tsv
python3 fit.py data/thresholds.tsv                            # needs numpy
python3 cluster_input.py 33 1.0355125 -18,23,… | ./cluster 1e8     # points in data/clusters.txt
tdcsg-orbit orbit -n 33 --r 1.0355125 --start pow:-37,46,… --cap 80000000   # physical point z = 2x − 1
./invade 9 3e6 1.479 h 0 1                                    # invasion from the physical origin
./shadow 5 1 1.5e7 2.1576 re 0.1234 1                         # Section 2; "im" for the other coordinate
./unique 7 1.633576 0.31 0.0567 300 600 1e6 2e7 11            # Section 5
./scaling 7 1e7 1.6859314 -0.6312953465454236 0.3252812343570408 5 100 3e6 1.6235761
```

`perc.cpp` is a small breadth-first counter for the origin, kept as a cross-check. It adds 10⁻¹² to R.
`scaling` measures δ from the estimate printed in its first line. For n = 11, 13 and 14 this is above
the best estimate of r_c(n), so those rows describe the threshold of the region the seed found. As a
check of the floating-point code, the invasion from the origin at n = 7 reproduces the exact threshold
r² = 2.6359548470 of [`rank-conjecture.md`](computations/rank-conjecture.md) to all ten decimals printed.

## 8. Next steps

1. Prove uniqueness, or find two disjoint infinite clusters in one class.
2. Prove that the one-step shadow of n = 5 or 10 has threshold r_c. That would give a shorter
   finiteness proof, with a single real coordinate and no leaf argument.
3. Find a way to certify an infinite cluster for one n ≥ 31. No finite search can.
4. For n ≡ 4 mod 8, attempt r_c(n) ≥ r₁(n), beginning with n = 20.
