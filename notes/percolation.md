# The critical radius as a percolation threshold

Authors: Eric Vergo, Claude

**Question.** Is it useful to read r_c(n) as the threshold at which a graph acquires an infinite
cluster, and does the dimension of the internal space explain the size of r_c(n)?

**Answer.** The threshold statement is an exact theorem, once the graph is chosen correctly, and it
gives a practical algorithm that estimates r_c(n) for every n without knowing a good seed. The
dimension does not explain the size of r_c(n). It does explain why the finiteness proofs for
n = 5, 8, 10, 12 do not carry over to other orders.

Labels: **[Lean]** machine-checked, **[proved]** written proof below (not refereed), **[computed]**
floating-point computation, **[conjecture]**, **[refuted]**. All computations here use 64-bit linear
hashes of exact coordinates and double-precision positions. "Exhausted" means a search ended by
itself. "Cap" means it was stopped, and nothing is claimed about finiteness.

| Claim | Verdict |
|---|---|
| A. Group infinite ⇔ infinite cluster | [Lean] for the switch graph. [refuted] for `NormalizedStep` at odd n, where the threshold is r_c(2n) |
| B. One counter for φ(n) = 4, closed curves for φ(n) = 6 | [proved] that barriers at the levels of one counter cannot exist for φ(n) ≥ 6. The internal space has dimension φ(n) − 2, so curves suffice only after a projection. Bounded-memory curves give at most about 1.6155 for n = 7 [computed], below the known 1.621 |
| C. φ(n) explains r_c(n) − g(n) | [refuted] as a statement about φ(n). It stands in for parity and divisibility by small numbers |
| D. Sharper predictions | Same threshold for every offset [Lean]. One infinite cluster per class [conjecture, passed every test]. Invasion finds r_c [computed]. Size exponents universal in the dimension [refuted, computed] |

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
its negative for every x' ∈ C, and |C| is at most twice the size of the orbit. ∎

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

**Theorem 3 [Lean].** Below r_c(n) every cluster is finite. Above r_c(n) every dense set of points
contains one with an infinite cluster. For n ≥ 7 every translate x + ℤ[ζ_n] contains one.
[`finite_switchCluster_of_lt_criticalRadius`, `exists_mem_infinite_switchCluster_of_dense`,
`exists_infinite_switchCluster_add_adjoin`](../TDCSG/CriticalRadius/SwitchGraph.lean)

The proof is that an infinite cluster of x at R gives one for y at R + |x − y|. So the threshold is
the same for every offset, and only at r = r_c(n) itself does the offset matter. A single *seed* can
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

**Proposition 4 [proved].** Let ℓ : L → ℤ be a nonzero homomorphism. If φ(n) ≥ 6, then ker ℓ is dense
in ℂ, so every level set of ℓ in x + L is dense in ℂ. If φ(n) = 4 there is an ℓ with ker ℓ
not dense.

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

1. if the walk is a geodesic with 2m + 1 edges, then for every nonzero ℓ and every h some edge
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

A middle edge as in (1) survives m rounds of removing leaves.

Near r_c(n) from below the clusters, and so the geodesics, become arbitrarily long. So the
blocking used for the quadratic orders, even with any fixed number of rounds of leaf removal, has no
analogue at φ(n) ≥ 6. This makes the first half of claim B precise.

The second half needs a correction. A closed curve can confine a walk only in a plane. The full
internal space for n = 7 has dimension 4, where the enclosing set has dimension 3. Two counters
appear after projecting to one real coordinate, whose values on L have rank φ(n)/2 = 3. This loses
information, and the loss can be measured.

**Shadow graphs.** Keep only y = Im v (or Re v) and the last k steps, and allow a block of k steps when
*some* value of the forgotten coordinate keeps its k + 1 points in the disk. Every infinite walk
has an infinite shadow, so the threshold s_k(n) of this graph is at most r_c(n) [proved]. It is
nondecreasing in k. Its internal space has dimension φ(n)/2 − 1. Estimates [computed, `shadow.cpp`,
one offset y₀ = 0.1234, caps 10⁶ to 1.5·10⁷ blocks]:

| n | coordinate | k = 1 | 2 | 4 | 6 | 8 | 12 | 20 | r_c |
|---|---|---|---|---|---|---|---|---|---|
| 5 | Re | **2.148960** | 2.14892 | 2.14887 | | | | | 2.148961 |
| 10 | Im | **1.543361** | 1.54331 | 1.54322 | | | | | 1.543362 |
| 8 | Re, Im | 1.70709 | **1.711409** | 1.71119 | | | | | 1.711412 |
| 12 | Re, Im | 1.36600 | **1.376545** | 1.37648 | | | | | 1.376547 |
| 7 | Re | 1.4734 | 1.4734 | 1.5796 | 1.5856 | 1.6090 | 1.6154 | 1.6149 | ≈ 1.62357 |
| 9 | Re | 1.2653 | 1.2693 | 1.3894 | 1.4042 | 1.4042 | 1.4042 | 1.4058 | ≈ 1.40848 |

The entries are finite-size estimates and usually a little low, more so for larger k because a cap
then covers fewer values of y. That is why some rows decrease.

- For the four quadratic orders a one-dimensional problem with memory of one or two steps already
  has the full threshold, to about 3·10⁻⁶. **Conjecture:** s_1(5) = r_c(5), s_1(10) = r_c(10),
  s_2(8) = r_c(8), s_2(12) = r_c(12).
- For n = 7 and 9 the one-coordinate shadow stays below r_c up to k = 20. Blocked closed curves
  exist in the counter plane below s_k, but for n = 7 they give at most about 1.6155, less than the
  proved bound 1.621. So this is not a route to a better lower bound at moderate memory.

## 3. Invasion percolation computes r_c

Start from a seed and always accept the undecided neighbour x of least |x|. Let m be the limsup of
2|x| over the accepted points.

**Proposition 6 [proved].** If the invasion never ends, m ≥ r_c(n). For every N, the greatest value
of 2|x| among the first N + 1 accepted points is the least radius at which the seed's cluster has
more than N points.

*Proof.* If m < s < r_c(n), all but finitely many accepted points have 2|x| ≤ s. The accepted set is
connected and vertices have at most n neighbours, so removing finitely many points leaves
finitely many connected pieces, and one is infinite. This contradicts Theorem 3. The
second statement is the usual property of a least-first search. ∎

Equality m = r_c(n) needs the invasion to find the lowest infinite cluster. It is a **[conjecture]**.
In a finite run the reported number is the greatest value accepted after a quarter of the steps. It
can be too low, because of finite size, or too high, because a lower region was not found yet.

Estimates for all n ≤ 100 with 10⁷ or 3·10⁷ steps and 12 seeds per order (4 for n = 5; seeds with
small finite clusters drop out) are in
[`thresholds.tsv`](../scripts/percolation/data/thresholds.tsv) [computed]. A run takes seconds.

- **Known values.** For n = 5, 8, 10, 12 the least estimates are 9·10⁻⁵ to 2.3·10⁻⁴ low. For n = 7 the
  estimate is 1.623568, against the proved interval (1.621, 1.6235762].
- **No special seed is needed.** From the origin at n = 9, whose own threshold is about 1.42626, the
  accepted values fall back to 1.40848 within 3·10⁶ steps. The paper has 1.408482.
- **The paper's table is confirmed for most n.** For n ≥ 13, apart from the four orders below, the
  difference is at most 5·10⁻⁶, and at most 10⁻⁶ for all but eight orders. So
  the doubts in [`large-n-table.md`](large-n-table.md) about n = 31, 35, 40, 41 and 80, 81 are answered:
  the estimates 1.0401585, 1.0316472, 1.0243522, 1.0231740, 1.0061465, 1.0059963 agree with the table.
- **Exceptions.** The estimates are higher at n = 27 (1.0527010 against 1.052668), 29 (1.0457486
  against 1.045731), 33 (1.0355235 against 1.035512) and 53 (1.0139457 against 1.013942). The two best
  seeds agree to 2·10⁻⁹ for n = 33 and to 1.2·10⁻⁸ for n = 27, but to only 7·10⁻⁶ for n = 29. Two runs with
  2·10⁸ steps gave higher values (1.0355252 for n = 33, 1.0527095 for n = 27), so single runs do get
  stuck. Either these four table entries are too low, or the lower clusters are too rare for these
  runs. This is not settled.

## 4. What sets the size of r_c(n) − g(n) (claim C)

Regressions of log(r_c(n) − g(n)) on log n and one more predictor, using the estimates of Section 3
instead of the table ([`fit.py`](../scripts/percolation/fit.py),
[output](../scripts/percolation/data/fit.txt)) [computed]. LOO is the leave-one-out error, and
"forward" is the error for n = 45..100 after fitting n ≤ 44.

| second predictor | R², 7..44 | R², 7..100 | LOO, 7..100 | forward |
|---|---|---|---|---|
| none | 0.811 | 0.891 | 1.489 | 1.756 |
| log φ(n) | 0.911 | 0.920 | 1.287 | 1.666 |
| n even | 0.890 | 0.914 | 1.331 | 1.668 |
| n even, 4∣n, 3∣n | 0.914 | 0.924 | 1.281 | 1.631 |
| log σ(n) (sum of divisors) | 0.913 | 0.920 | 1.294 | 1.707 |
| n ≡ 4 mod 8 | 0.858 | **0.923** | **1.255** | **1.471** |

- The reported figures 0.913 and 0.806 are reproduced from the table and survive with
  independent thresholds, so they are not an artefact of the table.
- They are not evidence for φ(n). The sum of divisors does as well, and so do three divisibility
  flags. Given those flags, shuffling φ(n)/n within residue classes gives p = 0.21 (n ≤ 44) and 0.34
  (n ≤ 100). Among odd n alone φ adds nothing (R² 0.912 to 0.915, p = 0.18). Among even n a weak
  effect remains (p = 0.05 given the flags).
- **Direct test.** The orders p and 2p (p an odd prime) have the same field, φ and internal dimension.
  Their gaps are 4.1·10⁻² and 1.5·10⁻² at 7 and 14, 1.2·10⁻² and 1.9·10⁻⁴ at 11 and 22, and
  4.1·10⁻⁴ and 1.6·10⁻⁶ at 23 and 46. Among 13 primes the ratio runs from about 1 to more than 300.
  The dimension does not determine the size.

**What does organise the data.** Put κ(n) = (r_c(n) − g(n)) n⁶ / (256π⁶). The constant is the
leading term of the origin's second threshold r₁ for n ≡ 4 mod 8
([`engine.md`](engine.md), result (ii)). For the eleven orders 20, 28, …, 100 κ(n) lies between 1.07
and 2.12. For all other n ≥ 31 it lies between 0.0017 and 1.06. So the proved bound O(n⁻⁶)
([`long-lens-returns.md`](long-lens-returns.md)) appears to have the right order along n ≡ 4 mod 8.
**Conjecture:** r_c(n) ≥ r₁(n) for n ≡ 4 mod 8, so that r_c(n) − g(n) ≥ (256π⁶ + o(1)) n⁻⁶ there. One
order n ≡ 4 mod 8 with an infinite orbit below r₁(n) would refute it. All twelve estimates are above
r₁(n) = √(25 − 20cos θ − 16cos 2θ + 16cos 3θ − 4cos 4θ), θ = 2π/n, and some are very close: the
excess is 1.0·10⁻⁷, 1.2·10⁻⁷ and 4·10⁻⁸ for n = 76, 84, 92, where the whole gap is 1.4·10⁻⁶, 8.2·10⁻⁷ and
4.5·10⁻⁷. This indicator is also the best single predictor in the table above, although it was
suggested by earlier notes on this family and not chosen blind.

## 5. Predictions that could have failed (claim D)

**Uniqueness of the infinite cluster.** Two steps change x by a difference of roots of unity. So x + a
and x + b with a, b ∈ L can be joined by an even walk only if a − b ∈ (1 − ζ_n)L. This ideal has index
p if n is a power of a prime p, and index 1 otherwise. **Conjecture:** for every r > r_c(n) and every x
the coset x + (1 − ζ_n)L meets exactly one infinite cluster.

Test [computed, [`unique.cpp`](../scripts/percolation/unique.cpp),
[output](../scripts/percolation/data/unique.txt)]: take up to 600 seeds in one class, keep
those whose cluster reaches 10⁶ points, and grow these together. In every run that had at least two
large seeds (n = 5, 7, 8, 9, 10, 12, r − r_c from 3·10⁻⁴ to 3·10⁻²) all of them merged, usually within
a few thousand points and always within 1.4·10⁵. No run left two classes. Seeds came from offsets
0.1234 + 0.0567i (up to 4 differences of roots) and 0.31 + 0.0567i (up to 300). The runs for n = 12
with r − r_c ≤ 3·10⁻³ and for n = 9 with r − r_c ≤ 10⁻³ had at most one large seed and test nothing.
Small separate invariant regions could be missed.

This is not a formal consequence of known results: the uniqueness theorems for random percolation
use independence, and there is none here.

**Exponents.** Let D_j be the largest extent of a cluster in the internal plane of ζ ↦ ζ^j at
distance δ below the threshold.

- *Extents.* The written proof for n = 5 gives D = O(1/δ). Sampled clusters give slopes 0.95, 0.94,
  0.97, 0.94 for n = 5, 8, 10, 12 [computed]. For n = 7, scaling by the unit u of
  [`rank-conjecture.md`](rank-conjecture.md) predicts exponents 0.43 and 0.57 in the two planes, with
  sum 1 because u has norm ±1. A fit over 4·10⁻⁵ ≤ δ ≤ 4·10⁻³ from random seeds gives 0.43 and 0.56.
  The guess that the product of all D_j grows like 1/δ for every n is not established: the slopes
  are 1.03 (n = 7), 1.17 (9), 1.19 (11), 1.17 (13), 0.74 (14), 1.16 (15), 1.11 (16), 1.23 (18),
  with visible steps. ([data](../scripts/percolation/data/scaling.txt))
- *Sizes.* The orbit-size factors per period in [`engine.md`](engine.md) and
  [`rank-conjecture.md`](rank-conjecture.md) give size exponents log(factor)/log(unit):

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
for f in invade shadow unique scaling; do clang++ -O3 -march=native -std=c++17 -o $f $f.cpp; done
./invade 9 3e6 1.479 h 0 1                                    # invasion from the physical origin
mkdir -p out; ./run_invade.sh ./invade data/paper-table.txt out 33 3e7 1    # one random seed
python3 collect.py out data/paper-table.txt > thresholds.tsv  # seeds 0..3 at 3e7, 4..11 at 1e7
python3 fit.py data/thresholds.tsv                            # needs numpy
./shadow 5 1 1.5e7 2.1576 re 0.1234 1                         # Section 2; "im" for the other coordinate
./unique 7 1.633576 0.31 0.0567 300 600 1e6 2e7 11            # Section 5
./scaling 7 1e7 1.6859314 -0.6312953465454236 0.3252812343570408 5 100 3e6 1.6235761
```

`scaling` measures δ from the estimate printed in its first line. For n = 11, 13 and 14 this is above
the best estimate of r_c(n), so those rows describe the threshold of the region the seed found. As a
check of the floating-point code, the invasion from the origin at n = 7 reproduces the exact threshold
r² = 2.6359548470 of [`rank-conjecture.md`](rank-conjecture.md) to all ten decimals printed.

## 8. Next steps

1. Prove uniqueness, or find two disjoint infinite clusters in one class.
2. Prove that the one-step shadow of n = 5 or 10 has threshold r_c. That would give a shorter
   finiteness proof, with a single real coordinate and no leaf argument.
3. Settle n = 27, 29, 33, 53 with the exact engine: rerun the best seeds found here, and search the
   points of ℤ[ζ_n] at the table radius.
4. For n ≡ 4 mod 8, attempt r_c(n) ≥ r₁(n), beginning with n = 20.
