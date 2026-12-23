# Referee report: the critical radius as a percolation threshold

Authors: Claude

Reviewed: [`percolation.md`](../percolation.md),
[`SwitchGraph.lean`](../../TDCSG/CriticalRadius/SwitchGraph.lean) and `scripts/percolation/`. The
referee did not write any of these.

## Verdict

- **Claim A (equivalence) holds.** The graph is right for odd and even n, the Lean statements say what
  the prose says apart from one dropped hypothesis (finding 8), and the numbers agree.
- **Claim B holds near r_c(n) only.** Proposition 4 and Corollary 5 are correct after small repairs. The
  summary drops the condition on R, and the text does not prove the combined case it then uses. Both
  gaps can be closed; a proof is given in finding 5.
- **Claim C: "refuted" is the wrong word.** The data show that an effect of φ(n) cannot be separated
  from divisibility by 2, 3 and 4. They do not show that it is absent.
- **The four exceptions n = 27, 29, 33, 53 are settled numerically, in favour of the 2023 table.** Lower
  clusters exist at the table values. The note's estimates for these orders are too high.
- **The uniqueness conjecture survived harder tests than the note's.**

## Findings: wrong

**1. Section 3, "Exceptions", and four rows of `thresholds.tsv`. Wrong values; the hedge was right.**
With 100 random seeds of only 10⁶ steps each (and 60 more for n = 27 and 33), the lowest runs return to
the table. From a late point of such a run, a plain breadth-first search at a fixed radius gives:

| n | table | note | radius searched | cluster size reached |
|---|---|---|---|---|
| 27 | 1.052668 | 1.0527010 | 1.0526685 | 10⁸ (cap) |
| 29 | 1.045731 | 1.0457486 | 1.0457314 | 5·10⁷ (cap); finite, 11 818 932, at 1.0457309 |
| 33 | 1.035512 | 1.0355235 | 1.0355125 | 10⁸ (cap) |
| 53 | 1.013942 | 1.0139457 | 1.0139424 | 3·10⁷ (cap) |

The good regions are rare: 1 seed in 100 for n = 29, 1 in 160 for n = 33 (one hit in the batch of 60,
none in the batch of 100), 9 in 100 for n = 53 and 13 in 160 for n = 27. So 7 to 9 seeds
were too few, and agreement of the two best seeds to 2·10⁻⁹ (n = 33) was not evidence. The same effect,
smaller, explains the positive differences above 10⁻⁶ at n = 17, 22, 32 and 48: the best of 100 short
runs are 1.1275091, 1.0781613, 1.0377412 and 1.0169678, all at the table value. A cap is not a proof of
an infinite cluster, so this is evidence, not a bound.

**2. Table row C and Section 4, "[refuted] as a statement about φ(n)". Wrong label.** See also 6 and 7.
- log(φ(n)/n) is determined to R² = 0.94 (n ≤ 100) by log n and the three flags, since φ(n)/n is itself
  a product over the primes dividing n. A test given the flags has almost no power.
- Given the flags the φ coefficient is −1.29 with standard error 1.33 (n ≤ 100) and −2.24 ± 1.83
  (n ≤ 44). These are consistent with 0 and equally with the full unadjusted values −1.90 and −2.53.
- Given the note's own best predictor, n ≡ 4 mod 8, φ stays significant: −1.37 ± 0.31, t = −4.4
  (n ≤ 100) and −2.18 ± 0.41, t = −5.3 (n ≤ 44). The note does not report this.
- With finding 1 corrected these conclusions do not change (t = −4.4 for both ranges; −1.43 ± 1.39 given
  the flags). Among odd n the coefficient is −0.94 ± 0.94.

Supported wording: "not separable from divisibility by 2, 3 and 4 in these data; no evidence for an
effect among odd n; φ(n) is not evidence for a role of the internal dimension". The sentence in the
Answer, "The dimension does not explain the size", needs the same change.

**3. Section 2, "Every infinite walk has an infinite shadow". False; the conclusion s_k(n) ≤ r_c(n) is
true.** A step x ↦ u − x keeps the direction of a segment. At n = 5, r = r_c(5), take a point of the
critical segment E′E, turned so that the segment is vertical. A walk that follows the interval exchange
stays on finitely many vertical lines, so Re takes finitely many values and its Re-shadow, the one used
for n = 5, is finite. Computed: with only 11 values of Re allowed the component still has at least
300 000 points (search stopped).

*Repair.* Let ρ be a non-backtracking infinite ray in an infinite cluster at r ≤ r_c + ε. If the
coordinate took finitely many values on ρ and also on ζ^jρ, with ζ^j ≠ ±1, then ρ would have finitely
many points. So the shadow of ρ or of ζ^jρ is infinite. A single offset y₀ suffices for thresholds,
because moving y by η costs at most η in R and the values available from y₀ are dense.

**4. Section 2 and table row B, "at most about 1.6155 for n = 7". Not supported as an upper bound.**
The entries are finite-run estimates which the note itself calls "usually a little low". They cannot
bound s_k(7) from above. s₂₀ ≥ s₁₂ holds, yet the table has 1.6149 below 1.6154. With the authors'
program and offset 0.0271 the k = 12 estimate is 1.61494, 1.61555, 1.61557 at 1, 6 and 15 million
blocks. The honest statement is "estimates near 1.6156 at k = 12, no sign of 1.621 up to k = 20". The
sentence "So this is not a route to a better lower bound at moderate memory" is an expectation.

## Findings: gap

**5. Corollary 5, its use, and table row B "[proved] that barriers at the levels of one counter cannot
exist for φ(n) ≥ 6".** Four points.
- *The condition on R is lost in the table.* With no leaf removal the statement holds for every R > 1/2.
  With m rounds it holds only when R is large enough for the walk in (1), that is for R in some interval
  (R_m, R_c]. So a leaf-stripping barrier can still exist at a smaller radius, and such an argument
  could still prove a bound below r_c(n). What is excluded is one fixed number of rounds that works for
  all r < r_c(n).
- *"Near r_c(n) from below the clusters become arbitrarily long" is asserted without proof.*
- *The combined case is missing.* (1) treats leaf removal without a correction, (2) a correction without
  leaf removal. The proofs for n = 5, 8, 10, 12 use both at once, and the concluding sentence is about
  them. (2) also assumes a walk with |ℓ(δ_k)| > 2M + 1 without showing that one exists.
- *Scope.* Only levels of one homomorphism L → ℤ are covered, with a bounded correction and a fixed
  number of rounds. Several counters, real-valued functionals, or arguments that components between
  levels are finite are not covered. "Has no analogue" should say this.

*Proof that closes the second and third points.* Use the two-layer graph, which translations preserve,
and put R_c = r_c(n)/2. The radius r_c(n) is attained (`criticalRadius_mem_infiniteRadii`), so there is
an infinite cluster C at R_c.

(a) For every N some R < R_c has a cluster with more than N points. Otherwise every connected set of
N + 1 points of C has least enclosing circle of radius exactly R_c, since a smaller one could be moved to
centre 0. The least enclosing circle is unique, so its centre is 0. There are finitely many shapes of
connected (N + 1)-sets up to translation, hence finitely many positions, and C is finite, a contradiction.

(b) Let ℓ ≠ 0. The functionals ℓ(ζ^k ·) span the dual of K. So for each B only finitely many v ∈ L have
|v| ≤ 2R_c and |ℓ(ζ^k v)| ≤ B for all k. By (a), for R < R_c close to R_c some cluster, after a
rotation, contains two points with |ℓ(v − v′)| > B. Raising R slightly to a value that is not the norm of
a vertex puts the joining self-avoiding path in the open disk.

(c) Delete the first and last m edges of that path. The rest survives m rounds of leaf removal and its
ℓ-displacement exceeds B − 2m·max|ℓ(u)|. For B large this is more than 2M + 1, and translating by
Proposition 4 as in (2) shows that every level of ℓ + c is crossed by edges that survive m rounds. ∎

(a) also gives the arbitrarily long geodesics needed in (1), since degrees are at most n.

**6. Section 4, "Direct test" with p and 2p.** The regression has log n as a predictor, and n doubles
between p and 2p. The size law alone predicts a ratio 2^6.28 ≈ 78; the fit with φ(n)/n predicts about 21.
The geometric mean of the 13 listed ratios is 33, or 31 after correcting n = 29. So the test does not
count against an effect of φ(n) at fixed n. It shows that φ(n) alone does not determine the gap, which
follows already from the dependence on n. The scatter (1 to 313) does show large unexplained variation.

**7. Section 4, quality of the gaps for large n.** For 13 orders (37, 49, 56, 59, 77, 78, 83, 88, 89, 90,
95, 96, 97) the difference between the two best seeds exceeds the gap that enters the regression. At
n = 33 the corrected gap is 4·10⁻⁷ instead of 1.14·10⁻⁵, a factor of about 27. Errors of order 1 in the
logarithm are therefore present, mostly for n ≥ 45, and the forward errors inherit them.

**8. Theorem 3 drops a hypothesis.** Lean assumes `(infiniteRadii n).Nonempty`, that is n = 5 or n ≥ 7.
The prose says "Above r_c(n) every dense set …" for all n. In the repository r_c(n) = 0 for
n = 1, 2, 3, 4, 6, where every group is finite, so the prose statement is false there. The uniqueness
conjecture has the same problem.

**9. "Same threshold for every offset [Lean]" at n = 5.** The lattice statement is formalized for n ≥ 7
only. For n = 5 it follows from the dense-set theorem and the density of ℤ[ζ₅], which is true but not
stated in the file. The experiments use n = 5.

## Findings: unclear or minor

**10. "Only at r = r_c(n) itself does the offset matter" (unclear).** Proved: it does not matter for
r ≠ r_c(n), and at r_c(n) some point has an infinite cluster. Not proved: that at r_c(n) some translate
of the lattice has none. Say "can matter".

**11. Proposition 4 and Corollary 5 need ℓ surjective (minor).** If ℓ = 2ℓ′, odd levels are empty, not
dense, and in (2) the condition |ℓ(δ_k)| > 2M + 1 is too weak: heights lie in gℤ and |ℓ(δ_k)| ≥ 2M + g is
needed. Assume ℓ(L) = ℤ, or say "every level that occurs".

**12. Theorem 1, written proof (minor).** It shows that orbits and clusters are finite together. The step
from "all orbits finite" to "group finite" is not mentioned. It is a separate theorem
(`infinite_GG_iff_exists_infinite_orbit`), which Lean uses.

**13. Section 2, n = 5 row (unclear).** The full threshold with one step of memory appears only for Re.
For Im the estimates at k = 1, 2, 3 are 1.54336, 1.70582, 1.98837. The value at k = 1 agrees with r_c(10).
The table should say so, because the bullet reads as a statement about the order.

**14. Section 4, κ(n) (unclear).** The numbers are right, but the cut-off n ≥ 31 matters:
κ(24) = 4.2 and κ(30) = 2.9 are above every value of the family 20, 28, …, 100. The separation at the
other end is narrow (1.054 at n = 42 against 1.07 at n = 76).

**15. "Two runs with 2·10⁸ steps gave higher values, so single runs do get stuck" (minor).** The
conclusion is right (finding 1), but a value that rises with the number of steps is also what a
finite-size underestimate looks like. These two runs, like all raw runs, are not in the repository.

**16. "The table is confirmed" (minor).** Agreement of two numerical methods is support, not
confirmation. The new runs strengthen it, since the exceptions disappear.

**17. `perc.cpp` (minor)** is not mentioned in the note, has no authors line, and adds 10⁻¹² to the
radius.

## What a finite run says

The note says an estimate can be too low or too high. This is correct. In detail:
- "grow": the greatest value among the first N + 1 points is a lower bound for the threshold **of that
  seed**. It is neither bound for r_c(n), because a seed's threshold can exceed r_c(n).
- "tail" (the reported number) is neither an upper nor a lower bound for r_c(n) or for the seed.
- An exhausted search shows, up to rounding and hash collisions, that this seed's cluster is finite. A
  capped search shows nothing about finiteness.

Proposition 6 is correct as stated, including limsup ≥ r_c(n), for n = 5 and n ≥ 7.

## Checked, and how

- **Proofs.** All written proofs were read line by line. Theorems 1 and 2, Proposition 4 (closed
  subgroups of ℂ, the rank count, W ⊂ w(K ∩ ℝ), the case d = 4), Corollary 5 (1) and (2) under their
  hypotheses, and Proposition 6 are correct apart from the findings above.
- **Lean.** The file compiles without errors, warnings or `sorry`. The eight main theorems depend only on
  `propext`, `Classical.choice` and `Quot.sound`. The definitions of `GG`, `genA`, `physical`,
  `criticalRadius`, `infiniteRadii`, `NormalizedStep`, `normalizedWalk` and `SwitchAdj` were compared
  with the prose: closed disks of radius r about ∓1, rotation by −2π/n, infimum of the infinite radii.
  No theorem is vacuous for n = 5 or n ≥ 7. Clusters of points outside the disk are singletons, so the
  existence statements are not affected.
- **Own code** (128-bit linear hashes, double positions; not the authors' programs). Seeds are uniform in
  the disk, conditioned on having a neighbour; the estimate is the greatest value after a quarter of the
  steps.
  - Both signs at odd n, 3 seeds, 5·10⁶ steps: n = 5 gives 1.54319 to 1.54326 (r_c(10) = 1.543362,
    r_c(5) = 2.148961); n = 7 gives 1.19655 to 1.19682 (r_c(14) ≈ 1.196554).
  - All orders 7 to 100, 100 seeds each, 10⁶ steps. Orders 7 and 9: 1.62348 and 1.408475, slightly low as
    expected at this size. For n ≥ 25, apart from n = 33 (finding 1), the best run is within 1.1·10⁻⁶
    of the table except n = 28 (−6·10⁻⁶) and 36 (−2·10⁻⁶). The orders 31, 35, 40, 41, 80, 81 agree with it.
  - Origin seed: 1.4262567 (n = 9) and 1.3149787 (n = 11), and r² = 2.63595485 at n = 7, as in the note.
  - n ≡ 4 mod 8: r₁(n), the limit 256π⁶ (r₁ gives κ = 0.69 at n = 12 rising to 0.994 at n = 100), the
    range 1.07 to 2.12 and the three small excesses are reproduced. No run for n = 12, 20, …, 100 went
    below r₁(n).
  - Uniqueness, seeds spread by up to 200 or 300 differences of roots, clusters of at least 10⁶ points,
    offset 0.0831 + 0.2207i: one class every time for n = 7 at r_c + 10⁻⁴ (30 large seeds, last merge at
    1.4·10⁶ points) and + 10⁻³ (60), n = 9 at + 3·10⁻⁴ (30) and + 10⁻³ (60), n = 12 at + 3·10⁻⁴ (30). The
    last three are cases where the note had at most one large seed. Merging can need more points than
    the note's "always within 1.4·10⁵".
- **Statistics.** Regressions were recomputed with separate code from `thresholds.tsv`; the R² values
  tried agree.
- **Exponents.** The slopes of the extents were recomputed from `scaling.txt` and agree.

## Not checked

- The runs behind `scaling.txt` and most of the shadow table. For the shadows only n = 7 with k = 12, 20
  and n = 5 with k = 1 (Re) and k = 1, 2, 3 (Im) were rerun, with the authors' program.
- The permutation tests and leave-one-out errors were read in the output file, not recomputed.
- Exact arithmetic was not used. Points within rounding of the circle could be misjudged.
- The orbit-size factors and the constant u taken from `engine.md` and `../computations/rank-conjecture.md`; the proved
  interval for r_c(7); the proof of O(n⁻⁶) in `../critical-radius/long-lens-returns.md`.
- The cited papers in Section 6 were not opened, nor was the claim that no earlier treatment exists.
- For n = 12, 20, …, 100 only random seeds were used to look for clusters below r₁(n). There was no
  systematic search.
- A uniqueness run for n = 5 at r_c + 3·10⁻⁴ did not finish and is not counted.

# Review of the revision

Reviewed: commit 6269585e, compared with 95b99025. Finding numbers refer to the list above. The
invasion proposition called Proposition 6 above is Proposition 7 in the revised note.

## Verdict

All 17 findings are resolved. Two of them (1 and 15) leave small remarks. The new Proposition 6, the
new shadow proof, the certified searches and the regression are correct. One new statement is
**wrong as a general rule**: the orbit count n|C| − |edges of C| (R1). It is right in every case where the
notes use a number from it. "Supported numerically, not proved" is a fair conclusion, but two sentences
claim slightly more than the data for n = 31 (R2).

## New findings

**R1. "An orbit has n|C| − |edges of C| points". Wrong in general.** Location: `../computations/large-n-table.md`, "Random
starting points"; `percolation.md`, Section 3, "Exact runs"; the header of `cluster.cpp`.
*Counterexample* (exact arithmetic, both sides counted directly): n = 5, r = 2.05,
x = 2 − ζ + 2ζ². The cluster has 20 vertices, 20 edges and no loop. The formula gives 80; the orbit of
2x − 1 has 32 points. Similar failures: n = 8, r = 1.66 (formula 432, orbit 54) and n = 12, r = 1.36
(132 and 22).

*Reason.* If x′ and ωx′ with ωⁿ = 1 both lie in C, they give the same block of orbit points. If C has a
closed walk of odd length, every vertex occurs on both layers. For r < 2 and x ≠ 0 the count is

- (n|C| − |E|) / s, where s is the number of rotations ω that map the two-layer cluster to itself,
- multiplied by 2 if C has an odd closed walk.

So the formula holds if C is bipartite and contains no two points that differ by a root of unity. This
is automatic for a finite tree and x ∈ ℤ[ζ_n]: a rotation of finite order preserving a tree fixes a vertex,
which would be 0, or reverses an edge {x, −x}, whose sum is 0 and not a root of unity.

*Consequences.*
- The inference "so a cap on the cluster is a (much) stronger test than the same cap on the orbit" does
  not follow in general. By the uniqueness conjecture an infinite cluster over ℤ[ζ_n] should even be
  invariant under all rotations.
- The numbers in the notes are not affected. I checked each point in the table with a hash that is
  compatible with rotation (evaluation of the coordinates at an n-th root of unity modulo a 61-bit
  prime). No two explored vertices are rotates of each other and no odd closed walk occurs in: the finite
  clusters for n = 27, 29, 33 (including the one with 41 690 612 vertices), 53 and two of those for
  n = 31; and the first 2·10⁷ or 3·10⁷ vertices of the capped ones for n = 27, 29, 31, 33, 53, 81. In
  these cases the orbit does have about n − 1 times as many points as the explored part.
- "Agree in all four finite cases" is true, but those cases have no such symmetry (three are trees).

*Repair.* State the hypothesis, or have `cluster.cpp` test it.

**R2. The n = 31 entry (minor).** `../computations/large-n-table.md`, "Answer", says the computations support the table "to
its printed precision". The same note says, correctly, that for n = 31 all five points are finite at the
upper end of the rounding interval and that support is to 10⁻⁶ only. The README sentence "at the table
radii random starting points have orbits that reach every cap used" and the one in `../planning/ideas.md` have the
same defect, and do not say that ten orders were searched this way (27, 29, 31, 33, 35, 40, 41, 53, 80,
81). Suggested: "to about 10⁻⁶, for the ten orders tested".

**R3. The caps bear on one side only (unclear).** A cap at the upper end of the rounding interval is
evidence that r_c(n) is not above it. Evidence that r_c(n) is not below the interval comes from searches
that found nothing lower, except for n = 33, where r_c(33) > g(33) = 1.0355120… is proved. The note could
say this; it makes the n = 33 case stronger than the others.

**R4. `cluster.cpp`, comment "1 + R < 2" (minor).** This needs r < 2. For n = 5 near r_c a coordinate can
exceed the 64-bit range. The wrapped value still lies outside the disk for R < 1.5, so decisions would in
practice stay right, but signed overflow is undefined in C++. All published runs have r < 1.06 and are
not affected. A check r < 2 at the start would do.

**R5. Proposition 6 (c), wording (minor).** "Corollary 5 (2), applied to the shortened path": the starting
point must keep the whole path in the open disk, not only the shortened one, or the ends that protect
it from leaf removal could be missing. The corollary gives this if it is applied to the whole path with
the height prescribed at the first vertex of the shortened part. In (b), the condition that the new R is
not the norm of a vertex is unnecessary: any larger R puts the path in the open disk.

## What was checked

**1. Proposition 6 and the shadow proof.** Reread for errors in my earlier argument; I found none beyond
R5. In particular:
- (a) uses attainment, which holds because φ(n) ≥ 6 implies n ≥ 7, and translation invariance, which holds
  in the two-layer graph and not in the switch graph; the statement is made for the right graph. An
  infinite switch cluster lifts to an infinite two-layer cluster.
- (b): finitely many v have all |ℓ(ζ^k v)| ≤ B, without any bound on |v|, since these functionals span the
  dual. A cluster with more points than twice that number has a suitable difference, and the rotated
  cluster is again a cluster.
- (c): deleting all vertices of degree at most 1 removes at most one vertex from each end per round. An
  integer h with h + M < t < h + |ℓ| − M exists because the displacement exceeds 2M + 1 and ℓ is
  surjective. The function c may depend on the vertex in any way.
- The order of quantifiers is right: R′ depends on ℓ, m and M, not on c, the offset or t.
- The list of what is not excluded is accurate.
- Shadow proof: a ray without repeated points never reverses a step, as `shadow.cpp` requires; Re v and
  Re ζ^jv are independent for ζ^j ≠ ±1; the projection of (1 − ζ)L is dense, so one offset is enough.

**2. The rounding bound.** Valid for every decision in the published runs.
- A point at depth D has coordinate error at most (D + 1)/2 units, so its norm error is at most
  0.71(D + 1). A decision is made at most one level deeper than the printed depth, and the bound used,
  depth + 3, covers this.
- The printed margin |t|/(2R) is slightly larger than the true distance for points outside the circle.
  Near the circle the relative difference is about margin/(2R), far inside the slack. The margin is
  increasing in the true distance, so far points cannot hide a near one.
- The rounding of r²/4 to 2⁻¹²⁴ is negligible. The 128-bit norms cannot overflow for r < 2.
- A point exactly on the circle has margin 0 and is reported as not certified. No published run has this.
- A hash collision can only lose vertices, so counts at a cap are true lower bounds, as the note says.

*Independent programs.* (i) Exact coordinate tuples as keys and 300-bit positions: 468 vertices (n = 29),
10 130 (n = 53), 72 794 (n = 27) and 154 438 (n = 33, r = 1.0355124), with the same numbers of edges. For
n = 29 and 53 the orbit was also counted directly: 13 105 and 526 761. (ii) A second program with other
units and the modular hash: 364 556 (n = 27), 2 886 634 and 11 273 576 (n = 31) and 41 690 612 (n = 33,
r = 1.03551247), with the same depths and margins. (iii) The exact engine at n = 33, r = 1.0355124 made
9 884 034 decisions, twice 4 942 017. (iv) `cluster.cpp` itself reproduces the cap of 10⁸ at n = 33,
r = 1.0355125.

**3. The four orders and the matching notes.** The table for n = 27, 29, 33, 53 agrees with the data file and
with the reruns above. `overview.md`, `../computations/experiments.md` and `engine.md` say no more than "supported, not
proved". For `README.md` and `../planning/ideas.md` see R2.

**4. Regression.** `fit.py` reproduces `fit.txt` exactly, and the coefficients, t-values and ranges in the note
agree with it. "Not separable from divisibility by 2, 3 and 4" is the right wording: given the flags the
coefficient is −2.08 ± 1.52, or −0.52 ± 1.42 without the noisy orders, and the flags with log n determine
log φ(n)/n to R² = 0.94. The note also reports that φ(n) stays significant given n ≡ 4 mod 8. The
differences from the table, the comparison with r₁(n) and the values for n = 5, 8, 10, 12 were recomputed
from `thresholds.tsv` and agree.

**5. Lean.** `exists_infinite_switchCluster_add_adjoin` now assumes n = 5 or n ≥ 7. The file compiles and the
theorem uses only the three standard axioms. Theorem 3 in the note states the same hypothesis and the
same conclusion.

## Status of the 17 findings

| finding | status |
|---|---|
| 1 four orders | resolved; see R2 for n = 31 |
| 2 "refuted" | resolved |
| 3 shadows of infinite walks | resolved |
| 4 1.6155 as a bound | resolved |
| 5 Corollary 5 and claim B | resolved by Proposition 6 and the list after it |
| 6 p and 2p | resolved |
| 7 noisy gaps | resolved |
| 8 hypothesis in Theorem 3 | resolved |
| 9 offsets at n = 5 | resolved in Lean |
| 10 offset at r_c(n) | resolved |
| 11 surjective ℓ | resolved |
| 12 finite orbits and finite group | resolved |
| 13 n = 5 with Im | resolved |
| 14 κ(n) cut-off | resolved |
| 15 unrecorded runs | resolved: the two runs are no longer cited. The raw output of the new scans is not in the repository, and the seed numbers used for each order are not listed |
| 16 "confirmed" | resolved |
| 17 `perc.cpp` | resolved |

## Not checked in this round

- The new scans behind `thresholds.tsv` were not rerun. They agree with the scans made for the first report.
- Of the engine's capped runs none was repeated; of its finite runs only n = 33.
- The other `cluster.cpp` runs at a cap of 5·10⁷ or 10⁸ were repeated only up to 2·10⁷ or 3·10⁷ vertices, and
  those for n = 35, 40, 41, 80 not at all.
- The absence of rotates and odd closed walks beyond the explored part of the capped clusters.
- The items listed under "Not checked" in the first report, unless named here.
