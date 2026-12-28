# Two-disk compound symmetry groups: research overview

Authors: Eric Vergo, Claude (Anthropic), OpenAI GPT-6.2 Astra, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol.

This note collects what is currently known or suspected about the two-disk systems GG_n(r) of
*Two-Disk Compound Symmetry Groups* (Hearn, Kretschmer, Rokicki, Streeter, Vergo, arXiv:2302.12950)
beyond the paper itself, and sets out a research program. The detailed material is in
[`arithmetic.md`](arithmetic.md), [`analytic-continuation.md`](analytic-continuation.md) and
[`experiments.md`](computations/experiments.md). Written proofs and their referee reports are in
[`proofs/`](proofs/). The current status of every result (proved in Lean, refereed, certified,
computed, open) is in [`results.md`](results.md), and the notes are listed by topic in the
[index](README.md).

## Conventions

### Labels

Each claim carries one label:

- **[proved]**: an argument has been written out. Where a full proof exists in [`proofs/`](proofs/)
  see the corresponding reports for their scope and §2 and §4 for Lean coverage. A bare
  [proved] in the exploratory notes marks a sketch;
- **[computed]**: found by computation;
- **[classical]**: a known theorem applied to this setting;
- **[conjecture]**: precise and testable, not tested;
- **[analogy]**: suggestive only.

### Preliminary numbers

Every number marked **preliminary** comes from exploratory Python scripts that are not part of this
repository. Those scripts store orbit points exactly, as integer vectors in ℤ[ζ_n], but decide
membership in the closed disks in double-precision floating point, with a tolerance of 1e-12 for
boundary ties. Results that sit exactly on a threshold (r = g(n), the second threshold r₁, the count
n² − 3n + 1, boundary contact) depend on how points on a boundary circle are classified, so they are
preliminary until an exact orbit engine (membership decided by the sign of |z ∓ 1|² − r² computed
exactly in ℤ[ζ_n]⁺) has reproduced them. That engine is `TDCSGCompute/` (the `tdcsg-orbit`
executable); [`engine.md`](engine.md) lists the numbers it has reproduced, and numbers not listed
there remain preliminary. Values of r_c(n) quoted without that mark are from the paper's Appendix A
(six decimals, good to about 5e-6).

### Notation

- ζ = ζ_n = e^{2πi/n}; K = ℚ(ζ_n), a CM field; K⁺ = ℚ(ζ_n)⁺ = ℚ(cos 2π/n), its maximal real subfield;
  O = ℤ[ζ_n]; φ(n) is Euler's function and φ = (1 + √5)/2 the golden ratio.
- D_L(r) and D_R(r) are the closed disks of radius r about −1 and 1.
- a(z) = ζ⁻¹(z + 1) − 1 on D_L(r) and the identity elsewhere; b(z) = ζ⁻¹(z − 1) + 1 on D_R(r) and the
  identity elsewhere. Both rotate clockwise by 2π/n. GG_n(r) = ⟨a, b⟩. These are `TDCSG.genA` and
  `TDCSG.genB` in the Lean sources. There GG_{n₁,n₂}(r₁, r₂) is `TDCSG.GG`, defined as the
  instance of a general compound symmetry group (`TDCSG.compoundSymmetryGroup`,
  `TDCSG/Compound/Basic.lean`: closed balls in a metric space, each with a group of its own
  isometries extended by the identity outside the ball) with the two disks and the cyclic groups
  of their rotations; `TDCSG.GG_eq_closure` identifies it with ⟨a, b⟩.
- The critical radius r_c(n), also written r_crit(n), is the infimum of the radii at which
  GG_n(r) is infinite. Older terminology in the proof notes uses r_c for the closed form and
  r_crit(n) for the infimum. These values coincide at orders 5, 8, 10 and 12.
- g(n) = |2 − ζ_n| = √(1 + 8 sin²(π/n)).

### Closed forms of r_c²

The four known closed forms are written throughout these notes as elements a + b√d of K⁺:

| n | r_c(n)² | product form | minimal polynomial of r_c(n)² |
|---|---|---|---|
| 5 | 3 + φ | (a prime of norm 11) | x² − 7x + 11 |
| 10 | 4 − φ | (the Galois conjugate of 3 + φ) | x² − 7x + 11 |
| 8 | 10 − 5√2 | 5 · √2 · (√2 − 1) | x² − 20x + 50 |
| 12 | 40 − 22√3 | 2 · (7 − 2√3) · (2 − √3) | x² − 80x + 148 |

The product forms show the scale units √2 − 1 = tan(π/8) and 2 − √3 = tan(π/12) as factors. The
paper derived the closed forms for n = 8 and 12 from the assumption that a certain limit point lies
on a disk boundary. At orders 5, 8, 10 and 12, Lean proves finiteness at every radius strictly
below the closed form and exhibits an infinite orbit at the cutoff. The fivefold proof confines
integer labels of the disk centres. For the other three orders, barriers confine the coordinates
of a normalized walk in two projections.
[Fivefold proof](proofs/sharp-lower-bound-n5-pentagrid.md) · [Projected barriers](coordinate-barriers.md) · [Lean equalities](../TDCSG/CriticalRadius/Statements.lean)

## 1. Summary

1. **What GG_n(r) is, arithmetically** [proved]. Every element acts on each piece as z ↦ ζ^j z + t
   with t in the ideal (1 − ζ_n) of ℤ[ζ_n]. So GG_n(r) is the discrete group μ_n ⋉ (1 − ζ_n), cut
   down by a disk-shaped window at one archimedean place. An orbit is finite exactly when its images
   under the other complex embeddings of ℚ(ζ_n) stay bounded.
2. **The dynamics picks out the unit group** [computed]. For n = 5, 8, 10, 12 the orbit
   size grows like a power of 1/(r_c − r) with a log-periodic oscillation. The period is the
   logarithm of a unit: φ³, 1 + √2, φ³, 2 + √3. Three independent computations agree on these units,
   and the exact engine reproduces the unit ratios ([`engine.md`](engine.md)).
3. **Through the units, the system carries L-values at s = 1** [classical]. For D = 5, 8, 12,
   log ε_D = (√D/2)·L(1, χ_D) by the class number formula. Experiments found no trace of L-values
   beyond what the regulator already encodes.
4. **The most valuable outputs concern the two-disk systems themselves**: the exact critical radii at
   orders 5, 8, 10 and 12, a proof of the half of Theorem 1 that the paper omits, a boundary-contact
   theorem at the critical radius, bounds for r_c(n) that agree to order n⁻² for large n, a rank explanation for the n = 7 anomaly, and a possible issue with the large-n
   entries of the critical-radius table (§5). §7 records which of these are now proved, computed or
   open.

## 2. The arithmetic structure of GG_n(r)

Details in [`arithmetic.md`](arithmetic.md).

- **Ideal** [proved]. The orbit of the origin spans exactly the ideal (1 − ζ_n). On the whole plane,
  the two rotations generate the translations by 2(1 − ζ)ℤ[ζ_n] together with the rotations by μ_n;
  GG_n(r) is the cut-down of that group to the two disks.
- **Finiteness criterion** [proved]. An orbit is finite if and only if the Galois conjugates of its
  translation parts stay bounded. For the group, the set of word maps is finite if and only if
  the Galois conjugates of all their translation parts are bounded, and finiteness of the word maps
  implies finiteness of the group (refereed;
  [`open-problem-critical-radius.md`](open-problem-critical-radius.md) §2). For n = 5 and 0 ≤ r < √(3+φ)
  the written fivefold proof bounds them explicitly: |σ(t)| ≤ 10N + 32 with σ: ζ ↦ ζ² and
  N ≤ 16√5/(3 + φ − r²) ([`proofs/sharp-lower-bound-n5-pentagrid.md`](proofs/sharp-lower-bound-n5-pentagrid.md)
  §4). Lean proves the bound on N (`TDCSG.Five.exists_fib_isGoodLevel`). It also proves the corresponding
  orbit size bound 1 + 10(2N + 7)⁵ (`TDCSG.Five.exists_fib_encard_orbit_le`). The conjugate
  estimate is `TDCSG.Five.exists_fib_norm_conjugate_le`. The engine prints the exact conjugates of every orbit point
  with `orbit --format lines --conj-points` ([`engine.md`](engine.md)).
- **The omitted half of Theorem 1** [proved]. If lcm(n₁, n₂) ∈ {1, 2, 3, 4, 6}, the ambient group is
  a discrete group of plane motions, so its cut-down to two disks is finite for every r. Refereed
  proof: [`proofs/theorem1-converse.md`](proofs/theorem1-converse.md); Lean:
  `TDCSG.Statements.finite_GG`. The underlying
  reason is that ℚ(cos 2π/n) = ℚ, i.e. the unit group of ℤ[ζ_n] is finite. This is the
  crystallographic restriction read as Dirichlet's unit theorem in rank zero.
- **Galois acts on the family, not on one system** [proved]. Conjugation permutes φ(n)/2 versions of
  the system, each windowed at a different archimedean place. Dirichlet characters mod n can enter
  only this way, and only even ones.
- **Not a fixed-window cut-and-project set** [computed, preliminary]. The conjugate spread of an orbit
  of size N grows like N^0.55–0.6.
- **n ↔ 2n** [computed]. r_c(10)² = 4 − φ is the Galois conjugate of r_c(5)² = 3 + φ. A search for the
  same relation for (7, 14) and (9, 18) at the table's precision found nothing (preliminary).

## 3. Units, regulators and renormalization

- **Known exact radii and quadratic fields** [proved]. The known positive closed forms are
  those for n = 5, 8, 10 and 12, the orders for which ℚ(ζ_n)⁺ is quadratic and the unit rank is 1.
- **Scale units divide r_c²** [computed]: see the product forms above.
- **Growth law** [computed, preliminary]. N(r) ~ (r_c − r)^(−α) with α ≈ 1.7–1.9, modulated
  log-periodically with period the logarithm of the conjugate unit. Extrapolating the thresholds
  recovers the known r_c to about 1e-6.
- **Rank conjecture** [conjecture]. The self-similarity group of the characteristic fractal is the
  group of cyclotomic units, of rank φ(n)/2 − 1.
  - For rank 1 there is exact one-scale self-similarity.
  - For n = 7 the rank is 2, so two independent scalings compete. Experiments see several unequal
    scale ratios there (preliminary). This would explain the pattern change the paper reports after a
    zoom of about 500,000.
  - A mechanism to test: periodic renormalization of interval exchanges over quadratic fields
    (Boshernitzan–Carroll; from memory, to be checked).
- **Complex dimensions** [conjecture]. An orbit-counting zeta function Σ (r_c − r_k)^s over the radii
  r_k at which the orbit grows would have poles on a vertical line with spacing 2π / log ε. This is
  the Lapidus picture of fractal strings (from memory, to be checked). The log-periodic oscillation is
  its numerical signature.

## 4. The analytic-continuation analogy

Details in [`analytic-continuation.md`](analytic-continuation.md).

- **Boundary contact** [proved]. If a point has an infinite orbit at a radius and finite
  orbits at radii arbitrarily close below it, the orbit meets a boundary circle or has
  infinitely many points just inside one of the circles at each positive depth.
  [Written proof](proofs/boundary-contact.md) · [Lean boundary dichotomy](../TDCSG/BoundaryContact.lean)
- **Attainment for matching orders** [proved]. At a common radius, the group is infinite
  exactly when some orbit is infinite. If such a radius exists, the infinite-group radii
  form the closed half-line beginning at the critical radius. At that endpoint some point
  on a disk boundary has an infinite orbit. The orders admitting an infinite group are 5
  and all orders at least 7.
  [Lean attainment proof](../TDCSG/CriticalRadius/Attainment.lean) · [Orders admitting an infinite group](../TDCSG/CriticalRadius/Nonempty.lean)
- **Square-tiled returns** [proved]. For each nonempty finite square gluing at orders
  5, 8, 10 and 12, finitely many legal words realize its labelled return in some
  irrational direction exactly when the disk group is infinite. At each fixed degree
  one affine placement works for all gluings throughout the closed radius range.
  The selected words may skip visits. The construction also works at order seven
  from 1.623576492 and at all orders at least seven from 29.
  [Suspension surfaces and analytic transport](suspension.md) · [Sharp theorem](../TDCSG/Suspension/Threshold.lean)
- **Hecke groups** [proved/classical]. Adding the half-turn that swaps the disks gives a Euclidean
  Hecke group; for n = 3, 6 it is the (2,3,6) triangle group. The set {2, 3, 4, 6} also marks the
  arithmetic Hecke groups, for the same reason (ℚ(cos 2π/n) = ℚ), and the finiteness criterion has
  the shape of Takeuchi's arithmeticity criterion (from memory, to be checked).
- **The analogy inverts** [proved]. For real-analytic functions invariant under both disk rotations,
  the identity theorem spreads the two local symmetries into the dense global group. Such functions
  are forced to be constant exactly above the radius r_A(n) = sec(π/n), for n = 5 and n ≥ 7
  ([`proofs/analytic-radius.md`](proofs/analytic-radius.md), refereed). So GG_n(r) staying finite
  beyond r_A, up to r_c, measures the *failure* of analytic continuation for piecewise maps. The
  group inside the gap (r_A, r_c) is computed in [`gap-structure.md`](computations/gap-structure.md).

## 5. Findings about the critical-radius table

The floating-point computations are described in [`experiments.md`](computations/experiments.md). The
exact engine's rechecks are in [`engine.md`](engine.md), and the large-n searches are in
[`large-n-table.md`](computations/large-n-table.md).

- **Geometric lower bound** [proved]. The touching radius is g(n) = √(1 + 8 sin²(π/n)),
  so n²(g(n) − 1) → 4π². For matching rotation orders and equal disk radii, if the group is
  infinite at any radius then r_c(n) ≥ g(n). Equality holds exactly when the origin has
  an infinite orbit at g(n). Since every order at least 7 admits an infinite group, the
  lower bound gives lim inf n²(r_c(n) − 1) ≥ 4π² as n → ∞.
  [Lean proof](../TDCSG/CriticalRadius/LensBranch.lean)
- **Comparison with the table** [computed]. Among the tabulated orders at least 79, all
  entries except n = 84 agree with g(n) to the printed precision.
- **Large-n asymptotic** [proved]. For n ≥ 25 Lean proves r_c(n) ≤ g(n) + 272|1 − ζ_n|⁴. With the
  lower bound this gives n²(r_c(n) − 1) → 4π²
  (`TDCSG.Supercritical.tendsto_scaled_firstRadius_equal`). A written proof outside Lean gives the sharper
  r_c(n) − g(n) = O(n⁻⁶).
  [Lean upper bound](../TDCSG/CriticalRadius/UniformUpperBound.lean) · [Written proof](critical-radius/long-lens-returns.md)
- **n ≡ 4 mod 8** [computed, preliminary]. At r = g the origin's orbit has exactly n² − 3n + 1 points
  (n = 12, …, 100). It stays that size until a second threshold
  r₁² = 1 + 8s² + 512 s⁶(1 − s²), s = sin(π/n). The excess of the tabulated radii over g
  tracks r₁ − g.
- **Exact searches near the touching radius** [computed]. At r = g(33), the exact engine
  exhausts the origin's orbit at 65,089 points. The equality criterion then gives
  r_c(33) > g(33). At r > g(33), an exhausted orbit establishes finiteness for its seed,
  and a search that reaches its cap establishes a lower bound on orbit size. The group may
  have infinite orbits at other seeds. At r = 1.0355125, the upper end of the entry's rounding interval,
  one seed has a switch cluster of at least 10⁸ points. This is evidence that r_c(33) is not
  above the printed entry, and not a proof. [Exact searches](computations/large-n-table.md)
- **No arithmetic residue** [computed, preliminary]. Residuals of the tabulated radii from the
  smooth curve do not correlate with h⁻, |L'/L(1, χ)|, φ(n)/n, the number of prime factors, or
  primality (all |ρ| ≤ 0.24). Nothing special appears at n = 23.

## 6. What does not enter the dynamics

- Class numbers, including n = 23: the class group never enters the dynamics.
- p-adic objects (Iwasawa theory, Ferrero–Washington): the two-disk side is archimedean.
- A Hilbert–Pólya operator from a single GG_n(r): the natural operators have pure point or Poisson
  spectra, and every length or scaling lies in a finitely generated group.

A comparison of the two-disk systems with an announced proof of the generalized Riemann hypothesis
and with the Hilbert–Pólya programme concludes that the
connection is thin, so this repository concentrates on the two-disk mathematics.

## 7. Research program

Status of each item, as of the notes in this repository (details in [`results.md`](results.md)):

1. **Write up and formalize the omitted half of Theorem 1 and the boundary-contact theorem.**
   Done: refereed proofs in [`proofs/`](proofs/), Lean statements in `TDCSG/Statements.lean`.
2. **Build an exact orbit engine** and use it to confirm or correct the preliminary numbers. The
   engine exists (`TDCSGCompute/`, [`engine.md`](engine.md)); the numbers it has reproduced, and the
   one remark it corrected, are listed there. Numbers not listed remain preliminary.
3. **Settle the large-n table question** (§5): find an infinite orbit at r ≈ g(n) for some n ≥ 30, or
   revise what the table reports. Very large orbits within about 10⁻⁶ of the table radius are found for the ten
   orders tested;
   that one is infinite is not proved ([`large-n-table.md`](computations/large-n-table.md)).
4. **Test the rank conjecture** with deep exact orbits for n = 7, 9, 11, 13: do the scale ratios form a
   two-unit regulator lattice? Exact threshold data in [`rank-conjecture.md`](computations/rank-conjecture.md);
   the conjecture is untested in that form.
5. **Exact critical radii for φ(n) = 4.** Lean proves all four exact values and their
   algebraicity. Universal algebraicity reduces to orders at least 7 other than 8, 10
   and 12 whose origin orbit is finite at g(n). The remaining renormalization questions
   concern exact periods and returns to shrinking windows.
   [Lean algebraicity proofs](../TDCSG/CriticalRadius/Algebraicity.lean) · [Order reduction](../TDCSG/CriticalRadius/Nonempty.lean) · [Renormalization questions](open-problem-critical-radius.md)
6. **Compute the orbit-counting zeta function** and its poles for n = 5, 8, 12. Not started.
7. **Measure r_A against r_c** (§4). The analytic threshold is r_A(n) = sec(π/n), proved and
   refereed. r_A < r_c is proved in Lean for n = 5 and every n ≥ 7
   (`TDCSG.Supercritical.secant_lt_firstRadius`).
8. **Assemble over n**: look for a single object built from all GG_n whose partition function is an
   Euler product. This is speculative.

## 8. What was and was not checked

- The class-number identity was checked numerically to 15 digits, Φ_n(1) for n ≤ 16, and the n = 5/10
  conjugacy.
- The baseline formula g(n) was checked against all 95 table entries by one computation, and against
  n = 79 and n = 100 by hand.
- Orbit computations stored points exactly in ℤ[ζ_n] but tested disk membership in floating point;
  two independent scripts agree on the units. See "Preliminary numbers" above.
- Claude is listed as referee for the converse and boundary contact notes in
  [`proofs/referee-report-thread1.md`](proofs/referee-report-thread1.md). See §§2 and 4 for Lean coverage;
  the sketches in [`analytic-continuation.md`](analytic-continuation.md) and
  [`arithmetic.md`](arithmetic.md) are not refereed as such.
- Literature citations marked "from memory, to be checked" need checking before use.
- Everything labelled [conjecture] or [analogy] is untested.
