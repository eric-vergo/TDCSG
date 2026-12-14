# Independent review of logistic rim coding and finite frame heights

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The logistic construction codes the entire two-sided rim layer for
positive rotation and gives an exact periodic seed count in the
smaller strip survivor. The frame construction gives short closed-disk
paths that realize finite thresholds and controls the algebraic heights
of their squared radii. Both developments are available through
`import TDCSG`.
[Rim guide](smoothing-rim.md) · [Frame height guide](critical-depth-height.md)

## The physical rim dynamics

The smooth word applies $2n$ letters about zero and then $2n$
about one. A block preserves its radius, so its total turn is
$2/(1+\exp x)$ with $x=(|z|^2-1)/h$. The cancellation of $n$
requires $n>0$. The actual word is $T^2$, where $T$ applies the
first block and then the point reflection $z\mapsto1-z$. This
reflection swaps distances to the two centers and changes the sign of
the imaginary part. The second normalized squared radius at half step
$j$ is therefore $x_{j-1}$. Recovering a point from these two radii
and its sign gives the winding equation in turns, modulo an integer.
The box $|x_j|\le3$ keeps both radii positive. At $0<h\le1/100$
the patch is bounded away from the real axis.
[Actual word](../../TDCSG/Smoothing/Horseshoe.lean) ·
[Coordinates](../../TDCSG/Smoothing/RimGeometry.lean)

The angle bounds put the targets for allowed edges in $[1/4,7/4]$.
Their variation is at most $D/144$ when the radial sequences differ
by at most $D$ in sup norm. The inverse turn $t\mapsto\log((2-t)/t)$
has Lipschitz bound eight on that interval and maps it into the radial
box. This gives the uniform contraction $1/18$ on the closed cube.
The strict winding bounds exclude all edges outside the stated graph.
For the topology, the physical trajectories form a closed subset of
a compact product of patches. Each sign and winding is a continuous
coordinate, using the embedding of the integers in the reals for the
winding. Evaluation at zero is injective because injectivity of $T$
determines all the negative times.
[Contraction](../../TDCSG/Smoothing/RimContraction.lean) ·
[Edge classification](../../TDCSG/Smoothing/RimOrbits.lean) ·
[Conjugacy](../../TDCSG/Smoothing/RimTopology.lean)

A full edge records the source sign, destination sign and winding.
The Lean pair of sign and winding at time $j$, together with the sign
at $j+1$, determines that edge. This gives mutually continuous codes
in the product topologies. For example, winding one at a positive
sign can be a loop or a switch, depending on the next sign. The edge
matrix is $M=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$.
For the full word the fixed path count is $\operatorname{tr}(M^{2m})=9^m+1$,
a written count following from the Lean conjugacy. At a fixed symbolic
resolution that reads both half steps of a full word, paths of length
$2m$ give $2\cdot9^m$ distinct cylinders. Finer fixed resolutions read
a bounded number of additional indices at either end. This gives
entropy $\log 9$ per full word on the two-sided layer by a written
argument.
[Full-layer calculation](smoothing-rim.md#periodic-tests-and-limits)

The two strips keep only the loops. For each period-$m$ four-symbol
sequence, extending its paired bits periodically over all integer
half steps gives one lift for each initial sign. A periodic seed in
the forward strip survivor extends by repetition and has the same
strip constraints at negative times. This is the converse needed
for the Lean count $2\cdot4^m$. The count is of starting points
fixed by the iterate. The example with alternating signs gives a
fixed point of the actual word outside the strip survivor. A second
example has least word period two in the strip. At zero width the
Lean strip survivor is empty because Lean's division convention gives
the constant turn one, which belongs to neither strip. The entropy
lower bound $\log4$ on the forward strip survivor for either
rotation sign comes from separated orbit segments. The nonperiodic
forward fibres and a whole-plane entropy upper bound remain open
in this review.
[Periodic lifts](../../TDCSG/Smoothing/RimPeriodic.lean) ·
[Entropy theorem](../../TDCSG/Smoothing/Horseshoe.lean)

## Depth, support and arithmetic separation

A center can have a singleton point orbit and several reachable
rotational frames. The downstream control at depth index zero
reaches the identity and one rotation at the left center with radius
zero. The closed test is essential there. At an attaining seed, the
construction finds the first exit from the finite set of stored
frames along a reachable path. It can replace the original prefix
by the stored path to the same frame because the next test depends
only on that affine frame. One added test and one added frame per
extension yield $k+2$ frames and at most $k+1$ tests at depth
at most $k+1$. The center for the next test at depth $i$ is
$(c-b)/u$ for frame $z\mapsto uz+b$. Conjugation gives the inverse
of the unit-modulus linear part, yielding integral test centers with
conjugate bound $2i+1$. Any closed disk covering the shared tests
replays the paths. Its radius is at least the threshold.
[Support proof](../../TDCSG/CriticalRadius/DepthHeightSupport.lean)

The positive-radius support has an antipodal pair or three distinct
contacts. In the three-contact case $u=b-a$, $v=c-a$, the identity
$(p-a)(\bar u v-\bar v u)=uv\overline{b-c}$ forces a nonzero
denominator. The squared moduli give real cyclotomic integers
$A,B$. Each edge is bounded by $H=4(k+2)$ in all embeddings
and by $2F$ in the physical embedding. Thus $A$ has conjugate
bound $H^6$, $B$ has bound $4H^4$ and $0<B\le4(2F)^4$ in
the physical embedding. The zero-radius quotient is $0/1$.
The separate downstream example at a positive threshold gives
a strictly positive numerator.
[Quotient proof](../../TDCSG/CriticalRadius/DepthHeight.lean)

For the norm bound, the physical embedding and its complex conjugate
are distinct because the rotation root has order at least three.
The two factors have the same modulus, and the other factors each
satisfy the conjugate bound. For two unequal thresholds, cross
multiplication gives a nonzero integral element of bound $8H^{10}$,
with $H$ computed at the larger index. For a real algebraic candidate
$\beta$, clear its fixed integer denominator in the field generated
by the rotation and $\beta$. This changes the constant in the bound
and gives exponent $6(e-1)$ with $2e=[\mathbb Q(q,\beta):\mathbb Q]$.
The downstream controls realize distinct finite thresholds at seven
and test the candidate $\beta=-1$, where the unequal-value premise
holds at every depth.
[Norm and candidate separation](../../TDCSG/CriticalRadius/DepthHeightCandidate.lean)

Every finite frame threshold is strictly below the first infinite
radius $F$. The unconditional lower bound on $F^2-X_k$ comes
from overlapping annuli along a critical switch walk. Each block
of $2(k+2)$ visits the annulus because otherwise its sites would
reach too many frames below the threshold. Each overlap of enlarged
windows has three distinct visits. If the annulus is too thin, local
arithmetic constraints force every such window onto the same circle,
contradicting the infinite walk. The bound at seven has exponent
eight. It excludes superpolynomial convergence in the index. The
conditional transcendence theorem uses the actual representation
in place of an index bound. I checked that its hypothesis fails at
order five by applying the known algebraicity theorem. The first
radius at seven and algebraicity for mixed orders remain open here.
[Strict gap](../../TDCSG/CriticalRadius/StrictThreshold.lean) ·
[Annulus bound](../../TDCSG/CriticalRadius/FrameGap.lean)

The short replay tests give the boundary track a finite experiment
to compare two seeds at the same threshold. The next test is to
determine the least shared support at the first positive frame
threshold at seven, then compare its minimum enclosing disks with
the critical annulus visits. For clocks, the alternating sign example
is a physical fixed seed for the full word that the four-symbol readout
omits. A clock counting every cycle in the two-sided layer needs
labels for both switch edges.

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed 9,904 jobs, with 20 existing unused-tactic warnings in the
eightfold and twelvefold critical-radius files. Each of the eleven
assigned source modules passed `lake env lean` individually.
`lake test` passed 4,654 engine checks. PILean checked all 16 animations
with zero errors and no labels closer than three pixels. The
examples below and the [rim guide examples](smoothing-rim.md#reproduction)
passed in fresh files using `import TDCSG`.

All 115 public declarations, including generated ones, passed
`#check` and `#print axioms`. Only `propext`, `Classical.choice`
and `Quot.sound` occurred. The checked sources contain no proof
placeholders, `native_decide` or added axioms. All 115 roots
appeared with their expected declaration kind in the 432,760,968-byte
export. The export contains 45,740 theorems, 11,536 definitions,
1,011 inductive types, 1,117 constructors and 1,013 recursors.
Lean 4.36.0 accepted it in the empty default kernel.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TDCSG.CriticalRadius.DepthHeight` | 4 | 0 | 0 | 0 | 0 |
| `TDCSG.CriticalRadius.DepthHeightCandidate` | 7 | 0 | 0 | 0 | 0 |
| `TDCSG.CriticalRadius.DepthHeightSupport` | 6 | 3 | 2 | 4 | 2 |
| `TDCSG.Smoothing.RimBasic` | 6 | 13 | 0 | 0 | 0 |
| `TDCSG.Smoothing.RimBounds` | 12 | 1 | 0 | 0 | 0 |
| `TDCSG.Smoothing.RimContraction` | 6 | 1 | 0 | 0 | 0 |
| `TDCSG.Smoothing.RimGeometry` | 9 | 1 | 0 | 0 | 0 |
| `TDCSG.Smoothing.RimOrbits` | 8 | 0 | 0 | 0 | 0 |
| `TDCSG.Smoothing.RimPeriodic` | 6 | 1 | 0 | 0 | 0 |
| `TDCSG.Smoothing.RimStrips` | 12 | 3 | 0 | 0 | 0 |
| `TDCSG.Smoothing.RimTopology` | 7 | 1 | 0 | 0 | 0 |

## Reproducing the replay

Follow the [polygon and clock replay procedure](referee-report-polygons-clocks.md#reproducing-the-replay)
with the following selector and declaration-kind inventory.

```lean
  let selected (m : Name) := [
    `TDCSG.CriticalRadius.DepthHeight, `TDCSG.CriticalRadius.DepthHeightCandidate,
    `TDCSG.CriticalRadius.DepthHeightSupport, `TDCSG.Smoothing.RimBasic,
    `TDCSG.Smoothing.RimBounds, `TDCSG.Smoothing.RimContraction,
    `TDCSG.Smoothing.RimGeometry, `TDCSG.Smoothing.RimOrbits, `TDCSG.Smoothing.RimPeriodic,
    `TDCSG.Smoothing.RimStrips, `TDCSG.Smoothing.RimTopology].contains m
```

Save the examples in a fresh file and use
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`.

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open Set Metric
open scoped Real ENat

section Rim

open TDCSG.Smoothing.Horseshoe TDCSG.Smoothing.Horseshoe.Rim

private def alternating : TDCSG.Smoothing.Horseshoe.Rim.Path :=
  fun j ↦ (if j % 2 = 0 then 1 else -1, 1)

private theorem alternating_legal : Legal alternating := by
  intro j
  by_cases e : j % 2 = 0
  · have f : (j + 1) % 2 ≠ 0 := by omega
    norm_num [alternating, Edge, e, f]
  · have f : (j + 1) % 2 = 0 := by omega
    norm_num [alternating, Edge, e, f]

example :
    ∃ a ∈ TDCSG.Smoothing.Horseshoe.Rim.layer (1 / 100),
      (word 1 5 (1 / 100)) a = a ∧ 0 < a.im ∧
      (step 1 (turns (1 / 100)) a).im < 0 ∧ a ∉ survivor 1 (turns (1 / 100)) := by
  obtain ⟨z, ⟨hz, hr⟩, _⟩ := unique_orbit (by norm_num : (0 : ℝ) < 1 / 100) le_rfl alternating_legal
  have hper : Function.Periodic alternating 2 := by
    intro j
    simp only [alternating, show (j + 2) % 2 = j % 2 by omega]
  have hp := orbit_periodic (by norm_num) le_rfl hz alternating_legal hr hper
  have hi := (hr 0).1
  have hi' := (hr 1).1
  norm_num [alternating] at hi hi'
  refine ⟨z 0, ⟨z, hz, rfl⟩, ?_, hi, ?_, ?_⟩
  · rw [word_eq_cycle (by decide : 5 ≠ 0)]
    change step 1 (turns (1 / 100)) (step 1 (turns (1 / 100)) (z 0)) = z 0
    rw [hz.2, hz.2]
    simpa using hp 0
  · rw [hz.2 0]
    simpa using hi'
  · intro hm
    obtain ⟨l, hl⟩ := (mem_survivor.mp hm).2 0
    have hband : turns (1 / 100) ‖z 0‖ ∈ band l.1 := by
      simpa only [Function.iterate_zero_apply, readings] using hl.2.2.1
    have he := (band_iff (by norm_num) le_rfl hz alternating_legal hr 0 l.1).mp hband
    norm_num [alternating] at he

example : survivor 1 (turns 0) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro a ha
  obtain ⟨i, hi⟩ := (mem_survivor.mp ha).1
  cases i <;> norm_num [turns, band, lower] at hi

example : Nat.card {a : ℂ // a ∈ survivor 1 (turns (1 / 200)) ∧
    (word 1 1 (1 / 200))^[2] a = a} = 32 :=
  card_strip_fixed (by norm_num) (by norm_num) (by decide) (by decide : 0 < 2)

example :
    ∃ a ∈ survivor 1 (turns (1 / 100)),
      (word 1 3 (1 / 100))^[2] a = a ∧ word 1 3 (1 / 100) a ≠ a := by
  let w : ℕ → TDCSG.Smoothing.Horseshoe.Letter :=
    fun j ↦ (decide (j % 2 = 0), false)
  have hw : Function.Periodic w 2 := by
    intro j
    simp [w, show (j + 2) % 2 = j % 2 by omega]
  obtain ⟨a, ⟨ha, _, hcode, hret⟩, _⟩ :=
    unique_periodic_lift (by norm_num : (0 : ℝ) < 1 / 100) le_rfl
      (by decide : 3 ≠ 0) (by decide : 0 < 2) (by norm_num : |(1 : ℝ)| = 1) hw
  refine ⟨a, ha, hret, fun hfix ↦ ?_⟩
  rw [word_eq_cycle (by decide : 3 ≠ 0)] at hfix
  have he : code 1 (turns (1 / 100)) a 1 = code 1 (turns (1 / 100)) a 0 := by
    simpa [TDCSG.Smoothing.Horseshoe.code] using congrArg (label 1 (turns (1 / 100))) hfix
  rw [hcode] at he
  norm_num [w] at he

end Rim

section Depth

open TDCSG TDCSG.CriticalRadius

private theorem seven_nonempty : (infiniteRadii 7).Nonempty :=
  infiniteRadii_nonempty_iff.mpr (.inr le_rfl)

private theorem zero_depth : frameThreshold 7 0 = 0 := by
  let q := Letter.factor 7 .a
  let A : Finset ℂ := {leftCenter}
  let f : ℂ × ℂ := (q, leftCenter + q * (0 - leftCenter))
  have hp : FramePath 7 A 1 f := by
    simpa [f, q] using (FramePath.one (n := 7) (A := A)).step
      (c := leftCenter) (.inl rfl) (by simp [A])
  have hA : (A : Set ℂ) ⊆ closedBall leftCenter 0 := by simp [A]
  have hf := hp.reachable (by decide) hA
  have hne : (1, 0) ≠ f := fun h ↦
    (isPrimitiveRoot_factor (by decide : 7 ≠ 0)).ne_one (by decide) (congrArg Prod.fst h).symm
  have hsub : ({(1, 0), f} : Set (ℂ × ℂ)) ⊆ reachableFrames 7 0 leftCenter := by
    intro g hg
    rcases hg with rfl | rfl
    · exact ReachableFrame.one
    · exact hf
  have hcard := encard_le_encard hsub
  rw [encard_pair hne] at hcard
  refine le_antisymm (frameThreshold_le_of_mem ⟨leftCenter, ?_⟩)
    (frameThreshold_nonneg seven_nonempty 0)
  exact (by decide : (1 : ℕ∞) < 2).trans_le hcard

example : ∃ k : ℕ, ∃ A B : ℝ,
    CyclotomicSize 7 ((4 * (k + 2 : ℝ)) ^ 6) A ∧
      CyclotomicSize 7 (4 * (4 * (k + 2 : ℝ)) ^ 4) B ∧
      0 < A ∧ 0 < B ∧ A = frameThreshold 7 k ^ 2 * B := by
  obtain ⟨k, _, hk⟩ := exists_gt_frameThreshold seven_nonempty 0
  rw [zero_depth] at hk
  obtain ⟨A, B, hA, hB, hBp, _, he⟩ := exists_frameThreshold_sq_height seven_nonempty k
  exact ⟨k, A, B, hA, hB, by rw [he]; positivity, hBp, he⟩

example : ∃ C > (0 : ℝ), ∀ k : ℕ,
    1 ≤ C * (criticalRadius 7 ^ 2 - frameThreshold 7 k ^ 2) * (k + 2 : ℝ) ^ 8 := by
  have ht : Nat.totient 7 = 6 := by decide
  simpa [ht] using exists_frameThreshold_sq_gap_constant seven_nonempty

example : ∃ k l : ℕ, k < l ∧ frameThreshold 7 k ^ 2 < frameThreshold 7 l ^ 2 ∧
    ∃ C > (0 : ℝ), 1 ≤ C * |frameThreshold 7 k ^ 2 - frameThreshold 7 l ^ 2| *
      (max k l + 2 : ℝ) ^ 20 := by
  have ht : Nat.totient 7 = 6 := by decide
  obtain ⟨l, hl, hfl⟩ := exists_gt_frameThreshold seven_nonempty 0
  obtain ⟨C, hC, hsep⟩ := exists_frameThreshold_sq_sub_constant seven_nonempty
  refine ⟨0, l, hl, pow_lt_pow_left₀ hfl (frameThreshold_nonneg seven_nonempty 0) (by decide),
    C, hC, ?_⟩
  simpa [ht, Nat.cast_max] using hsep 0 l hfl.ne

example : ∃ C > (0 : ℝ), ∀ k : ℕ,
    1 ≤ C * |frameThreshold 7 k ^ 2 - (-1 : ℝ)| * (k + 2 : ℝ) ^ 12 := by
  have ht : Nat.totient 7 = 6 := by decide
  have hmem : ((-1 : ℝ) : ℂ) ∈ cyclotomicField 7 := by simp
  obtain ⟨C, hC, hs⟩ :=
    exists_frameThreshold_sq_separation_of_mem_cyclotomicField seven_nonempty hmem
  exact ⟨C, hC, fun k ↦ by
    simpa [ht] using hs k (ne_of_gt (by linarith [sq_nonneg (frameThreshold 7 k)] : (-1 : ℝ) < frameThreshold 7 k ^ 2))⟩

example : (infiniteRadii 6).Nonempty → False := by
  intro h
  have he := infiniteRadii_nonempty_iff.mp h
  omega

example :
    ¬ (∀ m : ℕ, ∀ C > (0 : ℝ), ∃ (k : ℕ) (d H : ℝ), 0 < d ∧
      CyclotomicSize 5 H (↑(frameThreshold 5 k ^ 2 * d) : ℂ) ∧ CyclotomicSize 5 H d ∧
      C * (criticalRadius 5 ^ 2 - frameThreshold 5 k ^ 2) * d * H ^ m < 1) := by
  intro h
  have hn : (infiniteRadii 5).Nonempty := infiniteRadii_nonempty_iff.mpr (.inl rfl)
  exact transcendental_criticalRadius_of_small_height_errors hn h isAlgebraic_criticalRadius_five

end Depth
```

</details>
