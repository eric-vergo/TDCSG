# Independent review of polygon cuts and spectral clocks

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The polygon theorem classifies half-plane rank tables on a fixed,
known sample in general position. The clock theorem bounds how many
prime logarithms can occur as multiples of closed-path times. I checked
the public imports, independent examples and kernel replay, and reviewed
the written arguments about positive times and symbolic orbit products.
[Polygon guide](tensor-polygon-cut.md) · [Clock guide](physics-spectral-roof.md)

## Half-planes and strips

The four readings near the line through a pair are genuine half-plane
readings. The perturbation prescribes both endpoint signs and preserves
the finitely many other signs. The balance proof computes the difference
as a sum of nonnegative payments, so natural-number subtraction is
exact here. A class pays only when it contains both queried marks.
A supporting edge of a larger class pays its weight once. An isolated
pair pays twice, since both open sides are empty within the class.
A chord with class points on both sides pays zero. A class of weight zero
has no edges, and singleton classes never split.
[Four cuts](../../TDCSG/Tensor/PolygonCutLine.lean) · [Balance](../../TDCSG/Tensor/PolygonCutBasic.lean) · [Payments](../../TDCSG/Tensor/PolygonCutEdge.lean)

The supporting-edge argument finds one edge in every positive
nonsingleton class. A maximizing point in the measured graph component
has neighbours whose two supporting inequalities place all class points
in the cone they span. Thus any real linear functional attains the same
maximum on the graph component as on its class. Closed convex separation
recovers the whole hull. The reverse implication uses both the open
and closed side of a half-plane, including ties. The resulting
bijection ranges over the positive nonsingleton classes and retains
weights and hulls. Class names and interior memberships can be lost.
[Hull recovery](../../TDCSG/Tensor/PolygonCutHull.lean) · [Inverse theorem](../../TDCSG/Tensor/PolygonCutInverse.lean)

In the seven-mark witness the two triangles have the origin as their
centroid. Moving it leaves both hulls unchanged. With weights three
and seven the unrestricted difference for the origin and the first
vertex changes from three to zero. Both models have positive weights
on both classes. The witness concerns weighted partitions. Strict disk
orbits realizing this ambiguity have not been exhibited. For one
injective projection the strip test uses the open interval between a
pair, then adds either endpoint or both. The left insertion must first
increase the reading, and must cease to do so after the right endpoint
is inserted. A third member of the same class strictly between the
pair prevents the first increase, including on a collinear sample.
Following successive positive class members recovers the chain and
singleton readings give its weight.
[Seven marks](../../TDCSG/Tensor/PolygonCutExample.lean) · [Strip theorem](../../TDCSG/Tensor/PolygonCutStrip.lean)

For the Taylor application I used the placed marks $0,-2$ at radius
three. Five left turns reach $-2$ from zero. Every pre-letter distance
is one. Both sites lie in the earlier cores, which fill the open union
at this radius. The downstream proof checks a positive unrestricted
test, the half-plane edge, the recovered hull and order, and the strip
successor. The earlier core at the overlap threshold itself is empty,
since it requires a smaller radius at least that threshold. At depth
ten all four possible orders give a positive exponent on a split class.
The same conclusion can fail at lower depth. The measurements retain
neither individual transport slopes nor unsampled orbit sites.
[Taylor application](../../TDCSG/Tensor/PolygonCut.lean) · [Earlier cores](../../TDCSG/Walls/GoldenIsotropyGerm.lean)

## Cycle rank and prime support

Clearing denominators reduces independence of prime logarithms to
an integer relation. Exponentiating its positive and negative halves
and reading the prime factorization gives each coefficient separately.
The cardinality bound needs distinct primes and nonzero multipliers.
Positive times are unnecessary for that upper bound. A common scaling
multiplies all edge weights and the potential drops out when its two
endpoint values agree. A zero-length orbit segment can only have zero
sum. The directed incidence map sends a closed walk's edge counts to
zero, even with loops and parallel edges.
[SpectralRoof](../../TDCSG/Physics/SpectralRoof.lean)

The rank formula needs connectivity after forgetting orientations. The
root-vector proof extends the incidence range by one dimension because
the columns all sum to zero and the extra vector sums to one. With
two disconnected self-loops the cycle dimension is two, where applying
the connected formula would give one. Prefix and suffix overlap yields
the connected block graph, including the one-vertex case $d=0$. With four
symbols and $d=1$, 16 edges and four vertices give dimension 13. The
written positive-time sharpness construction uses a directed cycle
basis, rounding at a common large positive baseline, and one bounded
right-inverse correction. It allows the chosen times and multipliers
to depend on the primes. The argument does not force a prescribed
physical roof to attain the bound.
[Rank proof](../../TDCSG/Physics/SpectralRoof.lean) · [Sharpness argument](physics-spectral-roof.md#sharpness-for-positive-edge-times-written-proof)

The logistic application takes a closed seed of the actual iterated
word and obtains a periodic code from that return equation. It needs
nonzero order for `word_eq_cycle`, and its bound does not need a width
constraint or symbolic periodic lifting. For the suspension application
I replayed both floor seams $x=1-\alpha$ and $x=1-\beta$. The actual
path lengths there are six letters in both cases. One real unit spans
the unit-return and letter clocks, even for finite open segments. The
Bell-state comparison uses the entropies at the available primes five
and eleven, with the conversion from binary to natural units.
[Applications](../../TDCSG/Physics/SpectralRoofApplications.lean) · [Clock paths](../../TDCSG/Suspension/ClockPath.lean)

## Marker timing and periodic orbits

Every tick is at least $(\log 2)/2$. The prefix variation bound uses
the geometric tail and the logarithm on arguments at least one. For a
block with one marker and $k\ge1$ bits, the marker and final bit split
one $(\log 2)$ tick. The other bits contribute $k-1$ ticks. The marker
adds the binary logarithmic correction. A unique marker forces the
primitive symbolic period of that block. Its time readings can repeat
sooner. The downstream control $M0$ has symbolic period two and constant
time readings $(\log 2)/2$. The logistic theorem transfers continuous
readings to seeds and need not give a return of those seeds.
[Marker timing](../../TDCSG/Physics/SpectralRoofMarker.lean) · [Logistic readout](../../TDCSG/Physics/SpectralRoofApplications.lean)

The positive period sums and orbit product in the guide use the
subshift with no adjacent markers. The Lean clock itself accepts
adjacent markers. For the written product, a marker-free binary word
has time $m\log 2$. The marked part is counted by lists of blocks,
with one block per integer $n\ge2$. For a primitive necklace of $d$
blocks repeated $j$ times there are exactly $d$ distinct pointed lists,
so division by $dj$ supplies the factor $1/j$. This verifies the claimed
product $((1-2^{1-s})(2-\zeta(s)))^{-1}$ in its stated convergence
region. The single block $M10$ and the two-block cycle $M0M1$ have the
same time $\log 6$ and are different primitive cycles. The step from
symbolic periods to physical cycles uses the written contraction proof
on the strips, restricted to the selected labels and the adjacency
rule. Counting both constant half-step signs squares that restricted
product. Applying it to all cycles of the smoothed word would require
more information. The clock and its product supply no spectral operator.
[Written product](physics-spectral-roof.md#what-the-primitive-cycles-contribute-written-proof) · [Periodic lifting argument](referee-report-cycle-plates.md#finite-cycles-by-contraction-a-written-proof)

The strip reconstruction suggests a concrete detector comparison for
boundary and regional recovery. A restricted family can recover all
weighted boundary polygons while leaving a positive interior class
membership ambiguous. The corresponding spectral test is to compare
a smooth geometric observable on the two strip lifts of each of the
primitive cycles at $\log 6$. Equal coded times alone give no reason
for the geometric period sums to agree.

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,874 jobs, with 20 existing unused-tactic warnings in the
eightfold and twelvefold critical-radius files. The twelve assigned
source modules passed `lake env lean` individually. `lake test` passed
4,654 engine checks. PILean checked 16 animations with zero errors and
no labels closer than three pixels.

All 164 public declarations, including generated ones, passed `#check`
and `#print axioms` through `import TDCSG`. The only axioms were
`propext`, `Classical.choice` and `Quot.sound`. The checked sources
contained no proof placeholders, `native_decide` or added axioms. All
164 roots appeared with the expected declaration kind in the
241,543,641-byte export. It contains 27,001 theorems, 8,233 definitions,
820 inductive types, 912 constructors and 822 recursors. Lean 4.36.0
accepted the export in the empty default kernel.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TDCSG.Physics.SpectralRoof` | 13 | 5 | 0 | 0 | 0 |
| `TDCSG.Physics.SpectralRoofApplications` | 6 | 1 | 0 | 0 | 0 |
| `TDCSG.Physics.SpectralRoofMarker` | 14 | 6 | 0 | 0 | 0 |
| `TDCSG.Tensor.PolygonCut` | 15 | 2 | 0 | 0 | 0 |
| `TDCSG.Tensor.PolygonCutBasic` | 12 | 5 | 0 | 0 | 0 |
| `TDCSG.Tensor.PolygonCutCycle` | 7 | 1 | 0 | 0 | 0 |
| `TDCSG.Tensor.PolygonCutEdge` | 12 | 3 | 1 | 1 | 1 |
| `TDCSG.Tensor.PolygonCutExample` | 6 | 4 | 0 | 0 | 0 |
| `TDCSG.Tensor.PolygonCutHull` | 9 | 2 | 0 | 0 | 0 |
| `TDCSG.Tensor.PolygonCutInverse` | 8 | 2 | 0 | 0 | 0 |
| `TDCSG.Tensor.PolygonCutLine` | 14 | 8 | 1 | 1 | 1 |
| `TDCSG.Tensor.PolygonCutStrip` | 3 | 0 | 0 | 0 | 0 |

## Reproducing the replay

Follow the [atlas replay procedure](referee-report-atlas-oblique.md#reproducing-the-replay)
with declaration-kind inventory and this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Tensor.PolygonCut, `TDCSG.Tensor.PolygonCutBasic, `TDCSG.Tensor.PolygonCutCycle,
    `TDCSG.Tensor.PolygonCutEdge, `TDCSG.Tensor.PolygonCutExample, `TDCSG.Tensor.PolygonCutHull,
    `TDCSG.Tensor.PolygonCutInverse, `TDCSG.Tensor.PolygonCutLine, `TDCSG.Tensor.PolygonCutStrip,
    `TDCSG.Physics.SpectralRoof, `TDCSG.Physics.SpectralRoofApplications,
    `TDCSG.Physics.SpectralRoofMarker].contains m
```

I reran the [clock guide's five examples](physics-spectral-roof.md#reproduction)
using `import TDCSG`. Run those and the following independent examples
in fresh files with
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`.

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open TDCSG TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Supercritical.GoldenIsotropy
open TDCSG.Tensor TDCSG.Tensor.PolygonCut TDCSG.Physics.Spectral Real
open Module
open scoped Classical

example : observe Triangles.z (profile (Triangles.assign false) (fun b ↦ if b then 7 else 3)) =
    observe Triangles.z (profile (Triangles.assign true) (fun b ↦ if b then 7 else 3)) ∧
    diff (profile (Triangles.assign true) (fun b ↦ if b then 7 else 3)) ∅ 0 1 = 0 ∧
    diff (profile (Triangles.assign false) (fun b ↦ if b then 7 else 3)) ∅ 0 1 = 3 := by
  refine ⟨(Triangles.ambiguity _ (by decide)).1, ?_, ?_⟩
  · rw [diff_empty _ _ (by decide), ite_eq_right (by decide)]
  · have hn : ¬ {k | Triangles.assign false k = Triangles.assign false 0} ⊆ ({0, 1} : Set (Fin 7)) := by
      intro h
      have he : (2 : Fin 7) ∈ ({0, 1} : Set (Fin 7)) := h (by decide)
      exact (by decide : (2 : Fin 7) ∉ ({0, 1} : Set (Fin 7))) he
    have h0 : Triangles.assign false 0 = false := by decide
    rw [diff_empty _ _ (by decide), ite_eq_left (by decide), ite_eq_right hn, h0]
    decide

example : diff (profile (fun _ : Bool ↦ ()) (fun _ ↦ 3)) ∅ false true = 6 := by
  have hs : {k : Bool | (fun _ : Bool ↦ ()) k = ()} ⊆ ({false, true} : Set Bool) := by
    intro k _
    cases k <;> simp
  rw [diff_empty _ _ (by decide), ite_eq_left rfl, ite_eq_left hs]

example (A : Set (Fin 3)) :
    profile (fun i : Fin 3 ↦ decide (i = 1)) (fun _ : Bool ↦ 0) A = 0 := by
  simp [profile, total, cost]

example :
    let p : Fin 3 → Unit := fun _ ↦ ()
    let H := profile p (fun _ ↦ 3)
    let x : Fin 3 → ℝ := fun i ↦ i.val
    ¬ (H (x ⁻¹' Set.Ioo 0 2) < H (x ⁻¹' Set.Ico 0 2) ∧
      H (x ⁻¹' Set.Icc 0 2) ≤ H (x ⁻¹' Set.Ioc 0 2)) := by
  intro p H x
  have hx : Function.Injective x := fun _ _ h ↦ Fin.ext (Nat.cast_inj.mp h)
  change ¬ (H (x ⁻¹' Set.Ioo (x 0) (x 2)) < H (x ⁻¹' Set.Ico (x 0) (x 2)) ∧
    H (x ⁻¹' Set.Icc (x 0) (x 2)) ≤ H (x ⁻¹' Set.Ioc (x 0) (x 2)))
  rw [strip_next_iff p _ hx (by norm_num [x, show (2 : Fin 3).val = 2 by decide])]
  exact fun h ↦ h.2.2 1 (by norm_num [x]) (by norm_num [x, show (2 : Fin 3).val = 2 by decide]) rfl

example : earlierCore (TDCSG.Supercritical.overlapSuperRadius 10 10) = ∅ := by
  ext z
  exact ⟨fun ⟨_, hs, ht, _⟩ ↦ (ht.not_ge hs).elim, False.elim⟩

noncomputable def pairMarks (i : Bool) : ℂ := if i then -2 else 0

private theorem pairMarks_core : ∀ i, pairMarks i ∈ earlierCore 3 := by
  rw [earlierCore_eq_openUnion (by norm_num : (2 : ℝ) < 3)]
  intro i
  apply Or.inl
  cases i <;> norm_num [pairMarks, Metric.mem_ball, dist_eq_norm, leftCenter]

private theorem pairMarks_motion : Nonempty (Motion 10 3 (pairMarks false) (pairMarks true)) := by
  refine (motion_nonempty_iff (pairMarks_core false)).mpr ⟨pairMarks_core true, ?_⟩
  have hx : ∀ k : ℕ, (rotation 10 leftCenter)^[k] 0 ∈ strictOrbit 10 3 0 := by
    intro k
    induction k with
    | zero => exact mem_strictOrbit_self ..
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply (strictOrbit_eq_of_mem ih).subset (rotation_mem_strictOrbit_of_mem_ball (.inl rfl) ?_)
      have hd : ∀ l : ℕ, dist ((rotation 10 leftCenter)^[l] 0) leftCenter = 1 := by
        intro l
        induction l with
        | zero => norm_num [dist_eq_norm, leftCenter]
        | succ l hl => rw [Function.iterate_succ_apply', dist_rotation, hl]
      exact Metric.mem_ball.mpr (by rw [hd]; norm_num)
  have hc : (rotation 10 leftCenter)^[5] 0 = -2 := by
    rw [iterate_rotation, ← Complex.exp_nat_mul]
    push_cast
    rw [show (5 : ℂ) * -(2 * (Real.pi : ℂ) * Complex.I / 10) =
      -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num [leftCenter]
  simpa [hc, pairMarks] using strictOrbit_subset_orbit 10 3 0 (hx 5)

example :
    0 < diff (exponent 3 pairMarks 10) ∅ false true ∧
      10 / exponent 3 pairMarks 10 {false} = Taylor.order 3 0 := by
  exact ⟨(arbitrary_test 3 pairMarks pairMarks_core (by decide)).mpr pairMarks_motion,
    arbitrary_order 3 pairMarks pairMarks_core (by decide) pairMarks_motion⟩

open TDCSG.Suspension in
example : (fiveChord.path (fiveChord.phase (1 - alpha)) 1).length = 6 ∧
    (tenChord.path (tenChord.phase (1 - beta)) 1).length = 6 := by
  have hα : 1 - alpha ∈ Set.Ico 0 1 := by
    constructor <;> linarith [alpha_mem_Ioo.1, alpha_mem_Ioo.2]
  have hβ : 1 - beta ∈ Set.Ico 0 1 := by
    constructor <;> linarith [beta_mem_Ioo.1, beta_mem_Ioo.2]
  constructor
  · suffices ((fiveChord.path (fiveChord.phase (1 - alpha)) 1).length : ℝ) = 6 by exact_mod_cast this
    rw [fiveChord_path_length hα, clock_eq _ _ _ hα]
    norm_num [show 1 - alpha + 1 * alpha = 1 by ring]
  · suffices ((tenChord.path (tenChord.phase (1 - beta)) 1).length : ℝ) = 6 by exact_mod_cast this
    rw [tenChord_path_length hβ, clock_eq _ _ _ hβ]
    norm_num [show 1 - beta + 1 * beta = 1 by ring]

example (u : ℕ → ℝ) :
    ¬ (∃ n : ℕ, n = 0 ∧ log 2 = ∑ j ∈ Finset.range n, (u (j + 1) - u j)) := by
  rintro ⟨n, rfl, he⟩
  simpa using (log_pos (by norm_num : (1 : ℝ) < 2)).ne' he

example : Module.finrank ℚ (cycleSpace (id : Bool → Bool) id) = 2 := by
  have h : incidence (id : Bool → Bool) id = 0 := by
    apply (Pi.basisFun ℚ Bool).ext
    intro e
    rw [incidence, Basis.constr_basis]
    simp
  change finrank ℚ ↥(LinearMap.ker (incidence (id : Bool → Bool) id)) = 2
  rw [h, LinearMap.ker_zero, finrank_top, finrank_pi]
  decide

example : ∃ w : Marker.Stream, Function.Periodic w 2 ∧ ¬ Function.Periodic w 1 ∧
    Function.Periodic (fun j ↦ Marker.tick (fun i ↦ w (j + i))) 1 := by
  let w := Marker.repeatBlock (fun _ ↦ false) 1
  refine ⟨w, Marker.repeatBlock_periodic _ _, fun h ↦ ?_, ?_⟩
  · have he := h 0
    norm_num [w, Marker.repeatBlock] at he
  · have ht (j : ℕ) : Marker.tick (fun i ↦ w (j + i)) = log 2 / 2 := by
      have hf : Marker.fraction (fun i ↦ w (j + i)) = 0 := by
        unfold Marker.fraction
        suffices (fun k ↦ Marker.digit (fun i ↦ w (j + i)) k) = fun _ ↦ 0 by simp [this]
        funext k
        unfold Marker.digit w Marker.repeatBlock
        split_ifs <;> simp_all
      by_cases hj : j % 2 = 0
      · have hm : w (j + 0) = none := by simp [w, Marker.repeatBlock, hj]
        rw [Marker.tick, ite_eq_left hm, hf]
        simp
      · have hk : (j + 1) % 2 = 0 := by omega
        have hb : w (j + 0) ≠ none := by simp [w, Marker.repeatBlock, hj]
        have hm : w (j + 1) = none := by simp [w, Marker.repeatBlock, hk]
        rw [Marker.tick, ite_eq_right hb, ite_eq_left hm]
    intro j
    exact (ht (j + 1)).trans (ht j).symm

private theorem pairMarks_general : General pairMarks := by
  constructor
  · intro i j h
    have he := congrArg Complex.re h
    cases i <;> cases j <;> first | rfl | norm_num [pairMarks] at he
  · intro i j k hij hki hkj
    cases i <;> cases j <;> cases k <;> contradiction

example : Adj pairMarks_general (taylor 3 pairMarks 10) false true ∧
    10 / weight pairMarks_general (taylor 3 pairMarks 10) false true = Taylor.order 3 0 ∧
    convexHull ℝ (pairMarks '' component pairMarks_general (taylor 3 pairMarks 10) false) =
      convexHull ℝ (pairMarks '' Set.univ) := by
  have he : Forward pairMarks (Taylor.classOf 3 pairMarks) false true := by
    refine ⟨by decide, (Taylor.class_eq_iff 3 pairMarks false true).mpr pairMarks_motion, ?_⟩
    intro k _
    cases k <;> simp
  have hw : 0 < 10 / Taylor.order 3 (pairMarks false) := by
    rcases Taylor.order_cases 3 (pairMarks false) with h | h | h | h <;> rw [h] <;> decide
  have ha := (taylor_adj 3 10 pairMarks_general pairMarks_core).mpr ⟨hw, Or.inl he⟩
  refine ⟨ha, decode_order 3 pairMarks_general pairMarks_core ha, ?_⟩
  rw [taylor_hull 3 10 pairMarks_general pairMarks_core ha]
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  cases i
  · exact ⟨Motion.refl 10 3 _⟩
  · exact pairMarks_motion.map (fun m ↦ m.symm (by decide))

example :
    let x := proj 0 ∘ pairMarks
    let H := exponent 3 pairMarks 10
    H (x ⁻¹' Set.Ioo (x true) (x false)) < H (x ⁻¹' Set.Ico (x true) (x false)) ∧
      H (x ⁻¹' Set.Icc (x true) (x false)) ≤ H (x ⁻¹' Set.Ioc (x true) (x false)) := by
  have hx : Function.Injective (proj 0 ∘ pairMarks) := by
    intro i j h
    cases i <;> cases j <;> first | rfl | norm_num [proj, pairMarks] at h
  have h : proj 0 (pairMarks true) < proj 0 (pairMarks false) := by norm_num [proj, pairMarks]
  apply (taylor_strip_next 3 pairMarks pairMarks_core hx h).mpr
  refine ⟨pairMarks_motion, ?_⟩
  intro k h₁ h₂
  cases k
  · exact (lt_irrefl _ h₂).elim
  · exact (lt_irrefl _ h₁).elim
```

</details>
