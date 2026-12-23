/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent downstream checks for the finite switch and star synthesis -/

open TDCSG TDCSG.Five TDCSG.CriticalRadius.Sturmian TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Physics.Code

namespace SwitchReview

private def initial : Word 4 := fun _ ↦ false

private noncomputable def standardSites : Fin 4 × Site → ℂ :=
  antipodal (FiniteSwitch.twice 4) initial FiniteSwitch.p

private noncomputable def starSites : Fin 4 × Site → ℂ :=
  antipodal (StarTable.order 3) initial FiniteSwitch.p

private def shifted (a : Fin 13) : Bool := decide (a.val % 2 = 1)

private def generators : List Letter := [.a, .bInv, .aInv, .b]

/-- Enumerate the exact model by expanding every accessible neighbor at each step. -/
private def ball (a b : ℤ) : ℕ → List Cyc
  | 0 => [FiniteSwitch.zero]
  | n + 1 =>
    let seen := ball a b n
    (seen ++ seen.flatMap (fun x ↦
      (generators.filter fun l ↦ Cyc.memCheckAt a b (Cyc.center l) x).map
        (fun l ↦ FiniteSwitch.model.step l x))).eraseDups

private def parallel (x y : Cyc) : Bool :=
  let xy := x.conj.mul y
  xy.c1 == 0 && xy.c2 == xy.c3

private def lines (s : List Cyc) : List Cyc :=
  (s.filter (· != FiniteSwitch.zero)).foldl
    (fun seen x ↦ if seen.any (parallel x) then seen else x :: seen) []

/-- The list can be recovered from the model without starting from the published routes.
Squared radius three also checks a concrete parameter strictly below the switch. -/
theorem frontier :
    (ball 3 0 3).length = 9 ∧ ball 3 0 3 = ball 3 0 4 ∧
    (ball 7 (-2) 8).length = 71 ∧ ball 7 (-2) 8 = ball 7 (-2) 9 ∧
    (ball 7 (-2) 8).all (fun x ↦ (FiniteSwitch.symmetric FiniteSwitch.representatives).contains x) ∧
    (lines (ball 7 (-2) 8)).length = 27 ∧
    ((ball 7 (-2) 8).filter FiniteSwitch.rightCheck).length = 34 := by
  decide +kernel

/-- The placed points for any two enumerations of these eight pairs are the same. -/
private theorem range_pairs (e : Fin 4 × Bool ≃ Fin 8) :
    Set.range (antipodal e initial FiniteSwitch.p) =
      {z | ∃ i : Fin 8, z = FiniteSwitch.p i ∨ z = -FiniteSwitch.p i} := by
  ext z
  constructor
  · rintro ⟨⟨j, a, c⟩, rfl⟩
    refine ⟨e (j, a), ?_⟩
    cases c <;> simp [antipodal, initial]
  · rintro ⟨i, hi⟩
    obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
    rcases hi with rfl | rfl
    · exact ⟨(j, a, false), by simp [antipodal, initial]⟩
    · exact ⟨(j, a, true), by simp [antipodal, initial]⟩

private theorem stable_standard : StableTable standardSites (PatternSynthesis.row (m := 4)) := by
  have h := (FiniteSwitch.four (FiniteSwitch.twice 4) initial).2
  change StableTable standardSites (fun i ↦ walk (FiniteSwitch.twice 4) (fun _ ↦ false) i.val) at h
  simpa only [FiniteSwitch.twice_walk] using h

private theorem stable_star : StableTable starSites (StarTable.row 3) :=
  (FiniteSwitch.four (StarTable.order 3) initial).2

theorem same_points_different_menu :
    Set.range standardSites = Set.range starSites ∧
      Realizable standardSites (![false, true, true, true] : Word 4) ∧
      ¬ Realizable starSites (![false, true, true, true] : Word 4) := by
  refine ⟨(range_pairs _).trans (range_pairs _).symm, ?_, ?_⟩
  · refine (stable_standard.at_center.2 _).mpr ⟨5, funext fun j ↦ ?_⟩
    revert j
    decide
  · intro h
    obtain ⟨i, hi⟩ := (stable_star.at_center.2 _).mp h
    have hn : ∀ i : Fin 8, ∃ j : Fin 4,
        (![false, true, true, true] : Word 4) j ≠ StarTable.row 3 i j := by decide
    obtain ⟨j, hj⟩ := hn i
    exact hj (congrFun hi j)

private def masked : Word 3 := ![true, false, true]

/-- A genuinely repeated walk and its exact affine menu at the threshold. -/
theorem repeated_walk :
    ∃ z : Fin 3 × Site → ℂ,
      (∀ x, z x ∈ orbit 5 5 FiniteSwitch.radius FiniteSwitch.radius 0) ∧
      StableTable z (fun i ↦ walk (consecutive 3) masked i.val) ∧
      walk (consecutive 3) masked 0 = walk (consecutive 3) masked 2 ∧
      ¬ Realizable z (fun _ ↦ false) := by
  obtain ⟨z, hz, hs⟩ := (FiniteSwitch.menu_iff (m := 3) (by decide) (by decide)
    (consecutive 3) masked).mpr le_rfl
  refine ⟨z, hz, hs, funext fun j ↦ ?_, ?_⟩
  · revert j
    decide
  · intro h
    obtain ⟨i, hi⟩ := (hs.at_center.2 _).mp h
    have hn : ∀ i : Fin 6, ∃ j : Fin 3, walk (consecutive 3) masked i.val j = true := by decide
    obtain ⟨j, hj⟩ := hn i
    exact Bool.false_ne_true ((congrFun hi j).trans hj)

/-- At the width limit, realize one walk with a nonconstant initial mask. -/
theorem width_thirteen :
    ∃ z : Fin 13 × Site → ℂ,
      (∀ x, z x ∈ orbit 5 5 FiniteSwitch.radius FiniteSwitch.radius 0) ∧
      StableTable z (fun i ↦ walk (FiniteSwitch.twice 13) shifted i.val) :=
  (FiniteSwitch.all_walks_iff (m := 13) (by decide)).mpr (by decide) _ _

/-- Spare orbit sites cannot be used to turn the threshold orbit into a
centered, stable realization of any distinct twenty-eight-row table. -/
theorem width_fourteen_obstruction :
    (∃ z : Fin 14 × Site → ℂ, Function.Injective z ∧
      ∀ x, z x ∈ orbit 5 5 FiniteSwitch.radius FiniteSwitch.radius 0) ∧
    ∀ z : Fin 14 × Site → ℂ, (∀ x, z x ∈ orbit 5 5 FiniteSwitch.radius FiniteSwitch.radius 0) →
      ¬ StableTable z (PatternSynthesis.row (m := 14)) := by
  refine ⟨FiniteSwitch.sites_at_iff.mpr (by decide), fun _ hz ht ↦ ?_⟩
  exact (by decide : ¬ 14 ≤ 13) (FiniteSwitch.stable_bound hz (PatternSynthesis.row_injective _) ht)

theorem site_boundaries :
    (∃ z : Fin 17 × Site → ℂ, Function.Injective z ∧
      ∀ x, z x ∈ orbit 5 5 FiniteSwitch.radius FiniteSwitch.radius 0) ∧
    (¬ ∃ z : Fin 18 × Site → ℂ, Function.Injective z ∧
      ∀ x, z x ∈ orbit 5 5 FiniteSwitch.radius FiniteSwitch.radius 0) ∧
    ¬ ∃ z : Fin 3 × Site → ℂ, Function.Injective z ∧
      ∀ x, z x ∈ orbit 5 5 1 1 0 := by
  refine ⟨FiniteSwitch.sites_at_iff.mpr (by decide),
    fun h ↦ (by decide : ¬ 18 ≤ 17) (FiniteSwitch.sites_at_iff.mp h), ?_⟩
  rintro ⟨z, hz, ho⟩
  have hr : 1 < FiniteSwitch.radius := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have h₁ : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
    unfold FiniteSwitch.radius
    simpa using (Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 < 6 - Real.sqrt 5))
  exact hr.not_ge (FiniteSwitch.necessary (by decide) hz ho)

/-- The two exact menus from the same physical points have different code dimensions. -/
theorem qubit_separation :
    (∃ V : Fin 2 → Word 4 → ℂ, IsCode V ∧
      (∀ i w, V i w ≠ 0 → Realizable standardSites w) ∧ ∀ x, Recoverable V {x}) ∧
    (¬ ∃ V : Fin 2 → Word 4 → ℂ, IsCode V ∧
      (∀ i w, V i w ≠ 0 → Realizable starSites w) ∧ ∀ x, Recoverable V {x}) := by
  constructor
  · obtain ⟨V, hc, hs, hr⟩ :=
      (PatternCapacity.exists_iff (m := 4) (k := 2) (by decide) (by decide)).mpr (by decide)
    refine ⟨V, hc, fun i w hw ↦ (stable_standard.at_center.2 _).mpr ?_, hr⟩
    obtain ⟨j, hj⟩ := hs i w hw
    exact ⟨j, hj.symm⟩
  · rintro ⟨V, hc, hs, hr⟩
    have hsup : StarCapacity.Supported V := by
      intro i w hw
      obtain ⟨j, hj⟩ := (stable_star.at_center.2 _).mp (hs i w hw)
      obtain ⟨⟨t, b⟩, rfl⟩ := (StarTable.index 3).surjective j
      exact ⟨t, b, (StarTable.row_index t b).symm.trans hj.symm⟩
    exact (by decide : ¬ 6 ≤ 3) (StarCapacity.qubit_iff.mp ⟨V, hc, hsup, hr⟩)

/-- Test both sides of the seven-site threshold and test logical dimension above two. -/
theorem star_capacity_boundaries :
    ¬ StarCapacity.Achievable 5 2 ∧
    (∃ V : Fin 2 → Word 7 → ℂ, IsCode V ∧ StarCapacity.Supported V ∧
      ∀ x, Recoverable V {x}) ∧ ¬ StarCapacity.Achievable 12 3 := by
  exact ⟨fun h ↦ (by decide : ¬ 6 ≤ 5) (StarCapacity.qubit_iff.mp h),
    StarCapacity.qubit_iff.mpr (by decide), fun h ↦ (by decide : ¬ 3 ≤ 2) h.dim_le⟩

private def tapOrder : Equiv.Perm (Fin 4) := Equiv.swap 0 3

private def taps (j : Fin 4) : ℕ := (tapOrder j).val * 2

/-- The permuted tap list still reads a maximal language at slope 4/9. -/
theorem permuted_language :
    (PatternSynthesis.language (4 / 9) taps).card = 8 := by
  classical
  let T (i : Fin 8) (j : Fin 4) : Bool := PatternSynthesis.row i (tapOrder j)
  have hi : Function.Injective T := by
    intro i k he
    apply PatternSynthesis.row_injective 4
    funext j
    obtain ⟨l, rfl⟩ := tapOrder.surjective j
    exact congrFun he l
  apply le_antisymm (PatternSynthesis.card_language_le (m := 4) (by decide) _ _)
  calc
    8 = (Finset.univ.image T).card := by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      let phase : ℝ := 0 + PatternSynthesis.start (m := 4) i * (4 / 9)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, phase, ?_⟩
      intro j
      dsimp only [phase]
      rw [← PatternSynthesis.bit_shift, ← show PatternSynthesis.slope 4 = 4 / 9 by
        norm_num [PatternSynthesis.slope]]
      exact PatternSynthesis.periodic_table (m := 4) (by decide) i (tapOrder j)

/-- The full-size mechanical control still excludes the star, even if each
row is chosen independently in the closure and uses the same column mask. -/
theorem mechanical_counterprobe (mask : Word 4) :
    ¬ ∀ i : Fin 8, ∃ w ∈ closure (Set.range (bit (4 / 9))),
      ∀ j, w (taps j) = (mask j ^^ StarTable.row 3 i j) :=
  StarTable.not_in_closure (show 3 ≤ 3 by decide) _ _ _

/-- At the necklace radius the same row order can be used for adaptive
sensors and plane cuts from any admissible seed. -/
theorem common_star {r : ℝ} {E : Set ℂ} {seed : ℂ}
    (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E)
    (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ (z : Fin 4 × Site → ℂ) (a : Fin 4 → Label),
      (∀ x, z x ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
      StableTable z (StarTable.row 3) ∧
      (∀ j, Label.weight (a j) = 0) ∧ Function.Injective (Label.internal ∘ a) ∧
      TDCSG.Walls.SwitchTable.Installed r E (Label.internal ∘ a) initial (StarTable.row 3) :=
  common_walk hr (show 0 < 4 by decide) hE seed hs (StarTable.order 3) initial

#print axioms frontier
#print axioms FiniteSwitch.at_switch
#print axioms FiniteSwitch.centered_bound
#print axioms FiniteSwitch.all_walks_iff
#print axioms FiniteSwitch.sites_iff
#print axioms same_points_different_menu
#print axioms repeated_walk
#print axioms width_thirteen
#print axioms width_fourteen_obstruction
#print axioms site_boundaries
#print axioms qubit_separation
#print axioms star_capacity_boundaries
#print axioms permuted_language
#print axioms mechanical_counterprobe
#print axioms common_star
#print axioms StarTable.mechanical_iff
#print axioms StarTable.small
#print axioms StarCapacity.capacity
#print axioms installed_perm_iff
#print axioms common_walk

end SwitchReview
