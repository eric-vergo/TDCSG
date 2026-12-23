/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

open Filter Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.ArcTomography TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel

namespace TDCSG.ArcTomographyReview

local notation "R" => criticalRadius 5
local notation "S" => necklaceRadius 5

/-- One finite set of centres suffices even if the remaining rows go below the cutoff. -/
theorem uniform_menu {ι : Type*} {t : ℝ} (ht : R < t) :
    ∃ U : Finset ℂ, ∀ s ≥ t, ∃ A : Finset ℂ, A.Nonempty ∧ A ⊆ U ∧
      ∀ (r : ι → ℝ) (δ c : ι → ℂ), (∀ i, R < r i) → Summable c →
        (∀ a : Label, weight a = 0 → reading r δ c (2 * proj a) = 0) →
        ∀ z, ∑ a ∈ A, slice r δ c s (z - a) = 0 := by
  obtain ⟨U, hU⟩ := exists_diskCut_above ht
  refine ⟨U, fun s hs ↦ ?_⟩
  obtain ⟨A, ha, hu, h⟩ := exists_mask_bound_of_diskCut (ι := ι) (ht.trans_le hs) (hU s hs)
  refine ⟨A, ha, hu, fun r δ c hr hc hz z ↦ ?_⟩
  have he := h r δ c hr hc _ dense_labels (fun _ ↦ 0) continuous_const 0 (by
    rintro _ ⟨a, hw, rfl⟩
    simp [hz a hw]) z
  simpa using he

/-- A countable set of distinct radii below the necklace needs no deconvolution. -/
theorem below_necklace (δ c : ℕ → ℂ) (hc : Summable c) (r : ℕ → ℝ)
    (hr : ∀ n, r n ∈ Ioo R S) (hi : Function.Injective r)
    (hz : ∀ a : Label, weight a = 0 → reading r δ c (2 * proj a) = 0) :
    ∀ i, c i = 0 := by
  intro i
  have hfit : ∀ p ∈ {p : ℂ | ∃ a : Label, weight a = 0 ∧ p = 2 * proj a},
      ‖reading r δ c p - (fun _ ↦ (0 : ℂ)) p‖ ≤ 0 := by
    rintro _ ⟨a, hw, rfl⟩
    simp [hz a hw]
  simpa using norm_le_of_unique_radius (fun n ↦ (hr n).1) hc dense_labels
    continuous_const hfit i (fun _ _ he ↦ hi he)

/-- A point strictly below the necklace already has a nonempty test mask. -/
theorem intermediate :
    ∃ s ∈ Ioo R S, ∃ A : Finset ℂ, A.Nonempty ∧
      ∀ (r : ℕ → ℝ) (δ c : ℕ → ℂ), (∀ i, R < r i) → Summable c →
        (∀ a : Label, weight a = 0 → reading r δ c (2 * proj a) = 0) →
        ∀ z, ∑ a ∈ A, slice r δ c s (z - a) = 0 := by
  obtain ⟨s, hs, hs'⟩ := exists_between criticalRadius_five_lt_necklaceRadius
  exact ⟨s, ⟨hs, hs'⟩, exists_mask hs⟩

/-- The coefficient bound `2 * ε` against continuous backgrounds is sharp. -/
theorem sharp (s : ℝ) (p : ℂ) :
    ‖reading (fun _ : Unit ↦ s) (fun _ ↦ 0) (fun _ ↦ 2) p - 1‖ = 1 := by
  classical
  by_cases hp : p ∈ closedSublevel s <;> norm_num [reading, measurement, tsum_fintype, hp]

/-- Opposite coefficients on the same row cancel on the entire plane. -/
theorem repeated (s : ℝ) (x p : ℂ) :
    reading (fun _ : Bool ↦ s) (fun _ ↦ x) (fun b ↦ if b then 1 else -1) p = 0 := by
  classical
  rw [reading, measurement, tsum_fintype, Fintype.sum_bool]
  by_cases h : p - x ∈ closedSublevel s <;> simp [h]

/-- Even a single row at a subcritical radius is invisible. -/
theorem subcritical {s : ℝ} (hs : s < R) (x p : ℂ) :
    reading (fun _ : Unit ↦ s) (fun _ ↦ x) (fun _ ↦ 1) p = 0 := by
  have hn : p - x ∉ closedSublevel s := fun h ↦
    hs.not_ge (((isLeast_seedThreshold five_radii).2 (mem_range_self _)).trans h)
  simp [reading, measurement, tsum_fintype, hn]

/-- At distinct increasing radii the all-ones series eventually adds one at
every physical site. Lean assigns zero to its divergent infinite sum. -/
theorem nonsummable (p : ℂ) :
    ¬ Summable (fun _ : ℕ ↦ (1 : ℂ)) ∧
      reading (fun n : ℕ ↦ S + n) (fun _ ↦ 0) (fun _ ↦ 1) p = 0 := by
  have hn : ¬ Summable (fun _ : ℕ ↦ (1 : ℂ)) := by simp [summable_const_iff]
  refine ⟨hn, tsum_eq_zero_of_not_summable ?_⟩
  apply mt (summable_congr_atTop (g₁ := fun _ ↦ (1 : ℂ)) ?_).mp hn
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (seedThreshold 5 p - S))] with n h
  rw [sub_zero]
  exact indicator_of_mem (by change seedThreshold 5 p ≤ S + n; linarith) _

/-- Translate, seed, rotational index and radius are allowed to vary together. -/
theorem shifted (cancel : ∀ A : Finset ℂ, A.Nonempty → ∀ d : ℂ → ℂ, Summable d →
    (∀ z, ∑ a ∈ A, d (z - a) = 0) → ∀ z, d z = 0)
    (r : ℕ → ℝ) (x u c : ℕ → ℂ) (j : ℕ → Fin 5)
    (hr : ∀ n, R < r n) (hx : ∀ n, seedThreshold 5 (x n) ≤ r n) (hc : Summable c)
    (hi : Function.Injective (fun n ↦ (· + u n) '' sample (x n) (j n) (r n)))
    (hz : ∀ p, ∑' n, ((· + u n) '' sample (x n) (j n) (r n)).indicator (fun _ ↦ c n) p = 0) :
    ∀ n, c n = 0 :=
  eq_zero_of_chart cancel hi (fun n ↦ ⟨r n, x n, j n, u n, hr n, hx n, rfl⟩) hc hz

/-- Finite combinations of arbitrary distinct translations of a single actual
chart satisfy the estimate with no independence assumption on their readings. -/
theorem finite_translates {m : ℕ} {s ε : ℝ} (hs : R < s) (j : Fin 5)
    (u c : Fin m → ℂ) (hu : Function.Injective u)
    (h : ∀ p, ‖∑' i, ((· + u i) '' sample 0 j s).indicator (fun _ ↦ c i) p‖ ≤ ε) :
    ∀ i, ‖c i‖ ≤ 2 ^ m * ε := by
  have hinj : Function.Injective (fun i ↦ (· + u i) '' sample 0 j s) := by
    intro i k he
    dsimp only at he
    have hmem (p v : ℂ) : p - v ∈ sample 0 j s ↔ p ∈ (· + v) '' sample 0 j s := by
      constructor
      · exact fun hp ↦ ⟨_, hp, sub_add_cancel _ _⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    apply hu
    apply sub_eq_zero.mp
    apply sample_aperiodic hs (zero_mem_closedSublevel hs.le) j
    intro z
    have eq : z + u i - u i ∈ sample 0 j s ↔ z + u i - u k ∈ sample 0 j s := by
      rw [hmem, hmem, he]
    simpa only [add_sub_cancel_right, add_sub_assoc] using eq
  intro i
  have he := norm_le_of_finite_charts hinj (fun _ ↦ hs)
    (x := fun _ ↦ 0) (u := u) (j := fun _ ↦ j)
    (fun _ ↦ zero_mem_closedSublevel hs.le) (fun _ ↦ rfl)
    (hasSum_fintype _).summable h i (toFinite _)
  have hε := (norm_nonneg _).trans (h 0)
  refine he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hε)
  simpa using ncard_le_ncard (subset_univ {k | c k ≠ 0 ∧ s = s})

/-- The radius `S + n` supports `n + 1` possible offsets, with no uniform bound. -/
theorem growing_slices (c : (Σ n : ℕ, Fin (n + 1)) → ℂ) (hc : Summable c)
    (h : ∀ a : Label, weight a = 0 →
      reading (fun i ↦ S + i.1) (fun i ↦ (i.2.val : ℂ)) c (2 * proj a) = 0) :
    ∀ i, c i = 0 := by
  refine eq_zero_of_finite_slices (fun i ↦ ?_) ?_ hc ?_ h
  · exact criticalRadius_five_lt_necklaceRadius.trans_le (le_add_of_nonneg_right (by positivity))
  · rintro ⟨n, i⟩ ⟨m, k⟩ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have hn : n = m := by exact_mod_cast add_left_cancel h₁
    subst m
    have hi : i.val = k.val := by exact_mod_cast h₂
    rw [Fin.ext hi]
  · intro s
    by_cases hs : ∃ n : ℕ, S + n = s
    · obtain ⟨n, rfl⟩ := hs
      apply (finite_range (fun i : Fin (n + 1) ↦ (⟨n, i⟩ : Σ m : ℕ, Fin (m + 1)))).subset
      rintro ⟨m, i⟩ ⟨-, he⟩
      have hm : m = n := by exact_mod_cast add_left_cancel he
      subst m
      exact mem_range_self _
    · exact finite_empty.subset fun i hi ↦ (hs ⟨i.1, hi.2⟩).elim

#print axioms DiskCut.exists_contact
#print axioms DiskCut.locally_disk
#print axioms uncountable_frontier
#print axioms exists_diskCut_above
#print axioms exists_diskCut
#print axioms DiskCut.exists_mask
#print axioms summable_slice
#print axioms slice_eq
#print axioms sum_slice_eq
#print axioms summable_measurement
#print axioms exists_mask_limit
#print axioms dense_labels
#print axioms exists_mask_bound
#print axioms norm_le_of_unique_radius
#print axioms exists_mask_bound_of_diskCut
#print axioms exists_mask
#print axioms eq_zero_of_reading
#print axioms slice_zero_of_continuous
#print axioms eq_zero_of_chart
#print axioms exists_aligned_group
#print axioms finite_mask_bound
#print axioms norm_slice_le
#print axioms norm_le_of_finite_radius
#print axioms eq_zero_of_finite_slices
#print axioms norm_le_of_finite_charts
#print axioms eq_zero_of_finite_charts
#print axioms uniform_menu
#print axioms below_necklace
#print axioms intermediate
#print axioms sharp
#print axioms repeated
#print axioms subcritical
#print axioms nonsummable
#print axioms shifted
#print axioms finite_translates
#print axioms growing_slices

end TDCSG.ArcTomographyReview
