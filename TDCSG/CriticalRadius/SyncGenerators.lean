/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RaySync
import TDCSG.CriticalRadius.CyclotomicSize
import TDCSG.CriticalRadius.FrameTileConverse
import TDCSG.ForMathlib.LagDisplacements

/-!
# Small generators realized by repeated blocks

Arbitrarily short translations between copies of a fixed-length switch block supply
three bounded steps in a subgroup with a proper integer height. The third has infinite
order modulo the integer span of the first two, but lies in their real span.
-/

@[expose] public section

open Complex Set

namespace TDCSG.CriticalRadius

/-- A translation realized by two blocks of `L` switches with identical physical labels. -/
def IsSwitchBlockTranslation (a c : ℕ → ℂ) (L : ℕ) (z : ℂ) : Prop :=
  ∃ i j, ∀ t ≤ L, c (i + t) = c (j + t) ∧ a (j + t) - a (i + t) = z

variable {n L : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}

private theorem IsSwitchRay.exists_small_block_translation (hn : n ≠ 0)
    (h : IsSwitchRay n r p a c) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, IsSwitchBlockTranslation a c L z ∧ z ≠ 0 ∧ ‖z‖ < ε := by
  let l (i : ℕ) (t : Fin (L + 1)) := (a (i + t) - a i, c (i + t))
  let D (t : Fin (L + 1)) := lagDisplacements a t ×ˢ ({leftCenter, rightCenter} : Set ℂ)
  have hD (t) : (D t).Finite :=
    (finite_lagDisplacements (finite_range_switch_displacement hn h.center h.step) t).prod
      ((finite_singleton rightCenter).insert leftCenter)
  have hl : (range l).Finite := (Set.Finite.pi hD).subset (by
    rintro _ ⟨i, rfl⟩ t _
    exact ⟨mem_range_self i, h.center _⟩)
  obtain ⟨i, j, _, _, hne, hd, _, he⟩ := h.exists_close_starts hl 0 ε hε
  refine ⟨a j - a i, ⟨i, j, fun t ht ↦ ?_⟩, sub_ne_zero.2 hne.symm, ?_⟩
  · have he' : (a (i + t) - a i, c (i + t)) = (a (j + t) - a j, c (j + t)) :=
      congrFun he ⟨t, Nat.lt_succ_of_le ht⟩
    obtain ⟨ha, hc⟩ := Prod.mk.inj he'
    exact ⟨hc, by linear_combination -ha⟩
  · rwa [← dist_eq_norm']

private theorem IsSwitchBlockTranslation.isIntegral {z : ℂ} (hz : IsSwitchBlockTranslation a c L z)
    (hn : n ≠ 0) (h : IsSwitchRay n r p a c) : IsIntegral ℤ z := by
  obtain ⟨i, j, ht⟩ := hz
  obtain ⟨w, hw, hi, _⟩ := cyclotomicSize_sub_of_switch hn h.center h.step
    (s := 0) (L := i + j) (Nat.zero_le j) (by omega) (Nat.zero_le i) (by omega)
  have he : a j - a i = z := (ht 0 (Nat.zero_le _)).2
  rw [← he]
  exact hw ▸ hi.map ((cyclotomicField n).val.restrictScalars ℤ)

private theorem IsSwitchRay.exists_short_third_translation (hn : n ≠ 0)
    (h : IsSwitchRay n r p a c) (L : ℕ) {ε : ℝ} (hε : 0 < ε) {v w : ℂ}
    (hv : IsIntegral ℤ v) (hw : IsIntegral ℤ w) (hdet : determinant v w ≠ 0) :
    ∃ (d : ℂ) (α β : ℝ), IsSwitchBlockTranslation a c L d ∧ ‖d‖ < ε ∧
      d = α • v + β • w ∧ (determinant v d = 0 → β = 0) ∧
      ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w := by
  obtain ⟨δ, hδ, hb⟩ := exists_integral_displacement_bound hv hw hdet
  obtain ⟨d, hd, hne, hlt⟩ := h.exists_small_block_translation hn L (lt_min hε hδ)
  obtain ⟨α, β, _, _, he, hβ, ho⟩ :=
    hb d (hd.isIntegral hn h) hne (hlt.trans_le (min_le_right _ _))
  exact ⟨d, α, β, hd, hlt.trans_le (min_le_left _ _), he, hβ, ho⟩

/-- The generators for the bounded steps argument can all be realized by pairs of
matching blocks of any prescribed length. -/
theorem IsSwitchRay.exists_small_sync_generators_of_block (hn : n ≠ 0)
    (h : IsSwitchRay n r p a c) (L : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (v w d : ℂ) (α β : ℝ), d = α • v + β • w ∧
      (∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w) ∧ ‖v‖ + ‖w‖ + ‖d‖ < η ∧
      (∀ z ∈ ({v, w, d} : Set ℂ), IsSwitchBlockTranslation a c L z) ∧
      ∃ (H : AddSubgroup ℂ) (f : H →+ ℤ),
        (∀ (B : ℤ) (R : ℝ), {z : H | |f z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        v ∈ H ∧ w ∈ H ∧ d ∈ H := by
  have hε : 0 < η / 3 := by positivity
  obtain ⟨v, hv, hv₀, hvlt⟩ := h.exists_small_block_translation hn L hε
  have hvi := hv.isIntegral hn h
  by_cases hpair : ∃ w, IsSwitchBlockTranslation a c L w ∧ ‖w‖ < η / 3 ∧ determinant v w ≠ 0
  · obtain ⟨w, hw, hwlt, hdet⟩ := hpair
    obtain ⟨d, α, β, hd, hdlt, he, _, ho⟩ :=
      h.exists_short_third_translation hn L hε hvi (hw.isIntegral hn h) hdet
    refine ⟨v, w, d, α, β, he, ho, by linarith, ?_, exists_addSubgroup_with_proper_height hdet ho⟩
    rintro z (rfl | rfl | rfl)
    · exact hv
    · exact hw
    · exact hd
  -- In the collinear case a quarter-turn supplies a second coordinate only for the proof.
  have hI : IsIntegral ℤ I :=
    IsIntegral.of_pow (n := 2) (by norm_num) (I_sq ▸ (isIntegral_one (R := ℤ) (B := ℂ)).neg)
  have hdet : determinant v (I * v) ≠ 0 := by
    rw [determinant_I_mul]
    exact mul_ne_zero two_ne_zero (normSq_pos.2 hv₀).ne'
  obtain ⟨d, α, β, hd, hdlt, he, hβ, ho⟩ :=
    h.exists_short_third_translation hn L hε hvi (hI.mul hvi) hdet
  have hβ₀ := hβ (not_ne_iff.1 (fun h' ↦ hpair ⟨d, hd, hdlt, h'⟩))
  obtain ⟨H, f, hp, hvH, _, hdH⟩ := exists_addSubgroup_with_proper_height hdet ho
  refine ⟨v, 0, d, α, 0, by simpa [hβ₀] using he, ?_, by rw [norm_zero]; linarith,
    ?_, H, f, hp, hvH, H.zero_mem, hdH⟩
  · intro k hk i j
    simpa using ho k hk i 0
  · rintro z (rfl | rfl | rfl)
    · exact hv
    · exact ⟨0, 0, fun t _ ↦ ⟨rfl, sub_self _⟩⟩
    · exact hd

/-- Three arbitrarily small displacements between equally labelled states suffice
for bounded steps in a subgroup with a proper integer height. -/
theorem IsSwitchRay.exists_small_sync_generators (hn : n ≠ 0)
    (h : IsSwitchRay n r p a c) {η : ℝ} (hη : 0 < η) :
    ∃ (v w d : ℂ) (α β : ℝ), d = α • v + β • w ∧
      (∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w) ∧ ‖v‖ + ‖w‖ + ‖d‖ < η ∧
      (∀ z ∈ ({v, w, d} : Set ℂ), ∃ i j, c i = c j ∧ a j - a i = z) ∧
      ∃ (H : AddSubgroup ℂ) (f : H →+ ℤ),
        (∀ (B : ℤ) (R : ℝ), {z : H | |f z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        v ∈ H ∧ w ∈ H ∧ d ∈ H := by
  obtain ⟨v, w, d, α, β, he, ho, hlt, htrans, hp⟩ := h.exists_small_sync_generators_of_block hn 0 hη
  refine ⟨v, w, d, α, β, he, ho, hlt, fun z hz ↦ ?_, hp⟩
  obtain ⟨i, j, hblock⟩ := htrans z hz
  exact ⟨i, j, hblock 0 le_rfl⟩

end TDCSG.CriticalRadius

end
