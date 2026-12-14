/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.CriticalRadius.SevenDirectionGeometry
import TDCSG.CriticalRadius.SevenDirectionSearch

/-!
# Directions at the boundaries of substituted blocks

At a fixed disk label and near a common offset, at most three directions
can enter or leave a block below the longest sevenfold chord. This gives
a quantitative exclusion for any coding whose block boundaries return
to that offset. Interior directions need not satisfy the same restriction.
-/

public section

open Set

namespace TDCSG.CriticalRadius.SwitchSubstitution

open FoldedWalk

local notation "ζ" => zeta 7

private theorem near_card {w q p : ℂ} {R : ℝ} (hw : ‖w‖ = 2) (hr : R < ‖1 - ζ ^ 3‖)
    (S : Finset (Fin 7)) (hs : ∀ j ∈ S, dist p (q + w * ζ ^ (j : ℕ)) ≤ R) :
    S.card ≤ 3 := by
  let f (j : Fin 7) := j + 3
  have hd : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    rintro _ hj h
    obtain ⟨j, hk, rfl⟩ := Finset.mem_image.mp h
    have hle := (dist_triangle_left (q + w * ζ ^ (j : ℕ)) (q + w * ζ ^ (f j : ℕ)) p).trans
      (add_le_add (hs j hk) (hs _ hj))
    have he : ζ ^ (f j : ℕ) = ζ ^ (j : ℕ) * ζ ^ 3 := by
      rw [show f j = j + 3 from rfl, Fin.val_add, ← pow_eq_pow_mod _
        (zeta_pow_order (n := 7) (by decide)), pow_add]
      rfl
    rw [dist_add_left, dist_eq_norm, he, ← mul_sub, ← mul_one_sub, norm_mul,
      hw, norm_mul, norm_pow, show ‖ζ‖ = 1 from Letter.norm_factor .., one_pow] at hle
    linarith
  have hc := Finset.card_le_univ (S ∪ S.image f)
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective S
    (show Function.Injective f from fun _ _ h ↦ add_right_cancel h), Fintype.card_fin] at hc
  omega

variable {r : ℝ} {a c : ℕ → ℂ} {k : ℕ → Fin 7} {p d : ℂ}

/-- At a common disk label, the incident directions within a spatial
tolerance of a given offset fit in a set of size at most three. -/
theorem near_boundary {ε : ℝ} (hr : r + ε < ‖1 - ζ ^ 3‖)
    (hc : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hs : ∀ i, c (i + 1) ≠ c i) (ha : ∀ i, dist p (a i) ≤ r)
    (hk : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) (q : ℂ) :
    ∃ S : Finset (Fin 7), S.card ≤ 3 ∧ ∀ i,
      (c i = d ∧ dist q (a i) ≤ ε ∨ c (i + 1) = d ∧ dist q (a (i + 1)) ≤ ε) → k i ∈ S := by
  classical
  let w := -2 * d
  have hw : ‖w‖ = 2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl <;> simp [w, leftCenter, rightCenter]
  let S := Finset.univ.filter fun j : Fin 7 ↦ dist p (q + w * ζ ^ (j : ℕ)) ≤ r + ε
  refine ⟨S, near_card hw hr S (fun _ h ↦ (Finset.mem_filter.mp h).2), fun i h ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have ho : c (i + 1) = -c i := by
    have h₁ := hc i
    have h₂ := hc (i + 1)
    have hne := hs i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, leftCenter, rightCenter] at h₁ h₂
    rcases h₁ with h | h <;> rcases h₂ with h' | h' <;> simp [h, h'] at hne ⊢
  have hstep := hk i
  rw [ho] at hstep
  rcases h with ⟨he, hq⟩ | ⟨he, hq⟩
  · have hx : a (i + 1) = a i + w * ζ ^ (k i : ℕ) := by
      dsimp [w]
      rw [← he]
      linear_combination hstep
    apply (dist_triangle p (a (i + 1)) _).trans
    apply add_le_add (ha _)
    rwa [hx, dist_add_right, dist_comm]
  · have hx : a i = a (i + 1) + w * ζ ^ (k i : ℕ) := by
      dsimp [w]
      rw [← he, ho]
      linear_combination -hstep
    apply (dist_triangle p (a i) _).trans
    apply add_le_add (ha _)
    rwa [hx, dist_add_right, dist_comm]

/-- At least four directions occur but never touch the chosen disk label
within a quarter unit of the proposed common boundary point. -/
theorem remote_seven (hr : r ≤ 1.6236) (hi : (range a).Infinite)
    (hc : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hs : ∀ i, c (i + 1) ≠ c i) (ha : ∀ i, dist p (a i) ≤ r)
    (hk : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) (q : ℂ) :
    ∃ S : Finset (Fin 7), 4 ≤ S.card ∧ (∀ j ∈ S, ∃ i, k i = j) ∧
      ∀ i, k i ∈ S → (c i = d → 1 / 4 < dist q (a i)) ∧
        (c (i + 1) = d → 1 / 4 < dist q (a (i + 1))) := by
  obtain ⟨T, ht, he⟩ := near_boundary
    (show r + 1 / 4 < ‖1 - ζ ^ 3‖ by linarith [Seven.one_point_nine_lt_norm_one_sub_zeta_cube])
    hc hs ha hk hd q
  have hall := Seven.range_eq_univ_of_infinite_alternating_switch_walk hr hi hc hs ha hk
  refine ⟨Tᶜ, ?_, fun j _ ↦ show j ∈ range k from hall.symm ▸ mem_univ j, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro i h
    have hnot := Finset.mem_compl.mp h
    exact ⟨fun hd ↦ lt_of_not_ge fun hle ↦ hnot (he i (.inl ⟨hd, hle⟩)),
      fun hd ↦ lt_of_not_ge fun hle ↦ hnot (he i (.inr ⟨hd, hle⟩))⟩

end TDCSG.CriticalRadius.SwitchSubstitution

end
