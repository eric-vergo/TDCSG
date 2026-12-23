/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Public checks for stable and unstable base-512 masks
-/

open Polynomial Finset
open TDCSG.Continuation.Mahler.Poles.Stride.Phase
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512.PhaseStability

namespace PhaseStabilityChecks

/-- All masks with at least thirteen positions have Lipschitz inverses. -/
theorem thirteen_stable {S : Finset ℕ} (hs : S ⊆ times) (hc : 13 ≤ S.card) :
    Stable S := by
  have hcount : S.card ≤ ((phases S) ×ˢ range 4).card := by
    apply card_le_card_of_injOn (fun t ↦ (t % 9, t / 9))
    · intro t ht
      have hl := mem_range.mp (mem_filter.mp (hs ht)).1
      exact mem_product.mpr ⟨mem_image_of_mem _ ht, mem_range.mpr (by dsimp; omega)⟩
    · intro t _ u _ he
      obtain ⟨ha, hb⟩ := Prod.mk.inj he
      omega
  rw [card_product, card_range] at hcount
  exact (stable_iff hs (by omega)).mpr (by omega)

/-- A complete row and a single external pair, plus four singletons. -/
theorem one_pair :
    Stable {1, 10, 19, 28, 2, 29, 4, 5, 7, 8} :=
  (stable_iff (by decide) (by decide)).mpr (by decide)

/-- Four incomplete rows and only ten positions. -/
theorem incomplete :
    Stable {1, 10, 19, 2, 11, 29, 4, 13, 5, 14} :=
  (stable_iff (by decide) (by decide)).mpr (by decide)

/-- The row and pair estimate even handles this eight-position design. -/
theorem eight_positions {p q : ℂ[X]} (hp : Valid 8 p) (hq : Valid 8 q) {δ : ℝ}
    (hδ : 0 ≤ δ) (he : ∀ t ∈ ({1, 10, 19, 28, 2, 29, 4, 5} : Finset ℕ),
      ‖sample 512 p t - sample 512 q t‖ ≤ δ) (i : ℕ) :
    ‖p.coeff i - q.coeff i‖ ≤ 54000000000 * Real.log 512 * δ := by
  let S : Finset ℕ := {1, 10, 19, 28, 2, 29, 4, 5}
  have hd : Valid 8 (p - q) :=
    ⟨by simp [hp.1, hq.1], (natDegree_sub_le _ _).trans (max_le hp.2 hq.2)⟩
  have hs (t) (ht : t ∈ S) : ‖sample 512 (p - q) t‖ ≤ δ := by
    rw [sample_sub]
    exact he t ht
  have hrow : ∀ k : Fin 4, 1 + 9 * k.val ∈ S := by decide
  rw [← coeff_sub]
  apply bound_of_odd (S := S) (by decide) hd hδ hs _ i
  exact row_pair_bound (s := 1) hd hδ (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun k ↦ hs _ (hrow k)) (hs 2 (by decide)) (hs 29 (by decide))

/-- The threshold thirteen is sharp even for masks with exact arithmetic recovery. -/
theorem sharp :
    ∃ S ⊆ times, S.card = 12 ∧ ¬ Stable S ∧
      ∃ D, Decodes S D ∧ ∀ x, ¬ ContinuousAt D x := by
  let S : Finset ℕ := {8, 17, 26, 35, 7, 16, 25, 34, 5, 14, 23, 32}
  have hs : S ⊆ times := by decide
  have hc : S.card = 12 := by decide
  refine ⟨S, hs, hc, (stable_iff hs (by omega)).not.mpr (by decide), ?_⟩
  exact exact_but_discontinuous hs (by omega) ⟨7, by decide, by decide⟩
    ⟨5, by decide, by decide⟩ (by decide)

/-- The same perturbation works for modes far beyond the original sample window. -/
theorem far_modes {p : E[X]} (hp : Valid 8 p) (a : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : E[X], Valid 8 q ∧ q.coeff 8 = a ∧
      ∀ t ∈ ({0, 1, 2, 9, 901, 90002, 9000000} : Finset ℕ),
        ‖sample 512 (mapped p) t - sample 512 (mapped q) t‖ < ε :=
  prescribe_eighth (by decide) hp a hε

#print axioms stable_iff
#print axioms complex_injective_iff
#print axioms exact_but_discontinuous
#print axioms nowhere_continuous
#print axioms prescribe_eighth
#print axioms coefficient_bound
#print axioms row_pair_bound
#print axioms odd_bound_of_ten
#print axioms thirteen_stable
#print axioms sharp
#print axioms one_pair
#print axioms incomplete
#print axioms eight_positions
#print axioms far_modes

end PhaseStabilityChecks
