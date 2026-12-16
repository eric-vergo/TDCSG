/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PhaseStabilityRecovery
public import TDCSG.Continuation.PhaseStabilityObstruction

/-!
# Stable and unstable inverses of masked base-512 samples
-/

@[expose] public section

open Polynomial Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseStability

open PhaseDistance

noncomputable section

/-- Admissible input polynomials over the coefficient field. -/
abbrev Input := {p : E[X] // Valid 8 p}

/-- Data with the mask supplied. The same sup metric is used on their range. -/
def readings (S : Finset ℕ) (p : Input) : S → ℂ := fun t ↦ sample 512 (mapped p.val) t.val

/-- Embedded coefficients in order, including the fixed zero at index zero. -/
def coefficients (p : Input) (i : Fin 9) : ℂ := (mapped p.val).coeff i.val

/-- The inverse is only required on data attained by admissible inputs. -/
def Decodes (S : Finset ℕ) (D : Set.range (readings S) → Fin 9 → ℂ) : Prop :=
  ∀ p : Input, D (Set.rangeFactorization (readings S) p) = coefficients p

/-- Lipschitz recovery on the attainable readings, over the embedded coefficient field. -/
def Stable (S : Finset ℕ) : Prop :=
  ∃ D : Set.range (readings S) → Fin 9 → ℂ, Decodes S D ∧ ∃ K : NNReal, LipschitzWith K D

private theorem mapped_valid (p : Input) : Valid 8 (mapped p.val) :=
  ⟨by simp [p.property.1], natDegree_map_le.trans p.property.2⟩

/-- Having four occupied residues modulo nine is exactly complex injectivity. -/
theorem complex_injective_iff {S : Finset ℕ} (hS : S ⊆ times) (hc : 10 ≤ S.card) :
    (∀ p q : ℂ[X], Valid 8 p → Valid 8 q →
      (∀ t ∈ S, sample 512 p t = sample 512 q t) → p = q) ↔ 4 ≤ (phases S).card := by
  constructor
  · intro hi
    by_contra! hn
    obtain ⟨p, hp, he, hz⟩ := complex_kernel (S := S) (by omega)
    have h := hi p 0 hp (by simp [Valid]) fun t ht ↦ by simpa [sample] using hz t ht
    simp [h] at he
  · intro hr p q hp hq he
    ext i
    have hb := coefficient_bound hS hc hr hp hq (le_refl (0 : ℝ))
      (fun t ht ↦ by simp [he t ht]) i
    simpa [sub_eq_zero] using hb

/-- Any exact coefficient decoder on such a mask is discontinuous at every attainable reading. -/
theorem nowhere_continuous {S : Finset ℕ} (h : (phases S).card ≤ 3)
    {D : Set.range (readings S) → Fin 9 → ℂ} (hd : Decodes S D) (x : Set.range (readings S)) :
    ¬ ContinuousAt D x := by
  obtain ⟨p, rfl⟩ := Set.rangeFactorization_surjective x
  intro hcont
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  obtain ⟨q, hq, h8, hs⟩ := prescribe_eighth h p.property (p.val.coeff 8 + 1) hδ
  let r : Input := ⟨q, hq⟩
  have he : dist (Set.rangeFactorization (readings S) r)
      (Set.rangeFactorization (readings S) p) < δ := by
    rw [Subtype.dist_eq, dist_comm, dist_pi_lt_iff hδ]
    intro t
    rw [dist_eq_norm]
    exact hs t t.property
  have hc := hb he
  rw [hd, hd, dist_pi_lt_iff one_pos] at hc
  have ht := hc 8
  change dist ((mapped q).coeff 8) ((mapped p.val).coeff 8) < 1 at ht
  simp [dist_eq_norm, h8] at ht

private theorem decoder {S : Finset ℕ} (hi : Function.Injective (readings S)) :
    ∃ D, Decodes S D := by
  let e := Equiv.ofInjective (readings S) hi
  refine ⟨fun x ↦ coefficients (e.symm x), ?_⟩
  intro p
  exact congrArg coefficients (e.symm_apply_apply p)

/-- On mixed masks with three rows there actually is an exact decoder. -/
theorem exact_but_discontinuous {S : Finset ℕ} (hS : S ⊆ times) (hc : 10 ≤ S.card)
    (h₁ : ∃ t ∈ S, t % 3 = 1) (h₂ : ∃ t ∈ S, t % 3 = 2) (hr : (phases S).card = 3) :
    ∃ D, Decodes S D ∧ ∀ x, ¬ ContinuousAt D x := by
  have hi : Function.Injective (readings S) := by
    intro p q h
    exact Subtype.ext (recover_of_ten_mixed hS hc h₁ h₂ p.property q.property
      (fun t ht ↦ congrFun h ⟨t, ht⟩))
  obtain ⟨D, hd⟩ := decoder hi
  exact ⟨D, hd, nowhere_continuous hr.le hd⟩

/-- Exact classification for all masks of at least ten of the 24 positions. -/
theorem stable_iff {S : Finset ℕ} (hS : S ⊆ times) (hc : 10 ≤ S.card) :
    Stable S ↔ 4 ≤ (phases S).card := by
  constructor
  · rintro ⟨D, hd, K, hK⟩
    by_contra! hn
    let p : Input := ⟨0, by simp [Valid]⟩
    exact nowhere_continuous (by omega) hd (Set.rangeFactorization (readings S) p)
      hK.continuous.continuousAt
  · intro hr
    have hi : Function.Injective (readings S) := by
      intro p q he
      apply Subtype.ext
      apply Polynomial.map_injective _ (algebraMap E ℂ).injective
      exact (complex_injective_iff hS hc).mpr hr _ _ (mapped_valid p) (mapped_valid q)
        (fun t ht ↦ congrFun he ⟨t, ht⟩)
    obtain ⟨D, hd⟩ := decoder hi
    let K : NNReal := ⟨54000000000 * Real.log 512, mul_nonneg (by norm_num) log_pos.le⟩
    refine ⟨D, hd, K, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    obtain ⟨p, rfl⟩ := Set.rangeFactorization_surjective x
    obtain ⟨q, rfl⟩ := Set.rangeFactorization_surjective y
    rw [hd, hd, Subtype.dist_eq, Set.rangeFactorization_coe, Set.rangeFactorization_coe]
    apply (dist_pi_le_iff (mul_nonneg K.property dist_nonneg)).mpr
    intro i
    rw [dist_eq_norm]
    apply coefficient_bound hS hc hr (mapped_valid p) (mapped_valid q) dist_nonneg _ i.val
    intro t ht
    rw [← dist_eq_norm]
    exact (dist_pi_le_iff (f := readings S p) (g := readings S q) dist_nonneg).mp le_rfl ⟨t, ht⟩


end
end PhaseStability
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
