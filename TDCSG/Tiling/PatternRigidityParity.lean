/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternCapacity

/-! # The occupied antipodal classes at equality -/

@[expose] public noncomputable section

open scoped ComplexConjugate Matrix
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis
open TDCSG.Tiling.PatternCapacity

namespace TDCSG.Tiling.PatternRigidity

variable {m : ℕ}

variable {V : Fin (m / 2) → (Fin m → Bool) → ℂ}

private theorem step_inj : Function.Injective (step (m := m)) := by
  intro i j h
  have e := congrArg Fin.val h
  apply Fin.ext
  simp only [step] at e
  split_ifs at e <;> omega

/-- Every second antipodal class is occupied. Even one additional nonzero row
would put two successive basis directions in the same line. -/
theorem parity (hm : 4 ≤ m) (he : m % 2 = 0) (hc : IsCode V)
    (h : Supported V) (hr : ∀ t, Recoverable V {t}) :
    ∃ p : Fin 2, ∀ t : Fin m, amplitudes V t ≠ 0 ↔ t.val % 2 = p.val := by
  have : Nontrivial (Fin (m / 2)) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    omega)
  have hd := fun t ↦ (hr t).detects
  obtain ⟨ι, f, hf, es, hl⟩ := exists_linearIndependent' ℂ (amplitudes V)
  have := Finite.of_injective f hf
  let := Fintype.ofFinite ι
  have lower : m / 2 ≤ Fintype.card ι := by
    have hle := finrank_range_le_card (R := ℂ) (amplitudes V ∘ f)
    rw [Set.finrank, es, h.span_all hc hd] at hle
    simpa using hle
  have hs := h.disjoint (by omega) hd hl
  let g : ι × Bool → Fin m := fun x ↦ if x.2 then step (f x.1) else f x.1
  have hg : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    cases a <;> cases b <;>
      simp only [g, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq, and_true] at hij ⊢
    · exact hf hij
    · exact (hs j i hij.symm).elim
    · exact (hs i j hij).elim
    · exact hf (step_inj hij)
  have cover : Function.Surjective g := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg, ?_⟩).2
    have upper := Fintype.card_le_of_injective g hg
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at upper ⊢
    omega
  have next (i : ι) : ∃ j, step (step (f i)) = f j := by
    obtain ⟨⟨j, b⟩, hj⟩ := cover (step (step (f i)))
    cases b
    · exact ⟨j, hj.symm⟩
    · exact (hs i j (step_inj hj.symm)).elim
  have gap (i : ι) : amplitudes V (step (f i)) = 0 := by
    by_contra hn
    obtain ⟨j, hj⟩ := next i
    have hij : i ≠ j := by
      rintro rfl
      have e := congrArg Fin.val hj
      simp only [step] at e
      split_ifs at e <;> omega
    obtain ⟨z, hz⟩ := h.adjacent (by omega) hd (f i) (hl.ne_zero i)
    obtain ⟨w, hw⟩ := h.adjacent (by omega) hd _ hn
    rw [hj, hz, smul_smul] at hw
    have dep := (LinearIndepOn.pair_iff _ hij).mp (hl.linearIndepOn _) (w * z) (-1) (by
      simp only [Function.comp_apply, hw, neg_smul, one_smul, add_neg_cancel])
    exact neg_ne_zero.mpr one_ne_zero dep.2
  have flip (t : Fin m) : amplitudes V (step t) ≠ 0 ↔ ¬ amplitudes V t ≠ 0 := by
    obtain ⟨⟨i, b⟩, rfl⟩ := cover t
    have hi : amplitudes V (f i) ≠ 0 := hl.ne_zero i
    cases b
    · simp [g, hi, gap]
    · obtain ⟨j, hj⟩ := next i
      have hj' : amplitudes V (f j) ≠ 0 := hl.ne_zero j
      simp [g, gap, hj, hj']
  let t₀ : Fin m := ⟨0, by omega⟩
  classical
  let p : Fin 2 := if amplitudes V t₀ ≠ 0 then 0 else 1
  refine ⟨p, fun ⟨n, hn⟩ ↦ ?_⟩
  induction n with
  | zero =>
    change amplitudes V t₀ ≠ 0 ↔ 0 % 2 = p.val
    by_cases h₀ : amplitudes V t₀ = 0 <;> simp [p, h₀]
  | succ n ih =>
    let t : Fin m := ⟨n, by omega⟩
    rw [show (⟨n + 1, hn⟩ : Fin m) = step t by simp [step, t, hn], flip, ih (by omega)]
    simp only [step, t, hn, ite_true]
    omega

end TDCSG.Tiling.PatternRigidity
