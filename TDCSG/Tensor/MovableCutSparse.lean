/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MovableCutSweep

/-! # Witnesses at a subset of gaps for walks with repeated rows -/

@[expose] public noncomputable section

open Set

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

variable {m : ℕ} {z : Fin m × Site → ℂ} {θ t : ℝ} {u b : Word m}

private theorem open_strict (θ t : ℝ) (u b : Word m) :
    IsOpen {z : Fin m × Site → ℂ | StrictCut z θ t u b} := by
  simp only [StrictCut, ofPred_forall, ofPred_and]
  refine isOpen_iInter_of_finite fun i ↦ IsOpen.inter
    (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const ?_)
    (isOpen_iInter_of_finite fun _ ↦ isOpen_lt ?_ continuous_const) <;> unfold proj <;> fun_prop

/-- For a strict order of link differences, one witness per distinct word suffices. -/
theorem movable_of_order (hm : 0 < m) (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m)
    (hi : Function.Injective z) (hp : ∀ x, 0 < (switchVector z v x).re)
    (hs : StrictMono fun i ↦ (switchVector z v (e.symm i)).im / (switchVector z v (e.symm i)).re)
    (hw : ∀ k : Fin (2 * m), ∃ θ t b, StrictCut z θ t (walk e v k) b) :
    MovableTable z (fun i ↦ walk e v i.val) := by
  choose θ t b hc using hw
  let d (y : Fin m × Site → ℂ) i := switchVector y v (e.symm i)
  let U := {y : Fin m × Site → ℂ |
    (∀ i j, i ≠ j → y i ≠ y j) ∧ (∀ x, 0 < (switchVector y v x).re) ∧
    (∀ i j, i < j → (d y i).im * (d y j).re < (d y j).im * (d y i).re) ∧
    ∀ k, StrictCut y (θ k) (t k) (walk e v k) (b k)}
  have ho : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_)
      (IsOpen.inter (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const ?_)
      (IsOpen.inter (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_)
        (isOpen_iInter_of_finite fun _ ↦ open_strict _ _ _ _)))
    · exact isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (continuous_apply i) (continuous_apply j)
    · unfold switchVector
      fun_prop
    · refine isOpen_iInter_of_finite fun _ ↦ isOpen_lt ?_ ?_ <;> unfold d switchVector <;> fun_prop
  refine ⟨U, ho, ⟨fun _ _ h ↦ mt (@hi _ _) h, hp, fun i j hij ↦ ?_, hc⟩,
    fun y hy ↦ ?_, fun k ↦ ⟨θ k, t k, b k, fun _ hy ↦ hy.2.2.2 k⟩⟩
  · exact (div_lt_div_iff₀ (hp _) (hp _)).mp (hs hij)
  · obtain ⟨hy, hp', hd, hw'⟩ := hy
    refine ⟨fun {i j} h ↦ by_contra fun hn ↦ hy i j hn h, fun w ↦ ⟨?_, ?_⟩⟩
    · apply realizable_mem_walk hm v e hp'
      exact (show StrictMono fun i ↦ (d y i).im / (d y i).re from fun i j hij ↦
        (div_lt_div_iff₀ (hp' _) (hp' _)).mpr (hd i j hij)).monotone
    · rintro ⟨k, rfl⟩
      exact ⟨_, _, _, (hw' k).above_eq⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis
