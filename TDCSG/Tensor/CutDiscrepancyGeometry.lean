/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CutDiscrepancyWalk
public import TDCSG.Tensor.CutSynthesis
import Mathlib.Data.Fin.Tuple.Sort

/-! # Every planar crossing menu lies on a double occurrence walk -/

@[expose] public noncomputable section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

open Real

variable {m : ℕ} {z : Fin m × Site → ℂ}

private def pick (v b : Word m) (x : Fin m × Bool) : Bool :=
  (x.2 && v x.1) ^^ b x.1

private def directed (z : Fin m × Site → ℂ) (x : Fin m × Bool) (c : Bool) : ℂ :=
  z (x.1, x.2, c) - z (x.1, x.2, !c)

private theorem split_sign {v b : Word m} {θ h : ℝ} (hz : above z θ h = oriented v b)
    (x : Fin m × Bool) (c : Bool) :
    (proj θ (directed z x c) < 0 ↔ c ≠ pick v b x) ∧
    (0 < proj θ (directed z x c) ↔ c = pick v b x) := by
  have he (d : Bool) : h < proj θ (z (x.1, x.2, d)) ↔ d = pick v b x := by
    change (x.1, x.2, d) ∈ above z θ h ↔ _
    rw [hz, mem_oriented]
    rfl
  have hp := (he (pick v b x)).mpr rfl
  have hn := le_of_not_gt (mt (he (!pick v b x)).mp (by simp))
  have ht := hn.trans_lt hp
  have hd : proj θ (directed z x c) =
      proj θ (z (x.1, x.2, c)) - proj θ (z (x.1, x.2, !c)) := by
    simp only [proj, directed, Complex.sub_re, Complex.sub_im]
    ring
  rw [hd, sub_neg, sub_pos]
  cases hc : pick v b x <;> cases c <;>
    simp only [hc, Bool.not_false, Bool.not_true, ne_eq, not_true_eq_false, iff_false,
      not_lt, iff_true, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true] at ht ⊢ <;>
    first | exact ⟨ht.le, ht⟩ | exact ⟨ht, ht.le⟩

private def slope (φ : ℝ) (d : ℂ) : ℝ :=
  (d.im * cos φ - d.re * sin φ) / proj φ d

private theorem reading_eq (θ φ : ℝ) (d : ℂ) (hd : 0 < proj φ d) :
    proj θ d = (cos (θ - φ) + sin (θ - φ) * slope φ d) * proj φ d := by
  rw [slope, add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne', cos_sub, sin_sub]
  unfold proj
  linear_combination -(d.re * cos θ + d.im * sin θ) * sin_sq_add_cos_sq φ

private theorem ordered (s : Fin m × Bool → ℝ) :
    ∃ e : Fin m × Bool ≃ Fin (2 * m), Monotone (s ∘ e.symm) := by
  let f := s ∘ (consecutive m).symm
  exact ⟨((Tuple.sort f).trans (consecutive m).symm).symm, Tuple.monotone_sort f⟩

private theorem sign_prefix {d : Fin m × Bool → ℂ} {φ : ℝ} (hd : ∀ x, 0 < proj φ (d x))
    {e : Fin m × Bool ≃ Fin (2 * m)} (he : Monotone ((slope φ ∘ d) ∘ e.symm))
    (θ : ℝ) (q : Fin m × Bool → Bool)
    (hq : ∀ x, (proj θ (d x) < 0 ↔ q x = true) ∧ (0 < proj θ (d x) ↔ q x = false)) :
    ∃ k : ℕ, ∃ a : Bool, ∀ x, (e x).val < k ↔ q x = a := by
  suffices ∃ a : Bool, ∀ i j : Fin (2 * m), j ≤ i →
      q (e.symm i) = a → q (e.symm j) = a by
    obtain ⟨a, ha⟩ := this
    let P := fun i ↦ q (e.symm i) = a
    refine ⟨(Finset.univ.filter P).card, a, fun x ↦ ?_⟩
    rw [Fin.lt_card_filter_univ_iff_apply_of_imp P ha]
    simp [P]
  have hr (x) := reading_eq θ φ (d x) (hd x)
  rcases le_total 0 (sin (θ - φ)) with h | h
  · refine ⟨true, fun i j hj hi ↦ (hq _).1.mp ?_⟩
    have hi' := (hq _).1.mpr hi
    have hn (x y : ℝ) (hy : 0 < y) : x * y < 0 ↔ x < 0 := by
      simpa only [zero_mul] using (show x * y < 0 * y ↔ x < 0 from mul_lt_mul_iff_left₀ hy)
    rw [hr, hn _ _ (hd _)] at hi' ⊢
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left (he hj) h) _) hi'
  · refine ⟨false, fun i j hj hi ↦ (hq _).2.mp ?_⟩
    have hi' := (hq _).2.mpr hi
    rw [hr, mul_pos_iff_of_pos_right (hd _)] at hi' ⊢
    exact lt_of_lt_of_le hi' (add_le_add_right (mul_le_mul_of_nonpos_left (he hj) h) _)


private theorem recover_letter :
    ∀ u b v c a : Bool,
      ((u ^^ decide (decide (b ≠ c) = a)) ^^
        decide (decide ((u ^^ b) ≠ (v ^^ c)) = a)) = v := by decide

private theorem walk_of_sorted (hm : 0 < m) (u b : Word m) (φ : ℝ)
    (e : Fin m × Bool ≃ Fin (2 * m))
    (hd : ∀ x, 0 < proj φ (directed z x (pick u b x)))
    (he : Monotone fun i ↦ slope φ (directed z (e.symm i) (pick u b (e.symm i)))) :
    ∀ v, Realizable z v → ∃ k : Fin (2 * m), v = walk e u k := by
  let d := fun x ↦ directed z x (pick u b x)
  rintro v ⟨θ, t, c, hv⟩
  let q := fun x ↦ decide (pick u b x ≠ pick v c x)
  obtain ⟨k, a, hk⟩ := sign_prefix hd he θ q (fun x ↦ by
    simpa [q, d] using split_sign hv x (pick u b x))
  have hw : v = walk e u k := by
    funext j
    simp only [walk, hk]
    simpa [q, pick] using (recover_letter (u j) (b j) (v j) (c j) a).symm
  by_cases hkm : k < 2 * m
  · exact ⟨⟨k, hkm⟩, hw⟩
  · refine ⟨⟨0, by omega⟩, hw.trans ?_⟩
    funext j
    simp [walk, show ∀ x, (e x).val < k from fun _ ↦ by omega]

/-- The directed difference for a switch, with labels adjusted by the initial word. -/
def switchVector (z : Fin m × Site → ℂ) (u : Word m) (x : Fin m × Bool) : ℂ :=
  z (x.1, x.2, x.2 && u x.1) - z (x.1, x.2, !(x.2 && u x.1))

/-- A prescribed weak slope order suffices to bound the menu, even at ties. -/
theorem realizable_mem_walk (hm : 0 < m) (u : Word m) (e : Fin m × Bool ≃ Fin (2 * m))
    (hd : ∀ x, 0 < (switchVector z u x).re)
    (he : Monotone fun i ↦ (switchVector z u (e.symm i)).im / (switchVector z u (e.symm i)).re) :
    ∀ v, Realizable z v → ∃ k : Fin (2 * m), v = walk e u k := by
  apply walk_of_sorted hm u (fun _ ↦ false) 0 e
  · simpa [switchVector, directed, pick, proj] using hd
  · simpa [switchVector, directed, pick, slope, proj] using he

/-- All realized words lie on one walk. A line with either orientation yields the same
state. Tied slopes may occur in any order among the switch positions. -/
theorem exists_covering_walk (hm : 0 < m) (z : Fin m × Site → ℂ) :
    ∃ (e : Fin m × Bool ≃ Fin (2 * m)) (u : Word m),
      ∀ v, Realizable z v → ∃ k : Fin (2 * m), v = walk e u k := by
  by_cases hz : ∃ u, Realizable z u
  · obtain ⟨u, φ, h, b, hu⟩ := hz
    let d := fun x ↦ directed z x (pick u b x)
    have hd (x) : 0 < proj φ (d x) := (split_sign hu x _).2.mpr rfl
    obtain ⟨e, he⟩ := ordered (slope φ ∘ d)
    exact ⟨e, u, walk_of_sorted hm u b φ e hd he⟩
  · exact ⟨consecutive m, fun _ ↦ false, fun v hv ↦ (hz ⟨v, hv⟩).elim⟩

/-- At positive copy count even the full menu has at most two states per copy. -/
theorem card_realizable_le (hm : 0 < m) (z : Fin m × Site → ℂ) :
    Nat.card {v : Word m // Realizable z v} ≤ 2 * m := by
  obtain ⟨e, u, hu⟩ := exists_covering_walk hm z
  choose f hf using fun v : {v : Word m // Realizable z v} ↦ hu v.1 v.2
  have hi : Function.Injective f := fun x y h ↦ Subtype.ext <|
    (hf x).trans <| (congrArg (fun k ↦ walk e u k.val) h).trans (hf y).symm
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

end TDCSG.Tensor.CrossingPower.CutSynthesis
