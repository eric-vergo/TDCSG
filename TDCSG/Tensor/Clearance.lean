/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.ClearanceLinks
public import TDCSG.Tensor.ClearanceSupport
import Mathlib.Data.Fin.Tuple.Sort

/-! # Strict clearance bound for occupied affine cuts -/

@[expose] public noncomputable section

open Set TDCSG.Tiling TDCSG.Tiling.Distance
open Real

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

variable {m k : ℕ} {z : Fin m × Site → ℂ} {S : Set ℂ} {ε : ℝ}

variable {n : ℕ} {R : ℝ} {c : ℂ}

private theorem changes (p : ℕ → Selection m) (hp : p n = flip (p 0))
    (l : Fin m × Bool) : ∃ i : Fin n, p i.val l ≠ p (i.val + 1) l := by
  by_contra! h
  have hs (i : ℕ) (hi : i ≤ n) : p i l = p 0 l := by
    induction i with
    | zero => rfl
    | succ i ih => exact (h ⟨i, hi⟩).symm.trans (ih (by omega))
  have := hs n le_rfl
  rw [hp] at this
  exact Bool.not_ne_self _ this

private theorem chain {δ : ℝ} (hz : ∀ a, z a ∈ Metric.closedBall c R)
    (hi : Function.Injective z) (hR : 0 < R) (he : 0 < ε) (hn : n < 2 * m)
    (hd : δ ≤ π / 2) (hs : n * (2 * δ) = π)
    (a : ℕ → ℝ) (p : ℕ → Selection m) (ha : a n = a 0 + π) (hp : p n = flip (p 0))
    (ho : ∀ i ≤ n, Orients z (a i) (p i) ε)
    (had : ∀ i < n, word (p i) ≠ word (p (i + 1)) ∧ a (i + 1) - a i ∈ Icc 0 π) :
    ε < R * sin δ := by
  by_contra! hl
  have hg (i : ℕ) (hi' : i < n) :=
    gap hz hi hR he (ho i hi'.le) (ho (i + 1) hi') (had i hi').1 (had i hi').2 hd hl
  have hall : ∀ i ∈ Finset.range n, 2 * δ = a (i + 1) - a i := by
    apply (Finset.sum_eq_sum_iff_of_le
      (fun i hi' ↦ (hg i (Finset.mem_range.mp hi')).1)).mp
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hs, Finset.sum_range_sub, ha]
    ring
  choose f hf using changes p hp
  have hf' : Function.Injective f := by
    intro x y h
    have hfy := hf y
    rw [← h] at hfy
    exact (hg _ (f x).isLt).2 (hall _ (Finset.mem_range.mpr (f x).isLt)) x y (hf x) hfy
  have hcard := Fintype.card_le_of_injective f hf'
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- For any family of distinct binary words, provided there are more
links than words, the packing bound for their unoriented normals is strict. -/
theorem packing (hz : ∀ a, z a ∈ Metric.closedBall c R)
    (hi : Function.Injective z) (hR : 0 < R) (he : 0 < ε)
    (hn : 2 ≤ n) (hm : n < 2 * m) (w : Fin n → Word m) (hw : Function.Injective w)
    (hc : ∀ i, ∃ θ h b, Witness z θ h (w i) b ε) :
    ε < R * sin (π / (2 * n)) := by
  have hh (i : Fin n) : ∃ α ∈ Ico 0 π, ∃ p : Selection m,
      word p = w i ∧ Orients z α p ε := by
    obtain ⟨θ, h, b, hcut⟩ := hc i
    exact hcut.selection
  choose θ ht q hq ho using hh
  let e := Tuple.sort θ
  have hmono : Monotone (θ ∘ e) := Tuple.monotone_sort _
  let u : Fin n := ⟨0, by omega⟩
  let a (i : ℕ) := if h : i < n then θ (e ⟨i, h⟩) else θ (e u) + π
  let p (i : ℕ) := if h : i < n then q (e ⟨i, h⟩) else flip (q (e u))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  refine chain hz hi hR he hm ?_ ?_ a p ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]
  · field_simp
  · simp [a, u, show 0 < n by omega]
  · simp [p, u, show 0 < n by omega]
  · intro i _
    dsimp only [p, a]
    split
    · exact ho _
    · exact (ho _).half_turn
  intro i hi'
  have hne {x y : Fin n} (hxy : x ≠ y) : word (q (e x)) ≠ word (q (e y)) := by
    rw [hq, hq]
    exact (hw.comp e.injective).ne hxy
  have hθ := ht (e ⟨i, hi'⟩)
  simp only [a, p, dite_eq_left hi']
  split
  next h =>
    have hu := ht (e ⟨i + 1, h⟩)
    have hle : θ (e ⟨i, hi'⟩) ≤ θ (e ⟨i + 1, h⟩) := hmono (by simp [Fin.le_def])
    exact ⟨hne (by simp [Fin.ext_iff]), sub_nonneg.mpr hle, by linarith [hθ.1, hu.2]⟩
  next h =>
    rw [word_flip]
    have hle : θ (e u) ≤ θ (e ⟨i, hi'⟩) := hmono (by simp [Fin.le_def, u])
    exact ⟨hne (by simp only [u, ne_eq, Fin.ext_iff]; omega),
      by linarith [hθ.2, (ht (e u)).1], by linarith⟩

/-- The strict radius bound holds for every width and arbitrary affine offsets.
No clearance is required for unoccupied words. -/
theorem FitsWith.lt (hf : FitsWith S m k ε) (hs : S ⊆ Metric.closedBall c R)
    (hR : 0 < R) (he : 0 < ε) (hk : 2 ≤ k) : ε < R * sin (π / (4 * k)) := by
  classical
  have hm := (hf.fits he).width hk
  obtain ⟨z, hi, hz, V, hc, hw, hr⟩ := hf
  have hsize := occupied hc hr hk
  rw [Nat.card_eq_fintype_card] at hsize
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2 * k)) ≤ Fintype.card {w // ∃ i, V i w ≠ 0} by simpa)
  rw [show 4 * (k : ℝ) = 2 * ((2 * k : ℕ) : ℝ) by push_cast; ring]
  apply packing (fun a ↦ hs (hz a)) hi hR he (by omega) (by omega)
    (fun i ↦ (f i).val) (Subtype.val_injective.comp f.injective)
  intro i
  obtain ⟨j, hj⟩ := (f i).property
  exact hw j _ hj

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance
