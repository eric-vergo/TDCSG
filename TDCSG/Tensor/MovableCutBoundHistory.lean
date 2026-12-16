/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.FiniteSwitch
import Mathlib.Data.Fin.Tuple.Sort

/-! # Sign histories of full affine partition menus -/

@[expose] public noncomputable section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

open Real

private def relativeSlope (φ : ℝ) (d : ℂ) : ℝ :=
  (d.im * cos φ - d.re * sin φ) / proj φ d

private theorem relativeProjection (θ φ : ℝ) (d : ℂ) (hd : 0 < proj φ d) :
    proj θ d = (cos (θ - φ) + sin (θ - φ) * relativeSlope φ d) * proj φ d := by
  rw [relativeSlope, add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne', cos_sub, sin_sub]
  unfold proj
  linear_combination -(d.re * cos θ + d.im * sin θ) * sin_sq_add_cos_sq φ

private theorem prefix_of_projection {n : ℕ} (d : Fin n → ℂ) (φ θ : ℝ)
    (hd : ∀ x, 0 < proj φ (d x)) (hs : Monotone fun x ↦ relativeSlope φ (d x))
    (q : Fin n → Bool)
    (hq : ∀ x, (proj θ (d x) < 0 ↔ q x = true) ∧ (0 < proj θ (d x) ↔ q x = false)) :
    ∃ k : ℕ, k ≤ n ∧ ∃ a : Bool, ∀ x, (x.val < k ↔ q x = a) := by
  suffices ∃ a : Bool, ∀ i j, j ≤ i → q i = a → q j = a by
    obtain ⟨a, ha⟩ := this
    let P := fun i ↦ q i = a
    refine ⟨(Finset.univ.filter P).card, ?_, a, fun x ↦ ?_⟩
    · simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := P)
    · exact Fin.lt_card_filter_univ_iff_apply_of_imp P ha
  have hr (x) := relativeProjection θ φ (d x) (hd x)
  rcases le_total 0 (sin (θ - φ)) with h | h
  · refine ⟨true, fun i j hj hi ↦ (hq _).1.mp ?_⟩
    have hi' := (hq _).1.mpr hi
    have hn (x y : ℝ) (hy : 0 < y) : x * y < 0 ↔ x < 0 := by
      simpa only [zero_mul] using (show x * y < 0 * y ↔ x < 0 from mul_lt_mul_iff_left₀ hy)
    rw [hr, hn _ _ (hd _)] at hi' ⊢
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left (hs hj) h) _) hi'
  · refine ⟨false, fun i j hj hi ↦ (hq _).2.mp ?_⟩
    have hi' := (hq _).2.mpr hi
    rw [hr, mul_pos_iff_of_pos_right (hd _)] at hi' ⊢
    exact lt_of_lt_of_le hi' (add_le_add_right (mul_le_mul_of_nonpos_left (hs hj) h) _)

private theorem bool_of_prefix : ∀ a b c : Bool, (a = b ↔ c = true) → a = (c ^^ !b) := by
  decide

private theorem xor_of_iff : ∀ a b c d : Bool, (a = b ↔ c = d) → (a ^^ c) = (b ^^ d) := by
  decide

private theorem xor_same_right : ∀ a b c d g : Bool,
    a = (b ^^ g) → c = (d ^^ g) → (a ^^ c) = (b ^^ d) := by decide

private theorem combine_prefixes : ∀ a b c d e f g : Bool,
    a = (b ^^ !c) → d = (e ^^ !f) → b = (e ^^ g) → a = (d ^^ (g ^^ !c ^^ !f)) := by
  decide

private theorem xor_remove_left : ∀ a b c d : Bool,
    (a ^^ b) = ((a ^^ c) ^^ d) → b = (c ^^ d) := by decide

private theorem xor_recover : ∀ a b c : Bool, (a ^^ b) = c → a = (c ^^ b) := by
  decide

private theorem word_of_sides : ∀ a b : Bool, (b ^^ (a ^^ b)) = a := by decide

private theorem code_prefixes {n : ℕ} (hn : 0 < n) {I : Type*} (s : I → Fin n → Bool)
    (hs : ∀ i, ∃ k : ℕ, k ≤ n ∧ ∃ a : Bool, ∀ x, x.val < k ↔ s i x = a) :
    ∃ f : I → Fin n, ∀ i j, f i = f j → ∃ c : Bool, ∀ x, s i x = (s j x ^^ c) := by
  choose k hk a ha using hs
  let f (i : I) : Fin n := ⟨k i % n, Nat.mod_lt _ hn⟩
  have hval i x : s i x = (decide (x.val < k i) ^^ !(a i)) :=
    bool_of_prefix _ _ _ ((ha i x).symm.trans (Iff.of_eq decide_eq_true_eq).symm)
  refine ⟨f, fun i j hij ↦ ?_⟩
  have he := congrArg Fin.val hij
  change k i % n = k j % n at he
  have hmod (l : ℕ) (hl : l ≤ n) : l % n = if l = n then 0 else l := by
    split
    · rename_i hl'
      rw [hl', Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod _ (hk _), hmod _ (hk _)] at he
  have hagree :
      ∃ c : Bool, ∀ x : Fin n, decide (x.val < k i) = (decide (x.val < k j) ^^ c) := by
    split at he <;> split at he
    · rename_i hi hj
      exact ⟨false, fun x ↦ by rw [hi, hj, Bool.xor_false]⟩
    · rename_i hi _
      refine ⟨true, fun x ↦ ?_⟩
      rw [hi, ← he]
      simp only [x.isLt, decide_true, Nat.not_lt_zero, decide_false]
      decide
    · rename_i _ hj
      refine ⟨true, fun x ↦ ?_⟩
      rw [hj, he]
      simp only [x.isLt, decide_true, Nat.not_lt_zero, decide_false]
      decide
    · exact ⟨false, fun x ↦ by rw [he, Bool.xor_false]⟩
  obtain ⟨c, hc⟩ := hagree
  exact ⟨c ^^ !(a i) ^^ !(a j), fun x ↦
    combine_prefixes _ _ _ _ _ _ _ (hval i x) (hval j x) (hc x)⟩

private theorem projectionCodes {n : ℕ} (hn : 0 < n) {I : Type*}
    (d : Fin n → ℂ) (φ : ℝ) (θ : I → ℝ) (hd : ∀ x, 0 < proj φ (d x))
    (q : I → Fin n → Bool)
    (hq : ∀ i x, (proj (θ i) (d x) < 0 ↔ q i x = true) ∧
      (0 < proj (θ i) (d x) ↔ q i x = false)) :
    ∃ f : I → Fin n, ∀ i j, f i = f j → ∃ c : Bool, ∀ x, q i x = (q j x ^^ c) := by
  let e := Tuple.sort fun x ↦ relativeSlope φ (d x)
  obtain ⟨f, hf⟩ := code_prefixes hn (fun i x ↦ q i (e x)) fun i ↦
    prefix_of_projection (d ∘ e) φ (θ i) (fun x ↦ hd (e x))
      (Tuple.monotone_sort (fun x ↦ relativeSlope φ (d x))) _ (fun x ↦ hq i (e x))
  exact ⟨f, fun i j hij ↦ (hf i j hij).imp fun c hc x ↦ by simpa using hc (e.symm x)⟩

variable {m : ℕ} {z : Fin m × Site → ℂ}

private def side (v b : Word m) (x : Fin m × Bool) : Bool := (x.2 && v x.1) ^^ b x.1

private theorem mem_above_iff {θ h : ℝ} {v b : Word m} (hcut : above z θ h = oriented v b)
    (x : Fin m × Bool) (c : Bool) :
    (x.1, x.2, c) ∈ above z θ h ↔ c = side v b x := by
  rw [hcut, mem_oriented]
  rfl

private theorem proj_sub (θ : ℝ) (a b : ℂ) : proj θ (a - b) = proj θ a - proj θ b := by
  simp only [proj, Complex.sub_re, Complex.sub_im]
  ring

private theorem directedSigns {θ h : ℝ} {v b : Word m} (hcut : above z θ h = oriented v b)
    (x : Fin m × Bool) (c : Bool) :
    let d := z (x.1, x.2, c) - z (x.1, x.2, !c)
    (proj θ d < 0 ↔ c ≠ side v b x) ∧ (0 < proj θ d ↔ c = side v b x) := by
  have hp := (mem_above_iff hcut x (side v b x)).mpr rfl
  have hn := mt (mem_above_iff hcut x (!(side v b x))).mp (by simp)
  change h < proj θ (z (x.1, x.2, side v b x)) at hp
  change ¬h < proj θ (z (x.1, x.2, !(side v b x))) at hn
  have hlt := (not_lt.mp hn).trans_lt hp
  simp only [proj_sub, sub_neg, sub_pos]
  have hle := hlt.le
  cases hside : side v b x <;> cases c <;> simp_all

/-- A full menu distinguishes every pair of sites by an oriented cut. -/
theorem exists_separating_cut_of_full_menu {T : Fin (2 * m) → Word m}
    (θ h : Fin (2 * m) → ℝ) (b : Fin (2 * m) → Word m)
    (hT : Function.Injective T) (hcut : ∀ i, above z (θ i) (h i) = oriented (T i) (b i))
    {p q : Fin m × Site} (hpq : p ≠ q) :
    ∃ i, ¬(p ∈ above z (θ i) (h i) ↔ q ∈ above z (θ i) (h i)) := by
  classical
  by_contra! heq
  obtain ⟨j, a, c⟩ := p
  obtain ⟨k, d, g⟩ := q
  let x : Fin m × Bool := (j, a)
  let y : Fin m × Bool := (k, d)
  let i₀ : Fin (2 * m) := ⟨0, by have := j.isLt; omega⟩
  let s (i) := side (T i) (b i)
  have hrel i : (s i x ^^ s i y) = (c ^^ g) := by
    have hi := heq i
    rw [mem_above_iff (hcut i) x c, mem_above_iff (hcut i) y g] at hi
    exact xor_of_iff c (s i x) g (s i y) hi |>.symm
  have hxy : x ≠ y := by
    intro h
    have hcg : c = g := by
      have hi := hrel i₀
      rw [h] at hi
      simpa using hi.symm
    exact hpq (by simpa [x, y, Prod.mk.injEq, hcg] using h)
  let S : Finset (Fin m × Bool) := Finset.univ.erase x
  have hS : S.card = 2 * m - 1 := by
    rw [show S = Finset.univ.erase x from rfl, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Nat.mul_comm]
  have hSpos : 0 < S.card := by rw [hS]; have := j.isLt; omega
  let e := S.equivFin.symm
  let link (l : Fin S.card) := (e l).val
  let v (l : Fin S.card) :=
    z ((link l).1, (link l).2, s i₀ (link l)) - z ((link l).1, (link l).2, !(s i₀ (link l)))
  let r (i : Fin (2 * m)) (l : Fin S.card) := s i₀ (link l) ^^ s i (link l)
  have hv l : 0 < proj (θ i₀) (v l) := (directedSigns (hcut i₀) (link l) _).2.mpr rfl
  have hr i l : (proj (θ i) (v l) < 0 ↔ r i l = true) ∧
      (0 < proj (θ i) (v l) ↔ r i l = false) := by
    simpa [r, v, s] using directedSigns (hcut i) (link l) (s i₀ (link l))
  obtain ⟨f, hf⟩ := projectionCodes hSpos v (θ i₀) θ hv r hr
  have hfInj : Function.Injective f := by
    intro i i' hi
    obtain ⟨δ, hδ⟩ := hf i i' hi
    have hside (u : Fin m × Bool) (hu : u ≠ x) : s i u = (s i' u ^^ δ) := by
      have hmem : u ∈ S := by simp [S, hu]
      have hl := hδ (e.symm ⟨u, hmem⟩)
      apply xor_remove_left (s i₀ u)
      simpa only [r, link, Equiv.apply_symm_apply] using hl
    have hall (u : Fin m × Bool) : s i u = (s i' u ^^ δ) := by
      by_cases hu : u = x
      · subst u
        have recover (l : Fin (2 * m)) : s l x = ((c ^^ g) ^^ s l y) :=
          xor_recover _ _ _ (hrel l)
        simp only [recover, hside y hxy.symm, Bool.xor_assoc]
      · exact hside u hu
    apply hT
    funext w
    have getWord (l : Fin (2 * m)) : (s l (w, false) ^^ s l (w, true)) = T l w := by
      simpa only [s, side, Bool.false_and, Bool.true_and, Bool.false_xor] using
        word_of_sides (T l w) (b l w)
    rw [← getWord i, ← getWord i']
    exact xor_same_right _ _ _ _ δ (hall (w, false)) (hall (w, true))
  have hc := Fintype.card_le_of_injective _ hfInj
  simp only [Fintype.card_fin, hS] at hc
  omega

end TDCSG.Tensor.CrossingPower.CutSynthesis
