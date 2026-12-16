/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.OffLineStrip
import Mathlib.Data.Fin.Tuple.Sort

/-! # Counting available switches relative to a prescribed line -/

@[expose] public noncomputable section

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.CriticalRadius
open scoped ComplexConjugate

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {m k : ℕ} {z : Fin m × Site → ℂ}

namespace OffLine

open SeparatedMasks Real

private def key (a b : ℝ) : WithTop ℝ := if b = 0 then ⊤ else ↑(-a / b)

private def initial (a b : ℝ) : Bool := decide (if b = 0 then a < 0 else 0 < b)

private theorem sign (a b t : ℝ) :
    decide (a + b * t < 0) = (initial a b ^^ decide (key a b < ↑t)) ∨ a + b * t = 0 := by
  by_cases hz : a + b * t = 0
  · exact .inr hz
  left
  rcases lt_trichotomy b 0 with h | h | h
  · simp only [key, initial, h.ne, ↓reduceIte, WithTop.coe_lt_coe,
      div_lt_iff_of_neg h, not_lt.mpr h.le, decide_false, Bool.false_xor]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor <;> intro <;> linarith
  · simp [key, initial, h]
  · simp only [key, initial, h.ne', ↓reduceIte, WithTop.coe_lt_coe,
      div_lt_iff₀ h, h, decide_true, Bool.true_xor]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    rcases (lt_or_gt_of_ne hz) with g | g <;> constructor <;> intro <;> linarith

private def vec (z : Fin m × Site → ℂ) (x : Fin m × Bool) : ℂ :=
  z (x.1, x.2, false) - z (x.1, x.2, true)

private theorem cut_sign {v b : Word m} {θ h : ℝ} (hv : above z θ h = oriented v b)
    (x : Fin m × Bool) :
    proj θ (vec z x) ≠ 0 ∧
      decide (proj θ (vec z x) < 0) = ((x.2 && v x.1) ^^ b x.1) := by
  have hp (c) : h < proj θ (z (x.1, x.2, c)) ↔ c = ((x.2 && v x.1) ^^ b x.1) := by
    change (x.1, x.2, c) ∈ above z θ h ↔ _
    rw [hv, mem_oriented]
  have he : proj θ (vec z x) =
      proj θ (z (x.1, x.2, false)) - proj θ (z (x.1, x.2, true)) := by
    simp only [proj, vec, Complex.sub_re, Complex.sub_im]
    ring
  rw [he]
  cases hc : ((x.2 && v x.1) ^^ b x.1)
  · have ht := (le_of_not_gt (by simpa [hc] using hp true)).trans_lt ((hp false).2 hc.symm)
    simp [sub_eq_zero, ht.ne', ht.not_gt]
  · have ht := (le_of_not_gt (by simpa [hc] using hp false)).trans_lt ((hp true).2 hc.symm)
    simp [sub_eq_zero, ht, ht.ne]

private theorem normalized (D Y : ℂ) (hp : 0 < planarDet D Y) (θ : ℝ)
    (hn : proj θ D ≠ 0) (u : ℂ) (hu : proj θ u ≠ 0) :
    decide (proj θ u < 0) = (initial (planarDet u Y) (planarDet D u) ^^
      decide (key (planarDet u Y) (planarDet D u) < ↑(proj θ Y / proj θ D)) ^^
      decide (proj θ D < 0)) := by
  have he : planarDet u Y + planarDet D u * (proj θ Y / proj θ D) =
      planarDet D Y * proj θ u / proj θ D := by
    rw [planarDet_proj θ D u Y, add_div, mul_div_cancel_right₀ _ hn, mul_div_assoc]
  have hz := div_ne_zero (mul_ne_zero hp.ne' hu) hn
  have hs := sign (planarDet u Y) (planarDet D u) (proj θ Y / proj θ D)
  rw [he] at hs
  rw [← hs.resolve_right hz]
  rcases hn.lt_or_gt with h | h <;> rcases hu.lt_or_gt with g | g <;>
    simp [div_neg_iff, mul_pos_iff_of_pos_left hp, mul_neg_iff, hp, hp.not_gt,
      h, g, h.not_gt, g.not_gt]

/-- Sort first by angular threshold. Within the block of constant links, put
the partners in the same order as their varying links. -/
private theorem sorted (f : Fin m × Bool → WithTop ℝ) :
    ∃ e : Fin m × Bool ≃ Fin (2 * m),
      (∀ x y, e x ≤ e y → f x ≤ f y) ∧
      ∀ i j a b, f (i, a) = ⊤ → f (j, b) = ⊤ → f (i, !a) ≠ ⊤ → f (j, !b) ≠ ⊤ →
        e (i, a) < e (j, b) → e (i, !a) < e (j, !b) := by
  have sort {α : Type} [LinearOrder α] (g : Fin m × Bool → α) :
      ∃ e : Fin m × Bool ≃ Fin (2 * m), ∀ x y, e x ≤ e y → g x ≤ g y := by
    let p := g ∘ (consecutive m).symm
    let e := ((Tuple.sort p).trans (consecutive m).symm).symm
    have hm : Monotone (g ∘ e.symm) := Tuple.monotone_sort p
    exact ⟨e, fun x y h ↦ by simpa using hm h⟩
  obtain ⟨r, hr⟩ := sort f
  let s := fun x : Fin m × Bool ↦ if f x = ⊤ then r (x.1, !x.2) else r x
  obtain ⟨e, he⟩ := sort fun x ↦ toLex (f x, s x)
  have hl x y (hy : f y ≠ ⊤) (h : e x ≤ e y) : s x ≤ s y := by
    rcases Prod.Lex.le_iff.mp (he x y h) with h' | h'
    · change f x < f y at h'
      have hne : f x ≠ ⊤ := ne_top_of_lt h'
      simp only [s, hne, hy, ↓reduceIte]
      exact le_of_not_gt (fun hn ↦ h'.not_ge (hr _ _ hn.le))
    exact h'.2
  refine ⟨e, fun x y h ↦ (Prod.Lex.le_iff.mp (he x y h)).elim LT.lt.le (fun h ↦ h.1.le), ?_⟩
  intro i j a b hi hj hi' hj' h
  have h₁ := (Prod.Lex.le_iff.mp (he _ _ h.le)).resolve_left
    (show ¬f (i, a) < f (j, b) by simp [hi])
  have h₂ := h₁.2
  change s (i, a) ≤ s (j, b) at h₂
  simp only [s, hi, hj, ↓reduceIte] at h₂
  by_contra! hh
  have h₃ := hl _ _ hi' hh
  simp only [s, hi', hj', ↓reduceIte] at h₃
  have heq := r.injective (le_antisymm h₂ h₃)
  have hab : a = b := by simpa using congrArg Bool.not (Prod.mk.inj heq).2
  exact h.ne (congrArg e (Prod.ext (Prod.mk.inj heq).1 hab))

private theorem card_bound (l : ℂ × ℂ) (f : Fin m × Bool → WithTop ℝ)
    (hf : ∀ x, planarDet l.2 (vec z x) = 0 → f x = ⊤) :
    (Finset.univ.filter fun x ↦ f x ≠ ⊤).card ≤ offLine z l := by
  classical
  let g (x : Fin m × Bool) := (x.1, x.2, decide (z (x.1, x.2, false) ∈ realAffineLine l))
  refine Finset.card_le_card_of_injOn g ?_ (fun x _ y _ he ↦ congrArg
    (fun p : Fin m × Site ↦ (p.1, p.2.1)) he)
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_cases h : z (x.1, x.2, false) ∈ realAffineLine l
  · simp only [g, h, decide_true]
    intro ht
    apply (Finset.mem_filter.mp hx).2
    apply hf
    obtain ⟨r, hr⟩ := h
    obtain ⟨s, hs⟩ := ht
    rw [vec, ← hr, ← hs]
    simp only [planarDet, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simpa only [g, h, decide_false] using h

open Walls.SwitchTable in
/-- After ordering the switches, only an initial segment can contribute
distinct rows. The trailing switches may all be executed together. -/
theorem ordered_prefix (l : ℂ × ℂ) (hD : l.2 ≠ 0) (hd : offLine z l < 2 * m) :
    ∃ (d : ℕ) (T : Fin (2 * m) → Word m) (e : Fin m × Bool ≃ Fin (2 * m)),
      d ≤ offLine z l ∧ Directed T e ∧
      (∀ w, Realizable z w → ∃ i, i.val ≤ d ∧ T i = w) ∧
      ∀ i j a b, d ≤ (e (i, a)).val → d ≤ (e (j, b)).val →
        (e (i, !a)).val < d → (e (j, !b)).val < d →
        e (i, a) < e (j, b) → e (i, !a) < e (j, !b) := by
  classical
  let D := l.2
  let Y : ℂ := ⟨-D.im, D.re⟩
  let f := fun x ↦ key (planarDet (vec z x) Y) (planarDet D (vec z x))
  let u := fun x ↦ initial (planarDet (vec z x) Y) (planarDet D (vec z x))
  let v := fun j ↦ u (j, false) ^^ u (j, true)
  obtain ⟨r, hr, hs⟩ := sorted f
  let d := (Finset.univ.filter fun x : Fin (2 * m) ↦ f (r.symm x) < ⊤).card
  have init (t : WithTop ℝ) x :
      (r x).val < (Finset.univ.filter fun y ↦ f (r.symm y) < t).card ↔ f x < t := by
    have h i j (hij : j ≤ i) (hi : f (r.symm i) < t) : f (r.symm j) < t :=
      lt_of_le_of_lt (hr _ _ (by simpa using hij)) hi
    rw [Fin.lt_card_filter_univ_iff_apply_of_imp _ h, r.symm_apply_apply]
  have hh : d ≤ offLine z l := by
    apply le_trans _ (card_bound l f fun x hx ↦ by simp [f, key, D, hx])
    exact Finset.card_le_card_of_injOn r.symm
      (fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.ne⟩)
      r.symm.injective.injOn
  have htop x : d ≤ (r x).val ↔ f x = ⊤ := by
    rw [← not_lt, show (r x).val < d ↔ f x < ⊤ from init _ _]
    simp
  let T := fun i : Fin (2 * m) ↦ walk r v i.val
  obtain ⟨e, he⟩ := SwitchCode.walk_directed r v
  have change (j) (b) : ∃ c, e (j, b) = r (j, c) :=
    ((walk_change_iff r v _ j).mp ((he _ j b).mp rfl).2).imp fun _ h ↦ h.symm
  have flip (j) (b c) (h : e (j, b) = r (j, c)) : e (j, !b) = r (j, !c) := by
    obtain ⟨a, ha⟩ := change j (!b)
    have hn : a ≠ c := by intro heq; rw [heq, ← h] at ha; simpa using e.injective ha
    rw [ha, (by decide : ∀ a c : Bool, a ≠ c → a = !c) a c hn]
  refine ⟨d, T, e, hh, he, ?_, ?_⟩
  · rintro w ⟨θ, h, b, hw⟩
    obtain ⟨i, hi⟩ : ∃ i, f i = ⊤ :=
      ⟨_, (htop (r.symm ⟨d, by omega⟩)).mp (by simp)⟩
    have hdet : planarDet D (vec z i) = 0 := by
      by_contra hn
      simp [f, key, hn] at hi
    have hp : 0 < planarDet D Y := by
      have hne : D.re ≠ 0 ∨ D.im ≠ 0 := by
        by_contra! heq
        exact hD (Complex.ext heq.1 heq.2)
      simp only [Y, planarDet]
      rcases hne with h' | h' <;> nlinarith [sq_pos_of_ne_zero h', sq_nonneg D.re, sq_nonneg D.im]
    have hn : proj θ D ≠ 0 := by
      intro hz
      have hh' := planarDet_proj θ D (vec z i) Y
      rw [hz, hdet, zero_mul, mul_zero, add_zero] at hh'
      exact (mul_ne_zero hp.ne' (cut_sign hw i).1) hh'
    let t : WithTop ℝ := ↑(proj θ Y / proj θ D)
    let n := (Finset.univ.filter fun y ↦ f (r.symm y) < t).card
    have hnd : n ≤ d := Finset.card_le_card (Finset.monotone_filter_right _
      fun _ _ h' ↦ lt_of_lt_of_le h' le_top)
    refine ⟨⟨n, by omega⟩, hnd, ?_⟩
    funext j
    have ha x : ((x.2 && w x.1) ^^ b x.1) = (u x ^^ decide (f x < t) ^^ decide (proj θ D < 0)) :=
      (cut_sign hw x).2.symm.trans (normalized _ _ hp θ hn _ (cut_sign hw x).1)
    have heq : ∀ a b c d f g h : Bool, b = (c ^^ f ^^ h) → (a ^^ b) = (d ^^ g ^^ h) →
        (c ^^ d ^^ f ^^ g) = a := by decide
    simp only [T, walk, v, show ∀ x, (r x).val < n ↔ f x < t from init t]
    exact heq _ _ _ _ _ _ _ (by simpa only [Bool.false_and, Bool.false_xor] using ha (j, false))
      (by simpa only [Bool.true_and] using ha (j, true))
  · intro i j a b
    obtain ⟨c, hc⟩ := change i a
    obtain ⟨g, hg⟩ := change j b
    rw [flip _ _ _ hc, flip _ _ _ hg, hc, hg, htop, htop]
    exact fun h₁ h₂ h₃ h₄ ↦ hs i j c g h₁ h₂ ((init _ _).mp h₃).ne ((init _ _).mp h₄).ne

/-- A purely geometric bound, independent of any recovery requirement. -/
theorem words (l : ℂ × ℂ) (hD : l.2 ≠ 0) :
    Nat.card {w : Word m // Realizable z w} ≤ offLine z l + 1 := by
  by_cases hm : m = 0
  · subst m
    have hh := Nat.card_le_card_of_injective (fun x : {w : Word 0 // Realizable z w} ↦ x.val)
      Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α := Word 0)] at hh
    simp only [Word, Fintype.card_fun, Fintype.card_fin, pow_zero] at hh
    exact hh.trans (by omega)
  by_cases hd : offLine z l < 2 * m
  · obtain ⟨d, T, _, hh, _, hw, _⟩ := ordered_prefix l hD hd
    choose i hi ht using fun x : {w : Word m // Realizable z w} ↦ hw x.val x.property
    let f (x) : Fin (d + 1) := ⟨(i x).val, Nat.lt_succ_of_le (hi x)⟩
    have hf : Function.Injective f := by
      intro x y he
      have heq : i x = i y := Fin.ext (congrArg (Fin.val (n := d + 1)) he)
      exact Subtype.ext (by rw [← ht x, ← ht y, heq])
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fin] at this
    omega
  · exact le_trans (card_realizable_le (by omega) z) (by omega)

end OffLine

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
