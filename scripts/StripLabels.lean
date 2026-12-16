/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # The matched strips at width four and robustness of the rank obstruction -/

open TDCSG.Tensor TDCSG.Tensor.CrossingPower TDCSG.Tiling TDCSG.Tiling.Distance
open CutSynthesis CutSynthesis.Capacity CutSynthesis.RankGaps StripLabels
open SeparatedMasks (planarDet planarDet_proj)

namespace StripLabelsCheck

variable {k m : ℕ}

/-- Three determinant signs certifying that an affine cut cannot put A and D on
the same side and B and C on the other side. -/
def Apart (A B C D : ℂ) :=
  0 < planarDet (A - B) (A - C) ∧
  0 < planarDet (C - D + (B - D)) (A - C) ∧
  0 < planarDet (A - B) (C - D + (B - D))

example : Apart ⟨-1, 0⟩ ⟨2, 1⟩ ⟨-2, 0⟩ ⟨1, 1⟩ := by norm_num [Apart, planarDet]
example : ¬Apart ⟨-7, 0⟩ ⟨8, 0⟩ ⟨-8, 0⟩ ⟨7, 0⟩ := by norm_num [Apart, planarDet]

private theorem agree {A B C D : ℂ} (h : Apart A B C D) (θ t : ℝ)
    (hab : t < proj θ A ↔ ¬t < proj θ B) (hcd : t < proj θ C ↔ ¬t < proj θ D) :
    t < proj θ A ↔ t < proj θ C := by
  have he := planarDet_proj θ (A - B) (C - D + (B - D)) (A - C)
  have hd (a b : ℂ) : proj θ (a - b) = proj θ a - proj θ b := by
    simp only [proj, Complex.sub_re, Complex.sub_im]
    ring
  have ha (a b : ℂ) : proj θ (a + b) = proj θ a + proj θ b := by
    simp only [proj, Complex.add_re, Complex.add_im]
    ring
  rw [ha, hd, hd, hd, hd] at he
  obtain ⟨h₁, h₂, h₃⟩ := h
  constructor
  · intro hp
    by_contra hn
    have hb := not_lt.mp (hab.mp hp)
    have hc := not_lt.mp hn
    have hd := of_not_not (mt hcd.mpr hn)
    have hg := add_pos (mul_pos h₂ (show 0 < proj θ A - proj θ B by linarith))
      (mul_pos h₃ (show 0 < proj θ A - proj θ C by linarith))
    rw [← he] at hg
    exact hg.not_ge (mul_nonpos_of_nonneg_of_nonpos h₁.le (by linarith))
  · intro hp
    by_contra hn
    have hb := of_not_not (mt hab.mpr hn)
    have hc := not_lt.mp hn
    have hd := not_lt.mp (hcd.mp hp)
    have hg := add_neg (mul_neg_of_pos_of_neg h₂ (show proj θ A - proj θ B < 0 by linarith))
      (mul_neg_of_pos_of_neg h₃ (show proj θ A - proj θ C < 0 by linarith))
    rw [← he] at hg
    exact hg.not_ge (mul_nonneg h₁.le (by linarith))

private def SafeAt (z : Fin m × Site → ℂ) (j l : Fin m) (a : Bool) :=
  Apart (z (j, a, false)) (z (j, a, true)) (z (l, a, false)) (z (l, a, true))

private theorem same_bit {z : Fin m × Site → ℂ} {j l : Fin m} (h : ∀ a, SafeAt z j l a)
    {w : Word m} (hw : Realizable z w) : w j = w l := by
  obtain ⟨θ, t, b, hc⟩ := hw
  have he (i a c) : t < proj θ (z (i, a, c)) ↔ c = ((a && w i) ^^ b i) := by
    change (i, a, c) ∈ above z θ t ↔ _
    rw [hc, mem_oriented]
  have ho (i a) : t < proj θ (z (i, a, false)) ↔ ¬t < proj θ (z (i, a, true)) := by
    rw [he, he]
    cases ((a && w i) ^^ b i) <;> decide
  have hf (a) := agree (h a) θ t (ho j a) (ho l a)
  have hb : b j = b l := by
    have hh := hf false
    rw [he, he] at hh
    simpa using hh
  have hh := hf true
  rw [he, he, hb] at hh
  exact (by decide : ∀ x y a : Bool, (false = ((true && x) ^^ a) ↔
    false = ((true && y) ^^ a)) → x = y) _ _ _ hh

private theorem separated {s : Word k} {i : Fin k} (hs : s i = true)
    (hi : i.val + 1 < k) (a : Bool) : SafeAt (relabel s) (left i) (right i) a := by
  let A := relabel s (left i, a, false)
  let B := relabel s (left i, a, true)
  let C := relabel s (right i, a, false)
  let D := relabel s (right i, a, true)
  have hb : D - C = B - A := by
    dsimp only [C, D]
    rw [← partner_left hs]
    exact parallel s (left i) a
  have he : C - D + (B - D) = (A - B) + (A - C) := by linear_combination -2 * hb
  have hf (j : Fin (2 * k)) :
      (FiniteSwitch.twice _ (j, a)).val = j.val + (if a then 2 * k else 0) := by
    cases a
    · change j.val + 2 * k * 0 = _
      simp
    · change j.val + 2 * k * 1 = _
      simp
  have hd : planarDet (A - B) (A - C) = 1 := by
    have hl : (right i).val + (if a then 2 * k else 0) + 2 < 2 * (2 * k) := by
      dsimp [right]
      split <;> omega
    simp only [planarDet, A, B, C, relabel, exchange, Function.comp_apply,
      Bool.false_eq_true, ↓reduceIte, partner_left hs, OffLine.placement, linkLabel,
      Equiv.coe_fn_mk, Bool.and_false, Bool.xor_false, Complex.sub_re, Complex.sub_im,
      OffLine.strip, hf, hl]
    simp [left, right]
  change Apart A B C D
  unfold Apart
  rw [he]
  simp only [planarDet, Complex.add_re, Complex.add_im] at hd ⊢
  constructor
  · linarith
  constructor <;> linarith

/-- Swap one pair in both halves, away from the final horizontal links.
Both bits stay equal on every admissible cut throughout an open neighborhood. -/
theorem robust {s : Word k} {i : Fin k} (hs : s i = true) (hi : i.val + 1 < k) :
    ∃ U : Set (Fin (2 * k) × Site → ℂ), IsOpen U ∧ relabel s ∈ U ∧
      ∀ z ∈ U, (∀ w, Realizable z w → w (left i) = w (right i)) ∧ ∀ q, ¬Resolves z q := by
  let U := {z | ∀ a, SafeAt z (left i) (right i) a}
  have ho : IsOpen U := by
    simp only [U, Set.ofPred_forall, SafeAt, Apart, Set.ofPred_and]
    refine isOpen_iInter_of_finite fun _ ↦ IsOpen.inter ?_ (IsOpen.inter ?_ ?_) <;>
      apply isOpen_lt continuous_const <;> unfold planarDet <;> fun_prop
  refine ⟨U, ho, separated hs hi, fun z hz ↦ ⟨fun _ hw ↦ same_bit hz hw, ?_⟩⟩
  intro q hr
  obtain ⟨T, ht, hT⟩ := resolves_iff.mp hr
  have he j := same_bit hz (ht j)
  have hq : 0 < q := by
    by_contra! hn
    have ht : (fun _ ↦ false : Word (2 * k)) = fun _ ↦ true :=
      hT (funext fun j ↦ by have := j.isLt; omega)
    exact Bool.false_ne_true (congrFun ht (left i))
  have h := hT.columns (a := left i) (b := right i) ⟨0, hq⟩ (by simp [he])
  simp [left, right] at h

/-- All eight labelled rows in the order of the strict witnesses. -/
theorem four_rows :
    PatternSynthesis.row (m := 4) =
      ![![false, false, false, false], ![true, false, false, false],
        ![true, true, false, false], ![true, true, true, false],
        ![true, true, true, true], ![false, true, true, true],
        ![false, false, true, true], ![false, false, false, true]] := by decide

/-- The final word distinguishes the raised strip from either original labelling. -/
theorem fourth_only : Realizable (full 4) ![false, false, false, true] ∧
    ¬Realizable (OffLine.placement 4) ![false, false, false, true] ∧
    ¬Realizable (paired 2) ![false, false, false, true] := by
  rw [(full_movable (m := 4) (by decide)).at_center.2,
    strip_menu (by decide), paired_menu (by decide)]
  decide

/-- There are sixteen binary terms. One exchange leaves twelve profiles and
two exchanges leave nine. The two quotient problems have different read costs. -/
theorem four_costs :
    Nat.card (Word 4) = 16 ∧
    Nat.card (Set.range (profile (relabel ![true, false]))) = 12 ∧
    Nat.card (Set.range (profile (paired 2))) = 9 ∧
    (∀ q, Extracts (relabel ![true, false]) q ↔ 3 ≤ q) ∧
    (∀ q, Extracts (paired 2) q ↔ 2 ≤ q) ∧
    (∀ q, Resolves (OffLine.placement 4) q ↔ 4 ≤ q) ∧
    (∀ q, Resolves (full 4) q ↔ 4 ≤ q) ∧
    (∀ q, ¬Resolves (paired 2) q) := by
  refine ⟨by simp, ?_, paired_classes (by decide), ?_,
    paired_extract_iff (by decide), fun _ ↦ strip_read_iff (k := 2) (by decide),
    fun _ ↦ exact_iff (full_movable (by decide)).at_center.2 (by decide), ?_⟩
  · rw [classes (by decide)]
    decide
  · intro q
    rw [extract_iff (by decide)]
    have he : (Finset.univ.filter fun i ↦ ![true, false] i = true).card = 1 := by decide
    rw [he]
    omega
  · intro q
    simp [paired, relabel_read_iff (k := 2) (by decide)]

/-- Two singletons collide under every admissible rank on the paired strip. -/
theorem four_collision :
    profile (paired 2) ![true, false, false, false] =
      profile (paired 2) ![false, true, false, false] ∧
    profile (OffLine.placement 4) ![true, false, false, false] ≠
      profile (OffLine.placement 4) ![false, true, false, false] := by
  refine ⟨(weight_iff (by decide)).mpr (by decide), fun he ↦ ?_⟩
  obtain ⟨p, hp⟩ := strip_reads (m := 4) (by decide)
  exact (by decide : (![true, false, false, false] : Word 4) ≠ ![false, true, false, false])
    (hp (funext fun i ↦ congrFun he (p i)))

/-- The same columns correct each singleton and fail on the adjacent and separated pairs. -/
theorem four_code :
    StripLabels.Optimal (k := 2) (paired 2) (PatternCapacity.column 4) ∧
    StripLabels.Optimal (k := 2) (OffLine.placement 4) (PatternCapacity.column 4) ∧
    StripLabels.Optimal (k := 2) (full 4) (PatternCapacity.column 4) ∧
    ¬Recoverable (PatternCapacity.column 4) {0, 1} ∧
    ¬Recoverable (PatternCapacity.column 4) {0, 2} := by
  obtain ⟨hc, hs, hr⟩ := common_code (k := 2) (by decide)
  have h t := (hr {t}).mpr (by simp)
  refine ⟨⟨hc, fun i w e ↦ (hs i w e).2.1 _, h⟩, ⟨hc, fun i w e ↦ (hs i w e).1, h⟩,
    ⟨hc, fun i w e ↦ (hs i w e).2.2, h⟩, ?_, ?_⟩ <;> rw [hr] <;> decide

#print axioms strip_joint
#print axioms strip_menu
#print axioms strip_strict
#print axioms complete_menu_cost
#print axioms complete_minimum
#print axioms raised_eq
#print axioms movable_of_strict
#print axioms full_movable
#print axioms full_count
#print axioms relabel_range
#print axioms relabel_injective
#print axioms relabel_count
#print axioms parallel
#print axioms relabel_menu
#print axioms paired_menu
#print axioms weight_step
#print axioms record_iff
#print axioms weight_iff
#print axioms classes
#print axioms paired_classes
#print axioms relabel_read_iff
#print axioms available_card
#print axioms extract_iff
#print axioms paired_extract_iff
#print axioms common_code
#print axioms relabel_encodes
#print axioms strip_support
#print axioms optimal_iff
#print axioms optimal_losses
#print axioms extra_code
#print axioms robust
#print axioms four_rows
#print axioms fourth_only
#print axioms four_costs
#print axioms four_collision
#print axioms four_code

end StripLabelsCheck
