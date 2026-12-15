/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ThickClockSharp

/-!
# Exact angular clearance and geometric reversal
-/

@[expose] public section

open Equiv Metric TDCSG.Continuation.CyclicSensor TDCSG.Physics.SpinMask
open TDCSG.Physics.SensorBlocks

namespace TDCSG.Physics.ThickClock

noncomputable section

variable {p M : ℕ} [NeZero p] {u : Circle} {R : ℝ}

open Real

/-- One positive tick in radians. A positive left power moves in the opposite direction. -/
def spacing (p : ℕ) : ℝ := 2 * π / p

/-- Angular half-width cut out on the unit register by a common radius R. -/
def width (R : ℝ) : ℝ := arccos ((5 - R ^ 2) / 4)

theorem width_pos (hR : 1 < R) : 0 < width R :=
  arccos_pos.mpr (by nlinarith)

theorem width_lt_pi (hR : 1 ≤ R) (hr : R < 3) : width R < π :=
  arccos_lt_pi.mpr (by nlinarith)

theorem angle_test (hR : 1 ≤ R) (hr : R < 3) (i : ZMod p) {x : ℝ}
    (hx : u * ZMod.toCircle i = Circle.exp x) :
    Active u R i ↔ cos (width R) ≤ cos x := by
  have he : (u.val * ZMod.stdAddChar i).re = cos x := by
    rw [ZMod.stdAddChar_apply, ← Circle.coe_mul, hx, Circle.coe_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  rw [active_iff hR, he, width, cos_arccos (by nlinarith) (by nlinarith)]
  constructor <;> intro h <;> linarith

private theorem circle_one (hp : 1 < p) :
    ZMod.toCircle (1 : ZMod p) = Circle.exp (spacing p) := by
  have : Fact (1 < p) := ⟨hp⟩
  rw [ZMod.toCircle_eq_circleExp, ZMod.val_one, Nat.cast_one]
  unfold spacing
  congr 1
  ring

private theorem neighbors (hp : 1 < p) (hR : 1 ≤ R) (hr : R < 3)
    {i : ZMod p} {x : ℝ} (hx : u * ZMod.toCircle i = Circle.exp x) :
    (Active u R (i + 1) ↔ cos (width R) ≤ cos (x + spacing p)) ∧
    (Active u R (i - 1) ↔ cos (width R) ≤ cos (x - spacing p)) := by
  constructor
  · apply angle_test hR hr
    rw [AddChar.map_add_eq_mul, ← mul_assoc, hx, circle_one hp, Circle.exp_add]
  apply angle_test hR hr
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, ← mul_assoc, hx, AddChar.map_neg_eq_inv,
    circle_one hp, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg]

private theorem next_best (hR : 1 ≤ R) (hr : R < 3) {i : ZMod p} {x : ℝ}
    (hx : u * ZMod.toCircle i = Circle.exp x) (hl : -spacing p ≤ x) (hu : x ≤ spacing p)
    {j : ZMod p} (hj : j ≠ i) (ha : Active u R j) :
    cos (width R) ≤ cos (x + spacing p) ∨ cos (width R) ≤ cos (x - spacing p) := by
  let k := j - i
  have hk : (1 : ℝ) ≤ k.val := by exact_mod_cast ZMod.val_pos.mpr (sub_ne_zero.mpr hj)
  have hk' : (k.val : ℝ) + 1 ≤ p := by exact_mod_cast k.val_lt
  have hp := NeZero.pos p
  have hs : 0 < spacing p := by unfold spacing; positivity
  have he : spacing p * p = 2 * π := div_mul_cancel₀ _ (by positivity)
  let y := x + spacing p * k.val
  have hy : u * ZMod.toCircle j = Circle.exp y := by
    rw [show j = i + k by unfold k; abel, AddChar.map_add_eq_mul, ← mul_assoc, hx,
      ZMod.toCircle_eq_circleExp, show y = x + 2 * π * (k.val / p) by
        unfold y spacing; ring, Circle.exp_add]
  have hc := (angle_test hR hr j hy).mp ha
  have hy₁ : x + spacing p ≤ y := by unfold y; nlinarith
  have hy₂ : y ≤ x + 2 * π - spacing p := by unfold y; nlinarith
  rcases le_total y π with h | h
  · exact .inl (hc.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith) h hy₁))
  right
  rw [← cos_two_pi_sub y] at hc
  rw [← cos_neg (x - spacing p)]
  exact hc.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))

/-- Two or more active ticks exclude isolated active ticks. -/
theorem no_isolated (hp : 1 < p) (hR : 1 ≤ R) (hr : R < 3)
    {a b : ZMod p} (ha : Active u R a) (hb : Active u R b) (hab : a ≠ b)
    (i : ZMod p) (hi : Active u R i) : Active u R (i + 1) ∨ Active u R (i - 1) := by
  let z := u * ZMod.toCircle i
  let x := z.val.arg
  have hx : u * ZMod.toCircle i = Circle.exp x := (Circle.exp_arg z).symm
  obtain ⟨h₁, h₂⟩ := neighbors hp hR hr hx
  rw [h₁, h₂]
  have hc := (angle_test hR hr i hx).mp hi
  have hs : 0 < spacing p := by unfold spacing; positivity
  by_cases hl : -spacing p ≤ x
  · by_cases hu : x ≤ spacing p
    · by_cases he : a = i
      · exact next_best hR hr hx hl hu (he ▸ hab.symm) hb
      exact next_best hR hr hx hl hu he ha
    exact .inr (hc.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (Complex.arg_le_pi _) (by linarith)))
  left
  rw [← cos_neg x] at hc
  rw [← cos_neg (x + spacing p)]
  have hm : -π < x := Complex.neg_pi_lt_arg _
  exact hc.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))

private theorem abs_le_width (hR : 1 ≤ R) (hr : R < 3) {x : ℝ} (hx : |x| ≤ π) :
    cos (width R) ≤ cos x ↔ |x| ≤ width R := by
  rw [← cos_abs x]
  exact (strictAntiOn_cos.le_iff_ge ⟨arccos_nonneg _, (width_lt_pi hR hr).le⟩
    ⟨abs_nonneg _, hx⟩)

/-- The exact singleton window in principal angles. The angular edge of the central
tick is included, whereas the first neighbouring tick must stay strictly outside. -/
theorem singleton_iff (hp : 1 < p) (hR : 1 ≤ R) (hr : R < 3) {x : ℝ} (hx : |x| ≤ π) :
    (∀ i : ZMod p, Active (Circle.exp x) R i ↔ i = 0) ↔
      |x| ≤ width R ∧ |x| + width R < spacing p := by
  have : Fact (1 < p) := ⟨hp⟩
  have hz : Circle.exp x * ZMod.toCircle (0 : ZMod p) = Circle.exp x := by simp
  have hc := (angle_test hR hr _ hz).trans (abs_le_width hR hr hx)
  have hs : 0 < spacing p := by unfold spacing; positivity
  have hm : spacing p ≤ π := by
    have hn : (2 : ℝ) ≤ p := by exact_mod_cast hp
    unfold spacing
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  obtain ⟨h₁, h₂⟩ := neighbors hp hR hr hz
  constructor
  · intro h
    have hw := hc.mp ((h _).mpr rfl)
    refine ⟨hw, ?_⟩
    by_contra! he
    rcases le_total x 0 with ht | ht
    · rw [abs_of_nonpos ht] at he
      have ha : |x + spacing p| ≤ width R := by
        rw [abs_le]; constructor <;> linarith [le_abs_self x, neg_le_abs x]
      have := (h _).mp (h₁.mpr ((abs_le_width hR hr (ha.trans (width_lt_pi hR hr).le)).mpr ha))
      simp at this
    rw [abs_of_nonneg ht] at he
    have ha : |x - spacing p| ≤ width R := by
      rw [abs_le]; constructor <;> linarith [le_abs_self x, neg_le_abs x]
    have := (h _).mp (h₂.mpr ((abs_le_width hR hr (ha.trans (width_lt_pi hR hr).le)).mpr ha))
    simp at this
  rintro ⟨hw, he⟩ i
  refine ⟨fun hi ↦ by_contra fun hne ↦ ?_, fun h ↦ h.symm ▸ hc.mpr hw⟩
  have ht := abs_le.mp hw
  have ht' := neg_le_abs x
  have ht'' := le_abs_self x
  rcases next_best hR hr hz (by linarith) (by linarith) hne hi with h | h
  · have hu : cos (x + spacing p) ≤ cos (spacing p - |x|) := by
      by_cases h' : x + spacing p ≤ π
      · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) h' (by linarith)
      rw [← cos_two_pi_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    exact (cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [abs_nonneg x])
      (show width R < spacing p - |x| by linarith)).not_ge (h.trans hu)
  rw [← cos_neg (x - spacing p)] at h
  have hu : cos (-(x - spacing p)) ≤ cos (spacing p - |x|) := by
    by_cases h' : -(x - spacing p) ≤ π
    · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) h' (by linarith)
    rw [← cos_two_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  exact (cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [abs_nonneg x])
    (show width R < spacing p - |x| by linarith)).not_ge (h.trans hu)

/-- The original five-block word works uniformly throughout the singleton window. -/
theorem uniform_pair (hp : 1 < p) (hR : 1 ≤ R) (hr : R < 3) {x : ℝ}
    (hx : |x| ≤ width R) (ht : |x| + width R < spacing p)
    {a b c d : ZMod p} (hab : b ≠ a) (hcd : d ≠ c) :
    Moves (Circle.exp x) R a b c d (pair a b c d) := by
  have h := (singleton_iff hp hR hr (hx.trans (width_lt_pi hR hr).le)).mpr ⟨hx, ht⟩
  have hi := (h _).mpr rfl
  have hb := mt (h _).mp (sub_ne_zero.mpr hab)
  have hd := mt (h _).mp (sub_ne_zero.mpr hcd)
  simp only [Moves, pair, eval, Prod.fst_mul, gate_zpow_fst (zero_le_one.trans hR),
    center, Bool.false_eq_true, ↓reduceIte, Perm.mul_apply, Prod.fst_one, Perm.one_apply,
    shift hR, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  constructor
  · rw [zpow_one, park hi, hold hr, release hi, shift hR]
    simp
  · rw [idle hb, shift hR, Int.cast_natCast, ZMod.natCast_zmod_val, sub_sub_cancel,
      idle hd, shift hR]
    simp

/-- One acquisition works at every registration in the window. The interval contains
a neighbourhood of zero if the angular half-width lies strictly between zero and one tick. -/
theorem uniform_acquire (hp : 1 < p) (hR : 1 < R) (hr : R < 3) (hs : width R < spacing p)
    (D : Detector (ZMod p)ˣ M) (h : D.deck.index = 2) (g : (ZMod p)ˣ) :
    ∃ (ε : ℝ) (w : Word), 0 < ε ∧ w.length = 5 ∧ ∀ x : ℝ, |x| < ε →
      ∀ B, (eval p 2 R w).1 (site (Circle.exp x) (D.mark B : ZMod p)) =
        site (Circle.exp x) (↑(g * D.mark B) : ZMod p) := by
  obtain ⟨A, B, hn, hu⟩ := Nat.card_eq_two_iff.mp h
  have hm : (D.mark B : ZMod p) ≠ D.mark A := by
    intro he
    apply hn
    simpa only [D.mark_spec] using
      congrArg (QuotientGroup.mk' D.deck) (Units.ext he).symm
  have hm' : (↑(g * D.mark B) : ZMod p) ≠ ↑(g * D.mark A) :=
    fun he ↦ hm (congrArg Units.val (mul_left_cancel (Units.ext he)))
  refine ⟨min (width R) (spacing p - width R),
    pair (p := p) ↑(D.mark A) ↑(D.mark B) ↑(g * D.mark A) ↑(g * D.mark B),
    lt_min (width_pos hR) (sub_pos.mpr hs), rfl, fun x hx C ↦ ?_⟩
  obtain ⟨hx, ht⟩ := lt_min_iff.mp hx
  have hw := uniform_pair hp hR.le hr hx.le (lt_sub_iff_add_lt.mp ht) hm hm'
  rcases show C ∈ ({A, B} : Set _) from hu.symm ▸ Set.mem_univ C with rfl | hC
  · exact hw.1
  rw [Set.mem_singleton_iff.mp hC]
  exact hw.2

/-- Sharp geometric reversal using only two active and two adjacent inactive witnesses. -/
theorem sharp (hR : 1 ≤ R) (hr : R < 3) (hp : 2 < p)
    {i j : ZMod p} (hi : Active u R i) (hj : Active u R j) (hij : i ≠ j)
    {a : ZMod p} (ha : ¬ Active u R a) (hb : ¬ Active u R (a + 1)) :
    (∃ w : Word, w.length = 7 ∧ Moves u R a (a + 1) (a + 1) a w) ∧
      ∀ w, Moves u R a (a + 1) (a + 1) a w → 7 ≤ w.length :=
  reverse_adjacent hR hr hp ⟨i, hi⟩ (no_isolated (by omega) hR hr hi hj hij) ha hb

end

end TDCSG.Physics.ThickClock
