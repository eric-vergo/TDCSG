/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SensorBlocks

/-!
# Phase tolerance for two marked ticks on thickened disks
-/

@[expose] public section

open Equiv Metric TDCSG.Continuation.CyclicSensor TDCSG.Physics.SpinMask
open TDCSG.Physics.SensorBlocks

namespace TDCSG.Physics.ThickClock

noncomputable section

variable {p M : ℕ} [NeZero p] {u : Circle} {R : ℝ}

/-- The closed right test on the original unit register. -/
def Active (u : Circle) (R : ℝ) (i : ZMod p) : Prop := dist (site u i) rightCenter ≤ R

/-- The hypothetical reflected position, used only when the right test passes. -/
def bay (u : Circle) (i : ZMod p) : ℂ := 2 - site u i

/-- Both marks follow the very same signed word. -/
def Moves (u : Circle) (R : ℝ) (a b c d : ZMod p) (w : Word) : Prop :=
  (eval p 2 R w).1 (site u a) = site u c ∧ (eval p 2 R w).1 (site u b) = site u d

theorem site_injective (u : Circle) : Function.Injective (site (p := p) u) :=
  fun _ _ h ↦ ZMod.injective_stdAddChar (mul_left_cancel₀ (Circle.coe_ne_zero u)
    (add_left_cancel h))

theorem site_dist (u : Circle) (i : ZMod p) : dist (site u i) leftCenter = 1 := by
  simp [site, dist_eq_norm, ZMod.stdAddChar_apply]

theorem bay_dist (u : Circle) (i : ZMod p) : 3 ≤ dist (bay u i) leftCenter := by
  have h := norm_sub_norm_le (4 : ℂ) (u.val * ZMod.stdAddChar i)
  rw [dist_eq_norm, show bay u i - leftCenter = 4 - u.val * ZMod.stdAddChar i by
    unfold bay site leftCenter; ring]
  norm_num [ZMod.stdAddChar_apply] at h
  exact h

theorem bay_ne_site (u : Circle) (i j : ZMod p) : bay u i ≠ site u j := by
  intro h
  have := bay_dist u i
  rw [h, site_dist] at this
  norm_num at this

theorem active_iff (hR : 1 ≤ R) (u : Circle) (i : ZMod p) :
    Active u R i ↔ 5 - 4 * (u.val * ZMod.stdAddChar i).re ≤ R ^ 2 := by
  unfold Active
  rw [← sq_le_sq₀ dist_nonneg (zero_le_one.trans hR), dist_eq_norm,
    ← Complex.normSq_eq_norm_sq,
    show site u i - rightCenter = u.val * ZMod.stdAddChar i - 2 by
      unfold site leftCenter rightCenter; ring,
    Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  norm_num [ZMod.stdAddChar_apply]
  constructor <;> intro h <;> linarith

/-- The exact angular clearance test, including a tick at the edge of the right disk. -/
theorem zero_active_iff (hR : 1 ≤ R) (t : ℝ) :
    Active (Circle.exp t) R (0 : ZMod p) ↔ 5 - 4 * Real.cos t ≤ R ^ 2 := by
  simp [active_iff hR, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos]

private theorem orbit_sum (u : Circle) (i : ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    ∑ n : ZMod p, (u.val * ZMod.stdAddChar (i + n * t)).re = 0 := by
  let f := fun n : ZMod p ↦ u.val * ZMod.stdAddChar (i + n * t)
  have h : (∑ n, f n) * ZMod.stdAddChar t = ∑ n, f n := by
    rw [Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight 1)
    intro n
    change f n * _ = f (n + 1)
    simp only [f, add_mul, one_mul, AddChar.map_add_eq_mul, mul_assoc]
  have hn : ZMod.stdAddChar t ≠ 1 := fun he ↦ ht (ZMod.injective_stdAddChar (by simpa using he))
  have hz := (mul_eq_zero.mp (show (∑ n, f n) * (ZMod.stdAddChar t - 1) = 0 by
    rw [mul_sub, h, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hn)
  rw [← Complex.re_sum, hz, Complex.zero_re]

/-- Every nonzero translation leaves the active set somewhere, even at composite level.
Otherwise an active orbit and an inactive orbit would have strictly ordered real means. -/
theorem escape (hR : 1 ≤ R) (hi : ∃ i : ZMod p, Active u R i)
    (hj : ∃ j : ZMod p, ¬ Active u R j) (t : ZMod p) (ht : t ≠ 0) :
    ∃ k, Active u R k ∧ ¬ Active u R (k + t) := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  by_contra! h
  have step (x : ZMod p) (hx : Active u R x) (n : ZMod p) : Active u R (x + n * t) := by
    rw [← ZMod.natCast_zmod_val n]
    generalize n.val = m
    induction m with
    | zero => simpa using hx
    | succ m ih => simpa [add_mul, add_assoc] using h _ ih
  have he : (∑ n : ZMod p, (u.val * ZMod.stdAddChar (j + n * t)).re) <
      ∑ n : ZMod p, (u.val * ZMod.stdAddChar (i + n * t)).re := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro n _
    have hn : ¬ Active u R (j + n * t) := fun hm ↦ hj (by
      simpa [neg_mul] using step _ hm (-n))
    rw [active_iff hR] at hn
    linarith [(active_iff hR _ _).mp (step i hi n)]
  rw [orbit_sum _ _ ht, orbit_sum _ _ ht] at he
  exact lt_irrefl _ he

theorem shift (hR : 1 ≤ R) (u : Circle) (i : ZMod p) (k : ℤ) :
    (diskPerm p leftCenter R ^ k) (site u i) = site u (i - (k : ZMod p)) := by
  have hk : 0 ≤ k % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne p)
  have hm : site u i ∈ closedBall leftCenter R := by
    exact mem_closedBall.mpr ((site_dist u i).le.trans hR)
  rw [zpow_eq_zpow_emod' _ (diskPerm_pow_order (NeZero.ne p) _ _),
    ← Int.toNat_of_nonneg hk, zpow_natCast, diskPerm_pow_apply_of_mem hm]
  have ha : Complex.exp (-(2 * Real.pi * Complex.I / p)) ^ (k % (p : ℤ)).toNat =
      ZMod.stdAddChar (-k : ZMod p) := by
    conv_rhs =>
      rw [← ZMod.intCast_mod k p, ← Int.toNat_of_nonneg hk, ← Int.cast_neg,
        ZMod.stdAddChar_coe]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [ha, site, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

theorem hold (hr : R < 3) (u : Circle) (i : ZMod p) (k : ℤ) :
    (diskPerm p leftCenter R ^ k) (bay u i) = bay u i := by
  exact Perm.zpow_apply_eq_self_of_apply_eq_self (diskRotation_of_notMem
    (mt mem_closedBall.mp (hr.trans_le (bay_dist u i)).not_ge)) _

theorem idle {i : ZMod p} (hi : ¬ Active u R i) (k : ℤ) :
    (diskPerm 2 rightCenter R ^ k) (site u i) = site u i :=
  Perm.zpow_apply_eq_self_of_apply_eq_self (diskRotation_of_notMem (mt mem_closedBall.mp hi)) _

theorem park {i : ZMod p} (hi : Active u R i) :
    diskPerm 2 rightCenter R (site u i) = bay u i := by
  rw [diskPerm_apply, diskRotation_of_mem (mem_closedBall.mpr hi), rotation]
  norm_num [bay, rightCenter, show -(2 * Real.pi * Complex.I / (2 : ℂ)) =
    -(Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

theorem release {i : ZMod p} (hi : Active u R i) :
    diskPerm 2 rightCenter R (bay u i) = site u i := by
  rw [← park hi, ← Perm.mul_apply, ← pow_two, diskPerm_pow_order (by decide), Perm.one_apply]

/-- Choose entrance and exit independently. A positive left power subtracts ticks.
The rightmost block acts first. -/
def exchange (a b c d i j : ZMod p) : Word :=
  [(false, (j - d).val), (true, 1), (false, (i - (j + (c - d))).val), (true, 1),
    (false, (i + (b - a) - j).val), (true, 1), (false, (a - i).val)]

theorem exchange_spec (hR : 1 ≤ R) (hr : R < 3) {a b c d i j : ZMod p}
    (hi : Active u R i) (hb : ¬ Active u R (i + (b - a)))
    (hj : Active u R j) (hc : ¬ Active u R (j + (c - d))) :
    Moves u R a b c d (exchange a b c d i j) := by
  simp only [Moves, exchange, eval, Prod.fst_mul, gate_zpow_fst (zero_le_one.trans hR),
    center, Bool.false_eq_true, ↓reduceIte, Perm.mul_apply, Prod.fst_one, Perm.one_apply,
    shift hR, Int.cast_natCast, ZMod.natCast_zmod_val, sub_sub_cancel, zpow_one,
    gate_fst (zero_le_one.trans hR),
    show b - (a - i) = i + (b - a) by abel]
  constructor
  · rw [park hi, hold hr, release hi, shift hR, Int.cast_natCast, ZMod.natCast_zmod_val,
      sub_sub_cancel, ← zpow_one (diskPerm 2 rightCenter R), idle hc, shift hR,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    congr 1
    abel
  · rw [← zpow_one (diskPerm 2 rightCenter R), idle hb, shift hR, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_sub_cancel, zpow_one, park hj, hold hr, release hj,
      shift hR, Int.cast_natCast, ZMod.natCast_zmod_val, sub_sub_cancel]

/-- Seven blocks suffice at every level when there are ticks on both sides of the test. -/
theorem seven (hR : 1 ≤ R) (hr : R < 3) (hi : ∃ i : ZMod p, Active u R i)
    (hj : ∃ j : ZMod p, ¬ Active u R j) {a b c d : ZMod p} (hab : b ≠ a) (hcd : d ≠ c) :
    ∃ w : Word, w.length = 7 ∧ Moves u R a b c d w := by
  obtain ⟨i, h₁, h₂⟩ := escape hR hi hj _ (sub_ne_zero.mpr hab)
  obtain ⟨j, h₃, h₄⟩ := escape hR hi hj _ (sub_ne_zero.mpr hcd.symm)
  exact ⟨_, rfl, exchange_spec hR hr h₁ h₂ h₃ h₄⟩

/-- Every two-fibre detector admits acquisition on this same offset register. -/
theorem acquire (hR : 1 ≤ R) (hr : R < 3) (hi : ∃ i : ZMod p, Active u R i)
    (hj : ∃ j : ZMod p, ¬ Active u R j) (D : Detector (ZMod p)ˣ M)
    (h : D.deck.index = 2) (g : (ZMod p)ˣ) :
    ∃ w : Word, w.length = 7 ∧ ∀ B, (eval p 2 R w).1 (site u (D.mark B : ZMod p)) =
      site u (↑(g * D.mark B) : ZMod p) := by
  obtain ⟨A, B, hn, hu⟩ := Nat.card_eq_two_iff.mp h
  have hm : (D.mark B : ZMod p) ≠ D.mark A := by
    intro he
    apply hn
    simpa only [D.mark_spec] using
      congrArg (QuotientGroup.mk' D.deck) (Units.ext he).symm
  have hm' : (↑(g * D.mark B) : ZMod p) ≠ ↑(g * D.mark A) :=
    fun he ↦ hm (congrArg Units.val (mul_left_cancel (Units.ext he)))
  obtain ⟨w, hw, h₁, h₂⟩ := seven hR hr hi hj hm hm'
  refine ⟨w, hw, fun C ↦ ?_⟩
  rcases show C ∈ ({A, B} : Set _) from hu.symm ▸ Set.mem_univ C with rfl | hC
  · exact h₁
  · rw [Set.mem_singleton_iff.mp hC]
    exact h₂

theorem half (R : ℝ) (k : ℤ) :
    (diskPerm 2 rightCenter R ^ k) = 1 ∨
      (diskPerm 2 rightCenter R ^ k) = diskPerm 2 rightCenter R := by
  rw [zpow_eq_zpow_emod' _ (diskPerm_pow_order (by decide : 2 ≠ 0) _ _)]
  have h : k % (↑(2 : ℕ) : ℤ) = 0 ∨ k % (↑(2 : ℕ) : ℤ) = 1 := by omega
  rcases h with h | h <;> rw [h] <;> simp

/-- With an empty or a full active set the whole ring translates together, possibly
ending entirely parked. -/
theorem rigid (hR : 1 ≤ R) (hr : R < 3)
    (h : (∀ i : ZMod p, ¬ Active u R i) ∨ ∀ i : ZMod p, Active u R i) (w : Word) :
    ∃ s : ZMod p, (∀ i, (eval p 2 R w).1 (site u i) = site u (i + s)) ∨
      ((∀ i : ZMod p, Active u R i) ∧ ∀ i, (eval p 2 R w).1 (site u i) = bay u (i + s)) := by
  induction w with
  | nil => exact ⟨0, .inl (by simp)⟩
  | cons b w ih =>
    obtain ⟨b, k⟩ := b
    obtain ⟨s, hs⟩ := ih
    cases b <;> simp only [eval, Prod.fst_mul, Perm.mul_apply,
      gate_zpow_fst (zero_le_one.trans hR), center, Bool.false_eq_true, ↓reduceIte]
    · rcases hs with hs | ⟨ha, hs⟩
      · exact ⟨s - (k : ZMod p), .inl fun i ↦ by rw [hs, shift hR, add_sub_assoc]⟩
      · exact ⟨s, .inr ⟨ha, fun i ↦ by rw [hs, hold hr]⟩⟩
    refine ⟨s, ?_⟩
    rcases half R k with hk | hk
    · simpa only [hk, Perm.one_apply] using hs
    rw [hk]
    rcases hs with hs | ⟨ha, hs⟩
    · rcases h with h | h
      · exact .inl fun i ↦ by rw [hs, ← zpow_one (diskPerm 2 rightCenter R), idle (h _)]
      · exact .inr ⟨h, fun i ↦ by rw [hs, park (h _)]⟩
    exact .inl fun i ↦ by rw [hs, release (ha _)]

/-- Exact radius and registration criterion for changing the directed separation. -/
theorem moves_iff (hR : 1 ≤ R) (hr : R < 3) {a b c d : ZMod p}
    (hab : b ≠ a) (hcd : d ≠ c) (hne : d - c ≠ b - a) :
    (∃ w : Word, Moves u R a b c d w) ↔
      (∃ i : ZMod p, Active u R i) ∧ (∃ i : ZMod p, ¬ Active u R i) := by
  constructor
  · rintro ⟨w, h₁, h₂⟩
    by_contra h
    have ht : (∀ i : ZMod p, ¬ Active u R i) ∨ ∀ i : ZMod p, Active u R i := by
      by_cases he : ∃ i : ZMod p, Active u R i
      · exact .inr fun i ↦ by_contra fun hi ↦ h ⟨he, i, hi⟩
      exact .inl (not_exists.mp he)
    obtain ⟨s, hs | ⟨_, hs⟩⟩ := rigid hR hr ht w
    · apply hne
      rw [site_injective u (h₂.symm.trans (hs b)), site_injective u (h₁.symm.trans (hs a)),
        add_sub_add_right_eq_sub]
    exact bay_ne_site u _ _ ((hs a).symm.trans h₁)
  · rintro ⟨hi, hj⟩
    obtain ⟨w, _, hw⟩ := seven hR hr hi hj hab hcd
    exact ⟨w, hw⟩

end

end TDCSG.Physics.ThickClock
