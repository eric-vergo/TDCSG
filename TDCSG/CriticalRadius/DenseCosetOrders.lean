/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Data.Nat.Totient
public import TDCSG.CriticalRadius.SwitchWalk

import TDCSG.CriticalRadius.DenseGenerators
import TDCSG.CriticalRadius.Nonempty
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.ForMathlib.BoundedSteps

/-!
# Orders admitting dense coset walks

An infinite normalized switch walk can be covered by finitely many cosets of a dense
subgroup with a proper integer height at some radius exactly when the cyclotomic degree
of the rotation is greater than four. At these orders two translates suffice at radius
`13`. A walk with such a cover at the critical radius implies its algebraicity.
-/

@[expose] public section

open Complex Relation Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- An infinite-range normalized switch walk at radius `r` whose pulled-back centres
are covered by finitely many cosets of a dense subgroup with a proper integer height. -/
def HasDenseCosetWalk (n : ℕ) (r : ℝ) : Prop :=
  ∃ (p : ℂ) (a c : ℕ → ℂ) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
    Dense (H : Set ℂ) ∧
    (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
    (range a).Infinite ∧
    (∀ i, ∃ b ∈ A, a i - b ∈ H) ∧
    (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
    (∀ i, dist p (a i) ≤ r) ∧
    ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i

/-- The same walk and coset cover work at all larger radii. -/
theorem HasDenseCosetWalk.mono {n : ℕ} {r s : ℝ} (h : HasDenseCosetWalk n r) (hrs : r ≤ s) :
    HasDenseCosetWalk n s := by
  obtain ⟨p, a, c, A, H, f, hdense, hproper, hinf, hcoset, hc, hactive, hstep⟩ := h
  exact ⟨p, a, c, A, H, f, hdense, hproper, hinf, hcoset, hc,
    fun i ↦ (hactive i).trans hrs, hstep⟩

private theorem four_lt_totient_iff_fin :
    ∀ n : Fin 61, 4 < n.val.totient ↔ n.val = 7 ∨ n.val = 9 ∨ n.val = 11 ∨ 13 ≤ n.val := by
  decide

private theorem le_twelve_of_totient_le_four (n : ℕ) (h : n.totient ≤ 4) : n ≤ 12 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · omega
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hpos : 0 < p * m := by omega
    have hφpos := Nat.totient_pos.2 hpos
    have hpφ := (Nat.le_of_dvd hφpos (Nat.totient_dvd_of_dvd (dvd_mul_right p m))).trans h
    rw [Nat.totient_prime hp] at hpφ
    have hp₅ : p ≤ 5 := by omega
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun he ↦ by simp [he] at hpos
    have hmlt : m < p * m := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hmpos
    have hmφ := (Nat.le_of_dvd hφpos (Nat.totient_dvd_of_dvd (dvd_mul_left m p))).trans h
    have hm₁₂ := ih m hmlt hmφ
    have hsmall : p * m < 61 := Nat.lt_succ_of_le (Nat.mul_le_mul hp₅ hm₁₂)
    have hclass : (p * m = 7 ∨ p * m = 9 ∨ p * m = 11 ∨ 13 ≤ p * m) →
        4 < (p * m).totient := (four_lt_totient_iff_fin ⟨p * m, hsmall⟩).2
    omega

/-- Orders of cyclotomic degree greater than four. -/
theorem four_lt_totient_iff {n : ℕ} :
    4 < n.totient ↔ n = 7 ∨ n = 9 ∨ n = 11 ∨ 13 ≤ n := by
  by_cases hn : n < 61
  · exact four_lt_totient_iff_fin ⟨n, hn⟩
  · have hφ : 4 < n.totient := by
      by_contra! h
      exact hn (lt_of_le_of_lt (le_twelve_of_totient_le_four n h) (by decide))
    exact iff_of_true hφ (Or.inr (Or.inr (Or.inr (by omega))))

/-- At degree greater than four, there is an injective switch walk at phase `1` and radius
`13`, starting at `(0, leftCenter)` and using a distinct coset for each physical centre. -/
theorem exists_two_coset_walk_of_four_lt_totient {n : ℕ} (hn : 4 < n.totient) :
    ∃ (a c : ℕ → ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
      Dense (H : Set ℂ) ∧
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      (2 : ℂ) ∉ H ∧ a 0 = 0 ∧ c 0 = leftCenter ∧ Function.Injective (fun i ↦ (a i, c i)) ∧
      (range a).Infinite ∧
      (∀ i, (c i = leftCenter ∧ a i ∈ H) ∨ (c i = rightCenter ∧ a i - 2 ∈ H)) ∧
      (∀ i, dist 1 (a i) ≤ 13) ∧
      (∀ i, c (i + 1) ≠ c i) ∧
      ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i := by
  let q := Letter.factor n .a
  let v := 2 * (1 - q)
  let w := 2 * (1 - q⁻¹)
  let d := 2 * (1 - q ^ 3)
  obtain ⟨H, h, hdense, hproper, hv, hw, hd, α, β, hcoord, horder⟩ :=
    exists_dense_addSubgroup_with_proper_height_of_totient_gt_four hn
  have hn₄ := hn.trans_le n.totient_le
  have hn₀ : n ≠ 0 := by omega
  have htwo : (2 : ℂ) ∉ H := by
    intro h₂
    have h₄ : (4 : ℂ) ∈ H := by
      rw [show (4 : ℂ) = 2 + 2 by norm_num]
      exact H.add_mem h₂ h₂
    have hsmul : (2 * q.re : ℝ) • (2 : ℂ) ∈ H := by
      have he : (2 * q.re : ℝ) • (2 : ℂ) = 4 - v - w := by
        dsimp only [v, w]
        rw [Complex.real_smul, ← Complex.add_conj, Complex.inv_eq_conj (Letter.norm_factor n .a)]
        ring
      exact he ▸ H.sub_mem (H.sub_mem h₄ hv) hw
    let y : H := ⟨2, h₂⟩
    have hy : y ≠ 0 := by
      intro he
      have he' : (2 : ℂ) = 0 := congrArg (fun z : H ↦ (z : ℂ)) he
      norm_num at he'
    exact ne_irrational_smul_of_ne_zero hdense hproper (x := ⟨_, hsmul⟩) hy
      (irrational_two_mul_re_factor (n := n) (by omega)) rfl
  have hq : q ^ n = 1 := exp_rotationAngle_pow_self hn₀
  have hqinv : q ^ (n - 1) = q⁻¹ := by
    have hq₀ : q ≠ 0 := exp_ne_zero _
    apply mul_right_cancel₀ hq₀
    rw [inv_mul_cancel₀ hq₀, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hq]
  have hshift (u : ℂ) (hu : u ∈ ({v, w, d} : Set ℂ)) :
      u ∈ H ∧ ∃ k : ℕ, k ≤ n ∧ u = 2 * (1 - q ^ k) := by
    rcases (show u = v ∨ u = w ∨ u = d by simpa using hu) with rfl | rfl | rfl
    · exact ⟨hv, 1, by omega, by simp [v]⟩
    · exact ⟨hw, n - 1, Nat.sub_le _ _, by rw [hqinv]⟩
    · exact ⟨hd, 3, by omega, rfl⟩
  have hnorm (u : ℂ) (hu : u ∈ ({v, w, d} : Set ℂ)) : ‖u‖ ≤ 4 := by
    obtain ⟨_, k, _, rfl⟩ := hshift u hu
    have hk : ‖q ^ k‖ = 1 := by rw [norm_pow, Letter.norm_factor, one_pow]
    calc
      ‖2 * (1 - q ^ k)‖ = 2 * ‖1 - q ^ k‖ := by rw [norm_mul]; norm_num
      _ ≤ 2 * (‖(1 : ℂ)‖ + ‖q ^ k‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = 4 := by rw [norm_one, hk]; norm_num
  have hbound : ‖v‖ + ‖w‖ + ‖d‖ ≤ 12 := by
    linarith only [hnorm v (by simp), hnorm w (by simp), hnorm d (by simp)]
  let valid (z : ℂ × ℂ) : Prop :=
    dist 1 z.1 ≤ 13 ∧
      ((z.2 = leftCenter ∧ z.1 ∈ H) ∨ (z.2 = rightCenter ∧ z.1 - 2 ∈ H))
  let R (z t : ℂ × ℂ) : Prop :=
    valid z ∧ valid t ∧ ∃ k : ℕ, q ^ k * (t.1 - z.1) = t.2 - z.2
  let : Std.Symm R := ⟨fun z t ⟨hz, ht, k, hk⟩ ↦
    ⟨ht, hz, k, by rw [← neg_sub t.1 z.1, mul_neg, hk, neg_sub]⟩⟩
  let start (x : ℂ) : ℂ × ℂ := (x, leftCenter)
  let P : Set ℂ := {x | x ∈ H ∧ ReflTransGen R (start 0) (start x)}
  have hleft {x : ℂ} (hx : x ∈ H) (hxnorm : ‖x‖ ≤ 12) : valid (start x) := by
    refine ⟨?_, .inl ⟨rfl, hx⟩⟩
    change dist 1 x ≤ 13
    rw [dist_eq_norm]
    calc
      ‖1 - x‖ ≤ ‖(1 : ℂ)‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 13 := by rw [norm_one]; linarith only [hxnorm]
  have hright {x : ℂ} (hx : x ∈ H) (hxnorm : ‖x‖ ≤ 12) :
      valid (x + 2, rightCenter) := by
    refine ⟨?_, .inr ⟨rfl, by simpa only [add_sub_cancel_right] using hx⟩⟩
    change dist 1 (x + 2) ≤ 13
    rw [dist_eq_norm, show (1 : ℂ) - (x + 2) = -(x + 1) by ring, norm_neg]
    calc
      ‖x + 1‖ ≤ ‖x‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 13 := by rw [norm_one]; linarith only [hxnorm]
  -- A shift by 2(1 - q^k) takes two switches through the right coset.
  have hpath {u x : ℂ} (hu : u ∈ ({v, w, d} : Set ℂ)) (hx : x ∈ H)
      (hxnorm : ‖x‖ ≤ 12) (hy_norm : ‖x + u‖ ≤ 12) :
      ReflTransGen R (start x) (start (x + u)) := by
    obtain ⟨huH, k, hk, hku⟩ := hshift u hu
    have hgo : R (start x) (x + 2, rightCenter) := by
      refine ⟨hleft hx hxnorm, hright hx hxnorm, 0, ?_⟩
      change q ^ 0 * (x + 2 - x) = rightCenter - leftCenter
      simp [leftCenter, rightCenter, ← two_mul]
    have hback : R (x + 2, rightCenter) (start (x + u)) := by
      refine ⟨hright hx hxnorm, hleft (H.add_mem hx huH) hy_norm, n - k, ?_⟩
      change q ^ (n - k) * (x + u - (x + 2)) = leftCenter - rightCenter
      rw [hku, show x + 2 * (1 - q ^ k) - (x + 2) = -2 * q ^ k by ring, mul_left_comm,
        ← pow_add, Nat.sub_add_cancel hk, hq, mul_one]
      norm_num [leftCenter, rightCenter]
    exact (ReflTransGen.single hgo).tail hback
  have hP : {x ∈ P | ‖x‖ ≤ ‖v‖ + ‖w‖ + ‖d‖}.Infinite := by
    refine infinite_of_bounded_steps hcoord horder ⟨H.zero_mem, .refl⟩ ?_
    intro u hu x hxnorm hynorm
    have huH := (hshift u hu).1
    constructor
    · rintro ⟨hxH, hx⟩
      exact ⟨H.add_mem hxH huH, hx.trans (hpath hu hxH (hxnorm.trans hbound) (hynorm.trans hbound))⟩
    · rintro ⟨hyH, hy⟩
      have hxH : x ∈ H := by simpa only [add_sub_cancel_right] using H.sub_mem hyH huH
      exact ⟨hxH, hy.trans (symm (hpath hu hxH (hxnorm.trans hbound) (hynorm.trans hbound)))⟩
  have hreach : {z | ReflTransGen R (start 0) z}.Infinite := by
    have hinj : Function.Injective start := fun _ _ h ↦ congrArg Prod.fst h
    refine (hP.image hinj.injOn).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1.2
  have hfinite (z : ℂ × ℂ) : {t | R z t}.Finite := by
    refine (SwitchWalk.finite_targets hn₀ z).subset ?_
    rintro t ⟨_, ⟨_, hc⟩, hstep⟩
    exact ⟨hc.elim (fun hl ↦ Or.inl hl.1) (fun hr ↦ Or.inr hr.1), hstep⟩
  obtain ⟨z, hz₀, hzinj, hz⟩ := SwitchWalk.exists_injective_walk hfinite hreach
  let a (i : ℕ) := (z i).1
  let c (i : ℕ) := (z i).2
  have hcenter (i : ℕ) : c i ∈ ({leftCenter, rightCenter} : Set ℂ) :=
    (hz i).1.2.elim (fun hl ↦ Or.inl hl.1) (fun hr ↦ Or.inr hr.1)
  refine ⟨a, c, H, h, hdense, hproper, htwo, congrArg Prod.fst hz₀, congrArg Prod.snd hz₀,
    hzinj, ?_, fun i ↦ (hz i).1.2, fun i ↦ (hz i).1.1, ?_, fun i ↦ (hz i).2.2⟩
  · intro ha
    apply infinite_range_of_injective hzinj
    refine (ha.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, hcenter i⟩
  · intro i hc
    obtain ⟨k, hk⟩ := (hz i).2.2
    change q ^ k * (a (i + 1) - a i) = c (i + 1) - c i at hk
    rw [hc, sub_self] at hk
    have ha := sub_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left (pow_ne_zero k (exp_ne_zero _)))
    exact Nat.succ_ne_self i (hzinj (Prod.ext ha hc))

/-- Cyclotomic degree greater than four gives a dense coset walk at radius `13`. -/
theorem hasDenseCosetWalk_thirteen_of_four_lt_totient {n : ℕ} (hn : 4 < n.totient) :
    HasDenseCosetWalk n 13 := by
  classical
  obtain ⟨a, c, H, h, hdense, hproper, _, _, _, _, hinf, hcoset, hactive, _, hstep⟩ :=
    exists_two_coset_walk_of_four_lt_totient hn
  refine ⟨1, a, c, {0, 2}, H, h, hdense, hproper, hinf, ?_, ?_, hactive, hstep⟩
  · intro i
    rcases hcoset i with hl | hr
    · exact ⟨0, by simp, by simpa only [sub_zero] using hl.2⟩
    · exact ⟨2, by simp, hr.2⟩
  · exact fun i ↦ (hcoset i).elim (fun hl ↦ Or.inl hl.1) (fun hr ↦ Or.inr hr.1)

private theorem exists_eq_add_of_coset_cover {A : Finset ℂ} {H : AddSubgroup ℂ} {a : ℕ → ℂ}
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H) :
    ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) := by
  intro i
  obtain ⟨b, hb, hz⟩ := hcoset i
  exact ⟨b, hb, ⟨a i - b, hz⟩, (add_sub_cancel _ _).symm⟩

/-- The rotation order of an infinite dense coset walk is nonzero. -/
theorem HasDenseCosetWalk.order_ne_zero {n : ℕ} {r : ℝ} (h : HasDenseCosetWalk n r) :
    n ≠ 0 := by
  rintro rfl
  obtain ⟨p, a, c, A, H, f, hdense, hproper, hinf, hcoset, hc, hactive, hstep⟩ := h
  have he (i : ℕ) : a i - c i = a 0 - c 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i
      have hk' : a (i + 1) - a i = c (i + 1) - c i := by simpa using hk
      linear_combination ih + hk'
  apply hinf ((((finite_singleton rightCenter).insert leftCenter).image
    (fun z ↦ a 0 - c 0 + z)).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨c i, hc i, (sub_eq_iff_eq_add.1 (he i)).symm⟩

/-- A dense coset walk at any radius requires cyclotomic degree greater than four. -/
theorem HasDenseCosetWalk.four_lt_totient {n : ℕ} {r : ℝ} (h : HasDenseCosetWalk n r) :
    4 < n.totient := by
  have hn := h.order_ne_zero
  obtain ⟨p, a, c, A, H, f, hdense, hproper, hinf, hcoset, hc, hactive, hstep⟩ := h
  have hr : r ∈ infiniteRadii n := mem_infiniteRadii.2
    ((infinite_GG_iff_exists_infinite_switch_walk hn).2 ⟨p, a, c, hinf, hc, hactive, hstep⟩)
  have hn' := infiniteRadii_nonempty_iff.1 ⟨r, hr⟩
  by_contra hφ
  have hnq : n ∈ ({5, 8, 10, 12} : Set ℕ) := by
    simp only [mem_insert_iff, mem_singleton_iff]
    rw [four_lt_totient_iff] at hφ
    omega
  exact (infinite_coset_range_iff_not_finite_cover H a).1
    (infinite_coset_range_of_mem_quartic_orders hnq H f hdense hproper hinf hc hactive hstep)
    ⟨A, exists_eq_add_of_coset_cover hcoset⟩

/-- The orders admitting a dense coset walk at some radius are exactly those of
cyclotomic degree greater than four. -/
theorem exists_hasDenseCosetWalk_iff_four_lt_totient {n : ℕ} :
    (∃ r, HasDenseCosetWalk n r) ↔ 4 < n.totient :=
  ⟨fun ⟨_, h⟩ ↦ h.four_lt_totient, fun hn ↦ ⟨13, hasDenseCosetWalk_thirteen_of_four_lt_totient hn⟩⟩

/-- There is a dense coset walk at some radius precisely at orders `7`, `9`, `11`,
and all orders at least `13`. -/
theorem exists_hasDenseCosetWalk_iff {n : ℕ} :
    (∃ r, HasDenseCosetWalk n r) ↔ n = 7 ∨ n = 9 ∨ n = 11 ∨ 13 ≤ n :=
  exists_hasDenseCosetWalk_iff_four_lt_totient.trans four_lt_totient_iff

/-- A dense coset walk at the critical radius forces that radius to be algebraic. -/
theorem HasDenseCosetWalk.isAlgebraic_criticalRadius {n : ℕ}
    (h : HasDenseCosetWalk n (criticalRadius n)) : IsAlgebraic ℚ (criticalRadius n) := by
  have hn := h.order_ne_zero
  obtain ⟨p, a, c, A, H, f, hdense, hproper, hinf, hcoset, hc, hactive, hstep⟩ := h
  exact isAlgebraic_criticalRadius_of_coset_walk hn A H f hdense hproper hinf
    (exists_eq_add_of_coset_cover hcoset) hc hactive hstep

end TDCSG.CriticalRadius
