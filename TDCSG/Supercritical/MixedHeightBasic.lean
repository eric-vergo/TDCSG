/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.HeightBasic
public import TDCSG.Supercritical.HeightEmbedding
public import TDCSG.Supercritical.HeightAngles

/-!
# Oriented chart switches between disks of different orders

In the chart at `c = ±1` with orientation `v`, the physical point is
`c * (1 - z / v)`. A turn by `v / e` at this centre followed by a change
of chart gives coordinates `(e, 2 * e - z)`. The limited set of possible
orientations is essential to the finiteness argument.
-/

public section

open Set Metric Equiv TDCSG.CriticalRadius
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.Height.Mixed

variable {m n a b k L : ℕ} {p c v e z : ℂ}

/-- The annulus used at both centres. -/
@[expose] def Safe (z : ℂ) : Prop := 0.05 ≤ ‖z‖ ∧ ‖z‖ ≤ 1.98

/-- A pair of legal switches raising the real part of the conjugate height. -/
@[expose] def TwoSwitches (a b k : ℕ) : Prop :=
  ∀ v z : ℂ, v ^ a.lcm b = 1 → Safe z →
    ∃ e f : ℂ, (e / v) ^ a = 1 ∧ Safe (2 * e - z) ∧ (f / e) ^ b = 1 ∧
      Safe (2 * f - (2 * e - z)) ∧ (e ^ k).re < (f ^ k).re

/-- Allow a second pair of switches to make the total height gain positive. -/
@[expose] def TwoOrFourSwitches (a b k : ℕ) : Prop :=
  ∀ v z : ℂ, v ^ a.lcm b = 1 → Safe z →
    ∃ e f : ℂ, (e / v) ^ a = 1 ∧ Safe (2 * e - z) ∧ (f / e) ^ b = 1 ∧
      Safe (2 * f - (2 * e - z)) ∧
      ((e ^ k).re < (f ^ k).re ∨
        ∃ g h : ℂ, (g / f) ^ a = 1 ∧ Safe (2 * g - (2 * f - (2 * e - z))) ∧
          (h / g) ^ b = 1 ∧ Safe (2 * h - (2 * g - (2 * f - (2 * e - z)))) ∧
          (e ^ k).re + (g ^ k).re < (f ^ k).re + (h ^ k).re)

/-- Closure under all switches from one chart to the other within the annulus. -/
@[expose] def Stable (a : ℕ) (A B : Set (ℂ × ℂ)) : Prop :=
  ∀ v z : ℂ, (v, z) ∈ A → ∀ e : ℂ, (e / v) ^ a = 1 →
    Safe (2 * e - z) → (e, 2 * e - z) ∈ B

theorem root_of_switch (ha : a ∣ L) (hv : v ^ L = 1) (he : (e / v) ^ a = 1) :
    e ^ L = 1 := by
  obtain ⟨j, rfl⟩ := ha
  have h : (e / v) ^ (a * j) = 1 := by rw [pow_mul, he, one_pow]
  rwa [div_pow, hv, div_one] at h

/-- Oriented coordinates of orbit points satisfying the chart condition `P`. -/
@[expose] def chart (m n L : ℕ) (r : ℝ) (P : ℂ → Prop) (p c : ℂ) : Set (ℂ × ℂ) :=
  {q | q.1 ^ L = 1 ∧ P q.2 ∧ c * (1 - q.2 / q.1) ∈ orbit m n r r p}

variable {r : ℝ} {P Q : ℂ → Prop}

/-- A finite physical orbit has only finitely many oriented states. -/
theorem finite_chart (hL : 0 < L) (hc : ‖c‖ = 1) (hfin : (orbit m n r r p).Finite) :
    (chart m n L r P p c).Finite := by
  let V := (fun j : ℕ ↦ Letter.factor L .a ^ j) '' Set.Iio L
  have hV : V.Finite := (finite_Iio L).image _
  apply (hV.image2 (fun v x ↦ (v, v * (1 - x / c))) hfin).subset
  rintro ⟨v, z⟩ ⟨hv, -, hx⟩
  let : NeZero L := ⟨hL.ne'⟩
  obtain ⟨j, hj, he⟩ := (isPrimitiveRoot_factor hL.ne').eq_pow_of_pow_eq_one hv
  refine ⟨v, ⟨j, hj, he⟩, c * (1 - z / v), hx, ?_⟩
  have hc₀ := norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp
    ((Complex.norm_eq_one_of_pow_eq_one hv hL.ne').trans_ne one_ne_zero)
  simp [hc₀]; field_simp

/-- A single disk turn realizes the chart switch. The test concerns only
the input norm. The destination may use a different chart condition. -/
theorem chart_switch (ha : 3 ≤ a) (haL : a ∣ L) (hL : 0 < L)
    (hc : ‖c‖ = 1) (hg : diskPerm a c r ∈ GG m n r r)
    (h : (v, z) ∈ chart m n L r P p c) (hd : ‖z‖ ≤ r)
    (he : (e / v) ^ a = 1) (hsafe : Q (2 * e - z)) :
    (e, 2 * e - z) ∈ chart m n L r Q p (-c) := by
  obtain ⟨hv, -, hx⟩ := h
  have heL := root_of_switch haL hv he
  have hv' := Complex.norm_eq_one_of_pow_eq_one hv hL.ne'
  have hv₀ := norm_ne_zero_iff.mp (hv'.trans_ne one_ne_zero)
  have he₀ := norm_ne_zero_iff.mp
    ((Complex.norm_eq_one_of_pow_eq_one heL hL.ne').trans_ne one_ne_zero)
  refine ⟨heL, hsafe, ?_⟩
  let : NeZero a := ⟨by omega⟩
  have hu : (v / e) ^ a = 1 := by rw [← inv_div, inv_pow, he, inv_one]
  obtain ⟨j, _, hj⟩ := (isPrimitiveRoot_factor (by omega : a ≠ 0)).eq_pow_of_pow_eq_one hu
  obtain ⟨g, hg', hgp⟩ := hx
  change g p = c * (1 - z / v) at hgp
  have hm : g p ∈ closedBall c r := mem_closedBall.mpr (by
    rw [dist_eq_norm, hgp, show c * (1 - z / v) - c = -(c * (z / v)) by ring,
      norm_neg, norm_mul, hc, one_mul, norm_div, hv', div_one]
    exact hd)
  refine ⟨diskPerm a c r ^ j * g, mul_mem (pow_mem hg j) hg', ?_⟩
  rw [Perm.mul_apply, Perm.coe_pow,
    show ⇑(diskPerm a c r) = diskRotation a c r from rfl,
    iterate_diskRotation_of_mem hm, iterate_rotation, hgp]
  change c + Letter.factor a .a ^ j * (c * (1 - z / v) - c) =
    -c * (1 - (2 * e - z) / e)
  rw [hj]
  field_simp
  ring

private theorem stable_chart (ha : 7 ≤ a) (haL : a ∣ L) (hL : 0 < L)
    (hc : ‖c‖ = 1) (hg : diskPerm a c 1.98 ∈ GG m n 1.98 1.98) :
    Stable a (chart m n L 1.98 Safe p c) (chart m n L 1.98 Safe p (-c)) :=
  fun _ _ h _ he hs ↦ chart_switch (by omega) haL hL hc hg h h.2.1.2 he hs

private theorem exists_safe (ha : 7 ≤ a) (hz : Safe z) :
    ∃ e : ℂ, e ^ a = 1 ∧ Safe (2 * e - z) := by
  obtain ⟨j, δ, hd, he⟩ := nearest ha z (π / 6)
  have hj := Annulus.norm_factor_pow a j
  have hδ : π / a ≤ π / 7 := by gcongr; exact_mod_cast ha
  obtain ⟨hl, hh⟩ := abs_le.mp hd
  have h₁ := step_bounds hz.1 hz.2 (t := δ) (le_trans (by linarith [Real.pi_pos])
    (le_abs_self _)) (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have h₂ := step_sq (n := a) hj he 0
  simp only [zpow_zero, mul_one, Int.cast_zero, zero_mul, sub_zero] at h₂
  rw [← h₂] at h₁
  refine ⟨Letter.factor a .a ^ j, ?_, (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp h₁.1,
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp h₁.2⟩
  rw [← pow_mul, mul_comm j, pow_mul, (isPrimitiveRoot_factor (by omega : a ≠ 0)).pow_eq_one,
    one_pow]

/-- Any height that can always increase on the starting chart rules out
a finite overlap orbit. Either centre can be chosen as the starting chart. -/
theorem overlap_le_of_escape (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hab : (a = m ∧ b = n) ∨ (a = n ∧ b = m)) (F : ℂ → ℝ)
    (escape : ∀ A B, Stable a A B → Stable b B A →
      ∀ v z : ℂ, (v, z) ∈ A → v ^ a.lcm b = 1 → Safe z →
        ∃ w u : ℂ, (w, u) ∈ A ∧ F z < F u) :
    overlapSuperRadius m n ≤ 1.98 := by
  apply (allInfinite_overlap_iff (admissible_of_seven_le hm hn)).mp
  refine ⟨⟨0, by norm_num [overlap, leftDisk, rightDisk, leftCenter, rightCenter]⟩,
    fun p hp hfin ↦ ?_⟩
  have ha : 7 ≤ a := by omega
  have hb : 7 ≤ b := by omega
  let L := a.lcm b
  have hL : 0 < L := Nat.lcm_pos (by omega) (by omega)
  have hleft : ‖1 + p‖ ≤ 1.98 := by
    simpa [dist_eq_norm, leftCenter, add_comm] using mem_closedBall.mp hp.1
  have hright : ‖1 - p‖ ≤ 1.98 := by
    rw [norm_sub_rev]
    simpa [dist_eq_norm, rightCenter] using mem_closedBall.mp hp.2
  obtain ⟨c, hc, hga, hgb, h₁, h₂⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧
      diskPerm a c 1.98 ∈ GG m n 1.98 1.98 ∧ diskPerm b (-c) 1.98 ∈ GG m n 1.98 1.98 ∧
      ‖1 - p / c‖ ≤ 1.98 ∧ ‖1 - p / (-c)‖ ≤ 1.98 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨-1, by simp, permA_mem_GG _ _ _ _, ?_,
        by simpa [div_neg], by simpa⟩
      rw [neg_neg]
      exact permB_mem_GG _ _ _ _
    · exact ⟨1, by simp, permB_mem_GG _ _ _ _, permA_mem_GG _ _ _ _,
        by simpa, by simpa [div_neg]⟩
  let A := chart m n L 1.98 Safe p c
  let B := chart m n L 1.98 Safe p (-c)
  have hA : Stable a A B := stable_chart ha (Nat.dvd_lcm_left a b) hL hc hga
  have hB : Stable b B A := by
    have h := stable_chart (p := p) hb (Nat.dvd_lcm_right a b) hL
      (by rwa [norm_neg]) hgb
    rwa [neg_neg] at h
  have hfinite : A.Finite := finite_chart hL hc hfin
  have hne : A.Nonempty := by
    have hseed (d : ℂ) (hd : ‖d‖ = 1) (hz : Safe (1 - p / d)) :
        (1, 1 - p / d) ∈ chart m n L 1.98 Safe p d := by
      have hd₀ := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
      exact ⟨one_pow _, hz, 1, one_mem _, by simp; field_simp⟩
    by_cases h : 0.05 ≤ ‖1 - p / c‖
    · exact ⟨_, hseed c hc ⟨h, h₁⟩⟩
    have ht := norm_add_le (1 - p / c) (1 - p / (-c))
    rw [show 1 - p / c + (1 - p / (-c)) = 2 by rw [div_neg]; ring, Complex.norm_two] at ht
    have hs : Safe (1 - p / (-c)) := ⟨by linarith, h₂⟩
    obtain ⟨e, he, he'⟩ := exists_safe hb hs
    exact ⟨_, hB _ _ (hseed (-c) (by rwa [norm_neg]) hs) e (by rwa [div_one]) he'⟩
  obtain ⟨⟨v, z⟩, hz, hmax⟩ := Set.exists_max_image A (fun q ↦ F q.2) hfinite hne
  obtain ⟨w, u, hu, hlt⟩ := escape A B hA hB v z hz hz.1 hz.2.1
  exact hlt.not_ge (hmax (w, u) hu)

/-- A strictly positive conjugate displacement in two or four switches
suffices. Only the values of the additive extension on roots are needed. -/
theorem overlap_le_of_twoOrFourSwitches (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hab : (a = m ∧ b = n) ∨ (a = n ∧ b = m))
    (hk : k.Coprime (a.lcm b)) (h : TwoOrFourSwitches a b k) :
    overlapSuperRadius m n ≤ 1.98 := by
  obtain ⟨F, hF⟩ := exists_extension (Nat.lcm_pos (by omega) (by omega)) hk
  apply overlap_le_of_escape hm hn hab (fun z ↦ (F z).re)
  intro A B hA hB v z hv hvL hz
  obtain ⟨e, f, he, he', hf, hf', hgain⟩ := h v z hvL hz
  have heL := root_of_switch (Nat.dvd_lcm_left a b) hvL he
  have hfL := root_of_switch (Nat.dvd_lcm_right a b) heL hf
  have h₂ := hB _ _ (hA v z hv e he he') f hf hf'
  rcases hgain with hgain | ⟨g, h, hg, hg', hh, hh', hgain⟩
  · refine ⟨_, _, h₂, ?_⟩
    simp only [two_mul, map_sub, map_add, hF e heL, hF f hfL, Complex.sub_re, Complex.add_re]
    linarith
  · have hgL := root_of_switch (Nat.dvd_lcm_left a b) hfL hg
    have hhL := root_of_switch (Nat.dvd_lcm_right a b) hgL hh
    refine ⟨_, _, hB _ _ (hA _ _ h₂ g hg hg') h hh hh', ?_⟩
    simp only [two_mul, map_sub, map_add, hF e heL, hF f hfL, hF g hgL, hF h hhL,
      Complex.sub_re, Complex.add_re]
    linarith

/-- Two legal switches with a strictly positive conjugate displacement suffice. -/
theorem overlap_le_of_twoSwitches (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hab : (a = m ∧ b = n) ∨ (a = n ∧ b = m))
    (hk : k.Coprime (a.lcm b)) (h : TwoSwitches a b k) :
    overlapSuperRadius m n ≤ 1.98 := by
  apply overlap_le_of_twoOrFourSwitches hm hn hab hk
  intro v z hv hz
  obtain ⟨e, f, he, he', hf, hf', hgain⟩ := h v z hv hz
  exact ⟨e, f, he, he', hf, hf', Or.inl hgain⟩

end TDCSG.Supercritical.Height.Mixed

