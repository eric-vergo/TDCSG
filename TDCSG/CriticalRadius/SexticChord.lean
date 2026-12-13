/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.OrbitSphere
public import TDCSG.CriticalRadius.SliceChord
public import TDCSG.Family.WordCover

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Localization.Module
import TDCSG.CriticalRadius.Attainment
import TDCSG.CriticalRadius.CosetChord
import TDCSG.CriticalRadius.FrameChord
import TDCSG.CriticalRadius.FrameTileConverse
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.SplitChordAlgebraicity

/-!
# Algebraic chords and split chords at sextic orders

If the rotation field has degree six, either the square of the critical radius
belongs to the rotation field or every larger radius admits an algebraic chord.
If the critical radius is transcendental, the chord radii are exactly the radii
strictly above it. Each larger radius then also admits a split chord with one word
per translation. The possible total lengths with a fixed cover bound tend to zero
at the critical radius.

A tile and a fourth small shift give four independent integer directions when the
tile is nondegenerate. In a six-dimensional rotation field, their span meets an
irrational scalar multiple of itself. A degenerate tile already provides the
required collinear shifts directly.
-/

public section

open Complex Set
open TDCSG.Family

namespace TDCSG.CriticalRadius

private theorem frameShift_mem_cyclotomicField {n : ℕ} (hn : n ≠ 0) {s : ℝ}
    {p v : ℂ} (hv : FrameShift n s p v) : v ∈ cyclotomicField n := by
  obtain ⟨u, b, hf, hg⟩ := hv
  have hu : u ≠ 0 := by
    have h := hf.pow_fst_eq_one hn
    exact fun he ↦ by simp [he, hn] at h
  have huv : u * v ∈ cyclotomicField n := by
    simpa only [Prod.snd, add_sub_cancel_left] using
      sub_mem hg.mem_cyclotomicField_snd hf.mem_cyclotomicField_snd
  simpa only [← mul_assoc, inv_mul_cancel₀ hu, one_mul] using
    mul_mem (inv_mem hf.mem_cyclotomicField_fst) huv

private theorem irrational_of_forall_nsmul_ne_zsmul {α : ℝ} {x : ℂ}
    (hne : ∀ k : ℕ, 0 < k → ∀ j : ℤ, k • (α • x) ≠ j • x) :
    Irrational α := by
  by_contra hα
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hα
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast q.num_div_den.symm
  apply hne q.den q.den_pos q.num
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, hq, hq']
  rw [mul_comm (q.den : ℝ), div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]

private theorem FrameTile.exists_irrational_smul_of_determinant_eq_zero {n : ℕ}
    {s : ℝ} {p v w d : ℂ} (ht : FrameTile n s p v w d) (hdet : determinant v w = 0) :
    ∃ (x : ℂ) (α : ℝ), x ∈ ({v, w} : Set ℂ) ∧ x ≠ 0 ∧ Irrational α ∧ d = α • x := by
  obtain ⟨a, b, -, -, hd⟩ := ht.exists_smul_add_smul
  by_cases hv : v = 0
  · have hd' : d = b • w := by simpa only [hv, smul_zero, zero_add] using hd
    refine ⟨w, b, by simp, ?_, ?_, hd'⟩
    · intro hw
      exact ht.nat_smul_ne 1 one_pos 0 0 (by simp [hd', hw])
    · apply irrational_of_forall_nsmul_ne_zsmul (x := w)
      intro k hk j
      simpa only [hd', zero_zsmul, zero_add] using ht.nat_smul_ne k hk 0 j
  · have hI : determinant v (I * v) ≠ 0 := by
      rw [determinant_I_mul]
      exact mul_ne_zero (by norm_num) (fun he ↦ hv (normSq_eq_zero.1 he))
    let u := determinant w (I * v) / determinant v (I * v)
    have hw : w = u • v := by
      simpa only [u, hdet, zero_div, zero_smul, add_zero] using
        (eq_smul_add_smul_of_determinant_ne_zero (z := w) hI)
    have hd' : d = (a + b * u) • v := by
      calc
        d = a • v + b • w := hd
        _ = (a + b * u) • v := by rw [hw, smul_smul, add_smul]
    refine ⟨v, a + b * u, by simp, hv, ?_, hd'⟩
    apply irrational_of_forall_nsmul_ne_zsmul (x := v)
    intro k hk j
    simpa only [hd', zero_zsmul, add_zero] using ht.nat_smul_ne k hk j 0

private theorem eq_zero_of_zsmul_mem_of_not_nsmul_mem {H : AddSubgroup ℂ} {x : ℂ}
    (hx : ∀ m : ℕ, 0 < m → m • x ∉ H) {j : ℤ} (hj : j • x ∈ H) :
    j = 0 := by
  obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
  · by_contra hm
    exact hx m (Nat.pos_of_ne_zero (by exact_mod_cast hm)) (by simpa using hj)
  · by_contra hm
    exact hx m (Nat.pos_of_ne_zero (by exact_mod_cast (neg_ne_zero.1 hm))) (by simpa using hj)

private theorem eq_zero_of_frameTile_zsmul_add_zsmul {n : ℕ} {s : ℝ} {p v w d : ℂ}
    (ht : FrameTile n s p v w d) (hdet : determinant v w ≠ 0) {i j k : ℤ}
    (hzero : i • v + j • w + k • d = 0) : i = 0 ∧ j = 0 ∧ k = 0 := by
  have hk : k = 0 := by
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · by_contra hm
      refine ht.nat_smul_ne m (Nat.pos_of_ne_zero (by exact_mod_cast hm)) (-i) (-j) ?_
      rw [neg_zsmul, neg_zsmul, ← neg_add]
      exact eq_neg_of_add_eq_zero_right (by simpa only [natCast_zsmul] using hzero)
    · by_contra hm
      refine ht.nat_smul_ne m
        (Nat.pos_of_ne_zero (by exact_mod_cast (neg_ne_zero.1 hm))) i j ?_
      have he : i • v + j • w - m • d = 0 := by
        simpa only [neg_zsmul, natCast_zsmul, sub_eq_add_neg] using hzero
      exact (sub_eq_zero.1 he).symm
  subst k
  simp only [zero_zsmul, add_zero] at hzero
  have ⟨hi, hj⟩ := determinant_smul_add_smul v w i j
  simp only [Int.cast_smul_eq_zsmul, hzero, determinant, zero_re, zero_im, zero_mul, mul_zero,
    sub_self] at hi hj
  exact ⟨by exact_mod_cast (mul_eq_zero.1 hi.symm).resolve_right hdet,
    by exact_mod_cast (mul_eq_zero.1 hj.symm).resolve_right hdet, rfl⟩

private theorem exists_smul_mem_of_int_rank_four {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] (hK : Module.finrank ℚ K = 6) {H : AddSubgroup ℂ}
    (f : ℤ × ℤ × ℤ × ℤ →+ H) (hf : Function.Injective f)
    (hfK : ∀ u, (f u : ℂ) ∈ K) {α : ℝ} (hαK : (α : ℂ) ∈ K) :
    ∃ x : H, x ≠ 0 ∧ α • (x : ℂ) ∈ H := by
  let L := ℤ × ℤ × ℤ × ℤ
  let g : L × L →+ K :=
    { toFun u := ⟨(f u.1 : ℂ) + (α : ℂ) * (f u.2 : ℂ),
        add_mem (hfK _) (mul_mem hαK (hfK _))⟩
      map_zero' := by ext; simp
      map_add' u v := by
        apply Subtype.ext
        change (f (u.1 + v.1) : ℂ) + (α : ℂ) * (f (u.2 + v.2) : ℂ) =
          ((f u.1 : ℂ) + (α : ℂ) * (f u.2 : ℂ)) +
            ((f v.1 : ℂ) + (α : ℂ) * (f v.2 : ℂ))
        simp only [map_add, AddSubgroup.coe_add, mul_add]
        abel }
  by_contra h
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun u hu ↦ ?_
    have hz : (f u.1 : ℂ) + (α : ℂ) * (f u.2 : ℂ) = 0 :=
      congrArg (fun z : K ↦ (z : ℂ)) hu
    have hb : f u.2 = 0 := by
      by_contra hb
      apply h ⟨f u.2, hb, ?_⟩
      rw [Complex.real_smul, ← neg_eq_iff_add_eq_zero.2 hz]
      exact H.neg_mem (f u.1).2
    have ha : f u.1 = 0 := by
      apply Subtype.ext
      simpa only [hb, ZeroMemClass.coe_zero, mul_zero, add_zero] using hz
    exact Prod.ext (hf (ha.trans (map_zero f).symm)) (hf (hb.trans (map_zero f).symm))
  let b := Module.Free.chooseBasis ℤ (L × L)
  have hb := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' g.toIntLinearMap (LinearMap.ker_eq_bot_of_injective hg))
  have hdim : Module.finrank ℤ (L × L) = 8 := by
    simp only [L, Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]
  have hle := hb.fintype_card_le_finrank
  simp only [← Module.finrank_eq_card_chooseBasisIndex, hdim, hK] at hle
  omega

private theorem exists_irrational_smul_mem_of_frameTile {n : ℕ} (hn : n.totient = 6)
    {s : ℝ} {p v w d e : ℂ} (ht : FrameTile n s p v w d) (he : FrameShift n s p e)
    {H : AddSubgroup ℂ} (hvH : v ∈ H) (hwH : w ∈ H) (hdH : d ∈ H)
    (heH : ∀ m : ℕ, 0 < m → m • e ∉ H) :
    ∃ (x : ℂ) (α : ℝ), x ≠ 0 ∧ Irrational α ∧
      x ∈ AddSubgroup.closure (range ![v, w, d, e]) ∧
      α • x ∈ AddSubgroup.closure (range ![v, w, d, e]) := by
  let G := AddSubgroup.closure (range ![v, w, d, e])
  have hvG : v ∈ G := AddSubgroup.subset_closure ⟨0, rfl⟩
  have hwG : w ∈ G := AddSubgroup.subset_closure ⟨1, rfl⟩
  have hdG : d ∈ G := AddSubgroup.subset_closure ⟨2, rfl⟩
  have heG : e ∈ G := AddSubgroup.subset_closure ⟨3, rfl⟩
  by_cases hdet : determinant v w = 0
  · obtain ⟨x, α, hx, hx₀, hα, hd⟩ := ht.exists_irrational_smul_of_determinant_eq_zero hdet
    refine ⟨x, α, hx₀, hα, ?_, hd ▸ hdG⟩
    rcases hx with (rfl | rfl)
    · exact hvG
    · exact hwG
  -- An integer relation first vanishes modulo the subgroup containing the tile.
  let L := ℤ × ℤ × ℤ × ℤ
  let f : L →+ G :=
    { toFun u := ⟨u.1 • v + u.2.1 • w + u.2.2.1 • d + u.2.2.2 • e,
        add_mem (add_mem (add_mem (G.zsmul_mem hvG _) (G.zsmul_mem hwG _)) (G.zsmul_mem hdG _))
          (G.zsmul_mem heG _)⟩
      map_zero' := by ext; simp [L]
      map_add' u z := by
        apply Subtype.ext
        change (u.1 + z.1) • v + (u.2.1 + z.2.1) • w + (u.2.2.1 + z.2.2.1) • d +
          (u.2.2.2 + z.2.2.2) • e =
            (u.1 • v + u.2.1 • w + u.2.2.1 • d + u.2.2.2 • e) +
              (z.1 • v + z.2.1 • w + z.2.2.1 • d + z.2.2.2 • e)
        simp only [add_zsmul]
        abel }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨i, j, k, l⟩ hzero
    have hz : i • v + j • w + k • d + l • e = 0 := congrArg (fun z : G ↦ (z : ℂ)) hzero
    have hlH : l • e ∈ H := by
      rw [← neg_eq_iff_add_eq_zero.2 hz]
      exact H.neg_mem (H.add_mem (H.add_mem (H.zsmul_mem hvH _) (H.zsmul_mem hwH _))
        (H.zsmul_mem hdH _))
    have hl := eq_zero_of_zsmul_mem_of_not_nsmul_mem heH hlH
    subst l
    simp only [zero_zsmul, add_zero] at hz
    obtain ⟨rfl, rfl, rfl⟩ := eq_zero_of_frameTile_zsmul_add_zsmul ht hdet hz
    rfl
  have hn₀ : n ≠ 0 := by
    rintro rfl
    simp at hn
  let K := cyclotomicField n
  have hfK (u : L) : (f u : ℂ) ∈ K :=
    add_mem (add_mem (add_mem (K.zsmul_mem (frameShift_mem_cyclotomicField hn₀ ht.shift_v) _)
      (K.zsmul_mem (frameShift_mem_cyclotomicField hn₀ ht.shift_w) _))
      (K.zsmul_mem (frameShift_mem_cyclotomicField hn₀ ht.shift_d) _))
      (K.zsmul_mem (frameShift_mem_cyclotomicField hn₀ he) _)
  let q := Letter.factor n .a
  let α := 2 * q.re
  have hα : Irrational α := irrational_two_mul_re_factor (by simp [hn])
  have hαK : (α : ℂ) ∈ K := by
    have hq : q ∈ K := IntermediateField.subset_adjoin _ _ (mem_singleton _)
    change ((2 * q.re : ℝ) : ℂ) ∈ K
    rw [← Complex.add_conj, ← Complex.inv_eq_conj (Letter.norm_factor n .a)]
    exact add_mem hq (inv_mem hq)
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    (isAlgebraic_of_pow_eq_one hn₀ (exp_rotationAngle_pow_self hn₀)).isIntegral
  have hK := (finrank_cyclotomicField_of_ne_zero hn₀).trans hn
  obtain ⟨x, hx, hαx⟩ := exists_smul_mem_of_int_rank_four hK f hf hfK hαK
  exact ⟨x, α, fun h ↦ hx (Subtype.ext h), hα, x.2, hαx⟩

private theorem exists_small_collinear_frameShifts_of_totient_eq_six {n : ℕ}
    (hn : n.totient = 6) (hinf : (infiniteRadii n).Nonempty)
    (hb : criticalRadius n ∉ boundedCosetRadii n) {r : ℝ} (hr : criticalRadius n < r) :
    ∃ (p : ℂ) (v : Fin 4 → ℂ) (x : ℂ) (α : ℝ), (∀ i, FrameShift n (criticalRadius n) p (v i)) ∧
      (∀ i, ‖v i‖ < (r - criticalRadius n) / 16) ∧ x ≠ 0 ∧ Irrational α ∧
      x ∈ AddSubgroup.closure (range v) ∧ α • x ∈ AddSubgroup.closure (range v) := by
  obtain ⟨p, hp⟩ := exists_infinite_orbit_criticalRadius hinf
  let ε := (r - criticalRadius n) / 40
  have hε : 0 < ε := div_pos (sub_pos.mpr hr) (by norm_num)
  have hmargin : ε + ε < (r - criticalRadius n) / 16 := by dsimp [ε]; linarith
  have hsmallε : ε < (r - criticalRadius n) / 16 :=
    (le_add_of_nonneg_right hε.le).trans_lt hmargin
  obtain ⟨v, w, d, ht, hv, hw, H, h, hproper, hvH, hwH, hdH⟩ :=
    exists_frameTile_with_proper_height_of_infinite_orbit (order_ne_zero_of_nonempty hinf) hp hε
  obtain ⟨e, he, he', heH⟩ :=
    exists_small_frameShift_not_torsion_mod_of_not_mem_boundedCosetRadii hinf hb hp hproper hε
  obtain ⟨a, b, ha, hb', hd⟩ := ht.exists_smul_add_smul
  have hd' : ‖d‖ ≤ ‖v‖ + ‖w‖ := calc
    ‖d‖ ≤ ‖a • v‖ + ‖b • w‖ := hd ▸ norm_add_le _ _
    _ ≤ ‖v‖ + ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb'.1]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha.2)
        (mul_le_of_le_one_left (norm_nonneg _) hb'.2)
  obtain ⟨x, α, hx, hα, hxG, hαG⟩ :=
    exists_irrational_smul_mem_of_frameTile hn ht he hvH hwH hdH heH
  refine ⟨p, ![v, w, d, e], x, α, ?_, ?_, hx, hα, hxG, hαG⟩
  · intro i
    fin_cases i
    · exact ht.shift_v
    · exact ht.shift_w
    · exact ht.shift_d
    · exact he
  · intro i
    fin_cases i
    · exact hv.trans hsmallε
    · exact hw.trans hsmallε
    · exact hd'.trans_lt ((add_lt_add hv hw).trans hmargin)
    · exact he'.trans hsmallε

/-- If the rotation field has degree six, the square of the critical radius lies
in that field or every strictly larger radius admits an algebraic chord. -/
theorem sq_mem_cyclotomicField_or_forall_hasAlgebraicChord_of_totient_eq_six {n : ℕ}
    (hn : n.totient = 6) :
    (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n ∨
      ∀ r : ℝ, criticalRadius n < r → HasAlgebraicChord n r := by
  by_cases hinf : (infiniteRadii n).Nonempty
  · have hn₀ := order_ne_zero_of_nonempty hinf
    by_cases hb : criticalRadius n ∈ boundedCosetRadii n
    · rcases sq_mem_cyclotomicField_or_hasAlgebraicChord_of_mem_boundedCosetRadii hn₀ hb with h | h
      · exact .inl h
      · exact .inr fun _ hr ↦ (h.hasAlgebraicSliceWalk.mono hr.le).hasAlgebraicChord
    · refine .inr fun r hr ↦ ?_
      obtain ⟨p, v, x, α, hv, hsmall, hx, hα, hxG, hαG⟩ :=
        exists_small_collinear_frameShifts_of_totient_eq_six hn hinf hb hr
      exact hasAlgebraicChord_of_small_frameShifts hn₀ hr hv hsmall hx hα hxG hαG
  · exact .inl (by simp [criticalRadius_eq_zero_of_not_nonempty hinf])

/-- In the absence of an attained bounded coset certificate at a sextic order, every
supercritical radius admits a positive split chord with one word per translation. -/
theorem exists_hasSplitChord_of_totient_eq_six_of_not_mem_boundedCosetRadii {n : ℕ}
    (hn : n.totient = 6) (hinf : (infiniteRadii n).Nonempty)
    (hb : criticalRadius n ∉ boundedCosetRadii n) {r : ℝ} (hr : criticalRadius n < r) :
    ∃ ε > 0, HasSplitChord n r 1 ε := by
  obtain ⟨p, v, x, α, hv, hsmall, hx, hα, hxG, hαG⟩ :=
    exists_small_collinear_frameShifts_of_totient_eq_six hn hinf hb hr
  exact exists_hasSplitChord_of_small_frameShifts hr hv hsmall hx hα hxG hαG

private theorem totient_eq_six_of_mem_sextic_orders {n : ℕ}
    (hn : n ∈ ({7, 9, 14, 18} : Finset ℕ)) : n.totient = 6 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide

/-- At a sextic order with transcendental critical radius, each larger radius admits a
positive split chord with one word per translation. Every fixed cover bound and positive
length are excluded throughout a neighborhood of the critical radius. -/
theorem hasSplitChord_forall_gt_and_width_tends_to_zero_of_totient_eq_six {n : ℕ}
    (hn : n.totient = 6) (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    (∀ r : ℝ, criticalRadius n < r → ∃ ε > 0, HasSplitChord n r 1 ε) ∧
      ∀ (M : ℕ) (ε : ℝ), 0 < ε →
        ∃ s > criticalRadius n, ∀ r ≤ s, ¬ HasSplitChord n r M ε := by
  have hinf : (infiniteRadii n).Nonempty := by
    by_contra h
    exact hR (isAlgebraic_criticalRadius_of_not_nonempty h)
  have hb : criticalRadius n ∉ boundedCosetRadii n :=
    fun h ↦ hR (isAlgebraic_criticalRadius_of_mem_boundedCosetRadii h)
  exact ⟨fun _ ↦ exists_hasSplitChord_of_totient_eq_six_of_not_mem_boundedCosetRadii hn hinf hb,
    fun M _ ↦ exists_not_hasSplitChord_of_not_isAlgebraic_criticalRadius hR M⟩

/-- The square of the critical radius lies in the rotation field or every strictly
larger radius admits an algebraic chord at orders `7`, `9`, `14`, and `18`. -/
theorem sq_mem_cyclotomicField_or_forall_hasAlgebraicChord_of_mem_sextic_orders {n : ℕ}
    (hn : n ∈ ({7, 9, 14, 18} : Finset ℕ)) :
    (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n ∨
      ∀ r : ℝ, criticalRadius n < r → HasAlgebraicChord n r :=
  sq_mem_cyclotomicField_or_forall_hasAlgebraicChord_of_totient_eq_six
    (totient_eq_six_of_mem_sextic_orders hn)

/-- At a sextic order with transcendental critical radius, algebraic chords
exist exactly above the critical radius. -/
theorem hasAlgebraicChord_iff_lt_of_totient_eq_six_of_not_isAlgebraic_criticalRadius {n : ℕ}
    (hn : n.totient = 6) (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) {r : ℝ} :
    HasAlgebraicChord n r ↔ criticalRadius n < r := by
  refine ⟨fun hc ↦ lt_of_le_of_ne (criticalRadius_le hc.hasAlgebraicSliceWalk.infinite_GG) ?_, ?_⟩
  · rintro rfl
    exact hR hc.hasAlgebraicSliceWalk.isAlgebraic_criticalRadius
  · rcases sq_mem_cyclotomicField_or_forall_hasAlgebraicChord_of_totient_eq_six hn with hs | hc
    · exfalso
      apply hR
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      apply (isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).1
      change IsAlgebraic ℚ (((criticalRadius n) ^ 2 : ℝ) : ℂ)
      rw [Complex.ofReal_pow]
      exact isAlgebraic_of_mem_cyclotomicField hs
    · exact hc _

/-- At orders `7`, `9`, `14`, and `18` with transcendental critical radius,
algebraic chords exist exactly above the critical radius. -/
theorem hasAlgebraicChord_iff_lt_of_mem_sextic_orders_of_not_isAlgebraic_criticalRadius {n : ℕ}
    (hn : n ∈ ({7, 9, 14, 18} : Finset ℕ))
    (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) {r : ℝ} :
    HasAlgebraicChord n r ↔ criticalRadius n < r :=
  hasAlgebraicChord_iff_lt_of_totient_eq_six_of_not_isAlgebraic_criticalRadius
    (totient_eq_six_of_mem_sextic_orders hn) hR

end TDCSG.CriticalRadius
