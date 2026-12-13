/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameTile
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Small frame tiles from infinite orbits

An infinite orbit has arbitrarily small nonzero frame shifts. The shifts are algebraic integers.
For two fixed nonparallel shifts, a common denominator makes the coordinates of every integral
shift integral over `ℤ`. A sufficiently small nonzero shift therefore cannot have two rational
coordinates. This gives arbitrarily small tiles and identifies the critical radius with the
infimum of their certified radii. The coefficient of the small shift gives an integer height
on a subgroup containing the tile shifts.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

/-- The translation coefficient of each reachable frame is integral over the integers. -/
theorem ReachableFrame.isIntegral_snd {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hn : n ≠ 0) : IsIntegral ℤ f.2 := by
  have hu : IsIntegral ℤ (Letter.factor n .a) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (exp_rotationAngle_pow_self hn ▸ isIntegral_one)
  induction hf with
  | one => exact isIntegral_zero
  | @step u b c _ hc _ ih =>
    have hc' : IsIntegral ℤ c := by
      rcases hc with rfl | rfl
      · exact (isIntegral_one (R := ℤ) (B := ℂ)).neg
      · exact isIntegral_one
    exact hc'.add (hu.mul (ih.sub hc'))

private theorem isIntegral_I : IsIntegral ℤ I :=
  IsIntegral.of_pow (n := 2) (by norm_num) (I_sq ▸ (isIntegral_one (R := ℤ) (B := ℂ)).neg)

private theorem isIntegral_conj {z : ℂ} (hz : IsIntegral ℤ z) : IsIntegral ℤ (conj z) :=
  hz.map (conjAe.restrictScalars ℤ)

/-- Every frame shift is integral over the integers. -/
theorem FrameShift.isIntegral {n : ℕ} {r : ℝ} {p v : ℂ} (hv : FrameShift n r p v)
    (hn : n ≠ 0) : IsIntegral ℤ v := by
  obtain ⟨u, b, hf, hg⟩ := hv
  have hu := hf.pow_fst_eq_one hn
  have hui : IsIntegral ℤ u := IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (hu ▸ isIntegral_one)
  have hnorm := norm_eq_one_of_pow_eq_one hu hn
  have hprod : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hnorm]
    norm_num
  have hb : IsIntegral ℤ (u * v) := by
    simpa only [Prod.snd, add_sub_cancel_left] using
      (hg.isIntegral_snd hn).sub (hf.isIntegral_snd hn)
  simpa only [← mul_assoc, hprod, one_mul] using (isIntegral_conj hui).mul hb

/-- An infinite orbit has arbitrarily short nonzero frame shifts. -/
theorem exists_nonzero_frameShift_norm_lt {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hp : (orbit n n r r p).Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℂ, FrameShift n r p v ∧ v ≠ 0 ∧ ‖v‖ < ε := by
  classical
  have hp' : p ∈ diskUnion r r := by
    by_contra h
    apply hp
    refine (finite_singleton p).subset ?_
    rintro z ⟨g, hg, rfl⟩
    exact mem_singleton_iff.2 (apply_eq_of_notMem_diskUnion hg h)
  have hsub : orbit n n r r p ⊆ diskUnion r r := by
    rintro _ ⟨g, hg, rfl⟩
    exact apply_mem_diskUnion hg hp'
  have hcompact : IsCompact (diskUnion r r) :=
    (isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.1 hcompact.totallyBounded (ε / 2)
    (by positivity)
  have hinf : (reachableFrames n r p).Infinite := by
    intro hfin
    apply hp
    rw [← image_reachableFrames_eq_orbit hn]
    exact hfin.image _
  let : Infinite (reachableFrames n r p) := hinf.to_subtype
  have hnear (f : reachableFrames n r p) :
      ∃ c ∈ T, f.1.1 * p + f.1.2 ∈ ball c (ε / 2) := by
    have hf : ReachableFrame n r p f.1 := f.2
    obtain ⟨c, hc, hd⟩ := mem_iUnion₂.1 (hcover (hsub hf.eval_mem_orbit))
    exact ⟨c, hc, hd⟩
  choose c hc hdist using hnear
  let U : Set ℂ := nthRootsFinset n (1 : ℂ)
  let classify (f : reachableFrames n r p) := (f.1.1, c f)
  have hmaps : MapsTo classify univ (U ×ˢ T) := by
    intro f _
    have hf : ReachableFrame n r p f.1 := f.2
    exact ⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (hf.pow_fst_eq_one hn), hc f⟩
  obtain ⟨f, _, g, _, hne, heq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    hmaps ((Finset.finite_toSet _).prod hT)
  change (f.1.1, c f) = (g.1.1, c g) at heq
  obtain ⟨huf, hcf⟩ := Prod.mk.inj heq
  have hf : ReachableFrame n r p f.1 := f.2
  have hg : ReachableFrame n r p (f.1.1, g.1.2) := by
    have hg' : ReachableFrame n r p g.1 := g.2
    rw [huf]
    exact hg'
  have hnorm := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have hfu : f.1.1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let v := (g.1.2 - f.1.2) / f.1.1
  refine ⟨v, ⟨f.1.1, f.1.2, by simpa only [Prod.eta] using hf, ?_⟩, ?_, ?_⟩
  · have he : f.1.2 + f.1.1 * v = g.1.2 := by
      dsimp only [v]
      rw [mul_div_cancel₀ _ hfu]
      abel
    rwa [he]
  · intro hv
    have he : g.1.2 = f.1.2 := sub_eq_zero.1 ((div_eq_zero_iff.1 hv).resolve_right hfu)
    exact hne (Subtype.ext (Prod.ext huf he.symm))
  · have htri := dist_triangle (g.1.1 * p + g.1.2) (c g) (f.1.1 * p + f.1.2)
    rw [dist_eq_norm, ← huf, add_sub_add_left_eq_sub, dist_comm (c g), ← hcf] at htri
    change ‖(g.1.2 - f.1.2) / f.1.1‖ < ε
    rw [norm_div, hnorm, div_one]
    have hdg := mem_ball.1 (hdist g)
    rw [← huf, ← hcf] at hdg
    linarith only [htri, mem_ball.1 (hdist f), hdg]

/-- Twice the determinant of two complex vectors in the standard real coordinates. -/
noncomputable def determinant (v w : ℂ) : ℝ := 2 * (v.re * w.im - v.im * w.re)

/-- The doubled determinant of two complex algebraic integers is an algebraic integer. -/
theorem isIntegral_determinant {v w : ℂ} (hv : IsIntegral ℤ v) (hw : IsIntegral ℤ w) :
    IsIntegral ℤ (determinant v w) := by
  have he : (determinant v w : ℂ) = I * (v * conj w - conj v * w) := by
    apply Complex.ext <;> simp [determinant, mul_re, mul_im]
    ring
  apply (isIntegral_algHom_iff ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) ofReal_injective).1
  change IsIntegral ℤ (determinant v w : ℂ)
  rw [he]
  exact isIntegral_I.mul ((hv.mul (isIntegral_conj hw)).sub ((isIntegral_conj hv).mul hw))

/-- Determinant ratios give the real coordinates of a vector in a nonparallel pair. -/
theorem eq_smul_add_smul_of_determinant_ne_zero {v w z : ℂ}
    (h : determinant v w ≠ 0) :
    z = (determinant z w / determinant v w) • v + (determinant v z / determinant v w) • w := by
  apply Complex.ext <;> simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul] <;>
    field_simp <;> unfold determinant <;> ring

/-- Pairing a real linear combination with either side extracts the other side's coefficient. -/
theorem determinant_smul_add_smul (v w : ℂ) (a b : ℝ) :
    determinant (a • v + b • w) w = a * determinant v w ∧
      determinant v (a • v + b • w) = b * determinant v w := by
  constructor <;> simp only [determinant, smul_re, smul_im, add_re, add_im] <;> ring

private theorem determinant_zsmul_add_zsmul (v w : ℂ) (i j : ℤ) :
    determinant (i • v + j • w) w = (i : ℝ) * determinant v w ∧
      determinant v (i • v + j • w) = (j : ℝ) * determinant v w := by
  simpa only [Int.cast_smul_eq_zsmul] using determinant_smul_add_smul v w i j

/-- Pairing a vector with its quarter-turn gives twice its squared norm. -/
theorem determinant_I_mul (v : ℂ) : determinant v (I * v) = 2 * normSq v := by
  simp [determinant, mul_re, mul_im, normSq_apply]

/-- Two nonparallel vectors and a displacement of infinite order modulo their integer span
generate a subgroup with a proper displacement coefficient. The kernel is the integer span
of the two vectors, and the displacement has coefficient one. -/
theorem exists_addSubgroup_with_proper_height_and_kernel {v w d : ℂ}
    (hdet : determinant v w ≠ 0)
    (hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w) :
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ) (hd : d ∈ H),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      v ∈ H ∧ w ∈ H ∧ h ⟨d, hd⟩ = 1 ∧
      ∀ z : H, h z = 0 ↔ ∃ i j : ℤ, (z : ℂ) = i • v + j • w := by
  let f : (ℤ × ℤ) × ℤ →+ ℂ :=
    { toFun := fun x ↦ x.1.1 • v + x.1.2 • w + x.2 • d
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
        abel }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨i, j⟩, k⟩ hzero
    change i • v + j • w + k • d = 0 at hzero
    have hk : k = 0 := by
      obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
      · by_contra hm
        refine hne m (Nat.pos_of_ne_zero (by rintro rfl; exact hm rfl)) (-i) (-j) ?_
        rw [neg_zsmul, neg_zsmul, ← neg_add]
        exact eq_neg_of_add_eq_zero_right (by simpa only [natCast_zsmul] using hzero)
      · by_contra hm
        refine hne m (Nat.pos_of_ne_zero (by rintro rfl; exact hm rfl)) i j ?_
        have he : i • v + j • w - m • d = 0 := by
          simpa only [neg_zsmul, natCast_zsmul, sub_eq_add_neg] using hzero
        exact (sub_eq_zero.mp he).symm
    subst k
    simp only [zero_zsmul, add_zero] at hzero
    obtain ⟨hi, hj⟩ := determinant_zsmul_add_zsmul v w i j
    rw [hzero] at hi hj
    have hi' : (i : ℝ) = 0 :=
      (mul_eq_zero.mp (by simpa [determinant] using hi.symm)).resolve_right hdet
    have hj' : (j : ℝ) = 0 :=
      (mul_eq_zero.mp (by simpa [determinant] using hj.symm)).resolve_right hdet
    have hi0 : i = 0 := by exact_mod_cast hi'
    have hj0 : j = 0 := by exact_mod_cast hj'
    subst i j
    rfl
  let e := AddMonoidHom.ofInjective hf
  let h : f.range →+ ℤ := (AddMonoidHom.snd (ℤ × ℤ) ℤ).comp e.symm.toAddMonoidHom
  let hd : d ∈ f.range := ⟨((0, 0), 1), by simp [f]⟩
  have he_coe (x : (ℤ × ℤ) × ℤ) : (e x : ℂ) = f x := rfl
  have he_height (x : (ℤ × ℤ) × ℤ) : h (e x) = x.2 := by simp [h]
  have hd_height : h ⟨d, hd⟩ = 1 := by
    have heq : (⟨d, hd⟩ : f.range) = e ((0, 0), 1) := Subtype.ext (by simp [he_coe, f])
    rw [heq, he_height]
  have hker (z : f.range) : h z = 0 ↔ ∃ i j : ℤ, (z : ℂ) = i • v + j • w := by
    obtain ⟨⟨⟨i, j⟩, k⟩, rfl⟩ := e.surjective z
    rw [he_height, he_coe]
    constructor
    · rintro rfl
      exact ⟨i, j, by simp [f]⟩
    · rintro ⟨a, b, hab⟩
      have heq : f ((i, j), k) = f ((a, b), 0) := by simpa [f] using hab
      exact congrArg Prod.snd (hf heq)
  refine ⟨f.range, h, hd, ?_, ⟨((1, 0), 0), by simp [f]⟩,
    ⟨((0, 1), 0), by simp [f]⟩, hd_height, hker⟩
  intro B R
  let coordinateBound (z : ℂ) :=
    max |determinant z w / determinant v w| |determinant v z / determinant v w|
  have hc : Continuous coordinateBound := by unfold coordinateBound determinant; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (R + (B : ℝ) * ‖d‖)).bddAbove_image
    hc.continuousOn
  have hIcc {i : ℤ} (hi : |(i : ℝ)| ≤ C) : i ∈ Icc (-⌈C⌉) ⌈C⌉ := by
    apply abs_le.mp
    exact (Int.cast_le (R := ℝ)).mp (by rw [Int.cast_abs]; exact hi.trans (Int.le_ceil C))
  apply Set.Finite.of_preimage (f := e) _ e.surjective
  refine (((finite_Icc (-⌈C⌉) ⌈C⌉).prod (finite_Icc (-⌈C⌉) ⌈C⌉)).prod
    (finite_Icc (-B) B)).subset ?_
  rintro ⟨⟨i, j⟩, k⟩ ⟨hk, hnorm⟩
  change ‖i • v + j • w + k • d‖ ≤ R at hnorm
  have hk' : |k| ≤ B := by simpa [h] using hk
  have hball : i • v + j • w ∈ closedBall (0 : ℂ) (R + (B : ℝ) * ‖d‖) := by
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖i • v + j • w‖ = ‖i • v + j • w + k • d - k • d‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖i • v + j • w + k • d‖ + ‖k • d‖ := norm_sub_le _ _
      _ ≤ R + (B : ℝ) * ‖d‖ := by
        rw [norm_zsmul ℝ, Real.norm_eq_abs, ← Int.cast_abs]
        exact add_le_add hnorm
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hk') (norm_nonneg _))
  have hcoord : coordinateBound (i • v + j • w) ≤ C := hC ⟨_, hball, rfl⟩
  obtain ⟨hi, hj⟩ := determinant_zsmul_add_zsmul v w i j
  simp only [coordinateBound, hi, hj, mul_div_cancel_right₀ _ hdet, max_le_iff] at hcoord
  exact ⟨⟨hIcc hcoord.1, hIcc hcoord.2⟩, abs_le.mp hk'⟩

/-- Two nonparallel vectors and a displacement of infinite order modulo their integer span
generate a subgroup whose bounded subsets of bounded displacement coefficient are finite. -/
theorem exists_addSubgroup_with_proper_height {v w d : ℂ}
    (hdet : determinant v w ≠ 0)
    (hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w) :
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      v ∈ H ∧ w ∈ H ∧ d ∈ H := by
  obtain ⟨H, h, hd, hproper, hv, hw, -, -⟩ :=
    exists_addSubgroup_with_proper_height_and_kernel hdet hne
  exact ⟨H, h, hproper, hv, hw, hd⟩

private theorem eq_zero_of_integral_of_small_of_nat_mul_eq_int {x : ℝ} (hx : IsIntegral ℤ x)
    (hsmall : |x| < 1) {k : ℕ} (hk : 0 < k) {i : ℤ} (he : (k : ℝ) * x = i) : x = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hrat : x ∈ range (Rat.cast : ℚ → ℝ) := by
    refine ⟨(i : ℚ) / (k : ℚ), ?_⟩
    push_cast
    apply (div_eq_iff hk').2
    simpa only [mul_comm] using he.symm
  obtain ⟨j, rfl⟩ := hx.mem_range_ratCast_iff.1 hrat
  rw [← Int.cast_abs, ← Int.cast_one] at hsmall
  exact_mod_cast Int.abs_lt_one_iff.1 (Int.cast_lt.1 hsmall)

/-- For two nonparallel algebraic integers, sufficiently small nonzero algebraic integers
have both real coordinates of absolute value less than one and have infinite order modulo
the integer span of the pair. -/
theorem exists_integral_displacement_bound {v w : ℂ}
    (hv : IsIntegral ℤ v) (hw : IsIntegral ℤ w) (hdet : determinant v w ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℂ, IsIntegral ℤ d → d ≠ 0 → ‖d‖ < δ →
      ∃ a b : ℝ, |a| < 1 ∧ |b| < 1 ∧ d = a • v + b • w ∧ (determinant v d = 0 → b = 0) ∧
        ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w := by
  let D := determinant v w
  let a (z : ℂ) := determinant z w / D
  let b (z : ℂ) := determinant v z / D
  obtain ⟨m, hm, hmint⟩ := (isIntegral_determinant hv hw).isAlgebraic.inv.exists_integral_multiple
  have ha : Continuous a := by unfold a determinant; fun_prop
  have hb : Continuous b := by unfold b determinant; fun_prop
  let V : Set ℂ := {z | |a z| < 1 ∧ |b z| < 1 ∧ |(m : ℝ) * a z| < 1 ∧ |(m : ℝ) * b z| < 1}
  have hV : IsOpen V := (isOpen_lt ha.abs continuous_const).inter
    ((isOpen_lt hb.abs continuous_const).inter
      ((isOpen_lt (continuous_const.mul ha).abs continuous_const).inter
        (isOpen_lt (continuous_const.mul hb).abs continuous_const)))
  have hVzero : (0 : ℂ) ∈ V := by simp [V, a, b, determinant]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 hVzero
  refine ⟨δ, hδ, fun d hd hdne hdlt ↦ ?_⟩
  have hdV : d ∈ V := hball (by simpa using hdlt)
  obtain ⟨ha', hb', hma', hmb'⟩ := hdV
  have hrep : d = a d • v + b d • w := eq_smul_add_smul_of_determinant_ne_zero hdet
  refine ⟨a d, b d, ha', hb', hrep, ?_, ?_⟩
  · intro h
    simp [b, h]
  intro k hk i j he
  have hi : (k : ℝ) * determinant d w = (i : ℝ) * D := by
    have h := congrArg (fun z ↦ determinant z w) he
    simp only [D, determinant, nsmul_eq_mul, zsmul_eq_mul, mul_re, mul_im, add_re, add_im,
      natCast_re, natCast_im, intCast_re, intCast_im, zero_mul, sub_zero] at h ⊢
    linear_combination h
  have hj : (k : ℝ) * determinant v d = (j : ℝ) * D := by
    have h := congrArg (determinant v) he
    simp only [D, determinant, nsmul_eq_mul, zsmul_eq_mul, mul_re, mul_im, add_re, add_im,
      natCast_re, natCast_im, intCast_re, intCast_im, zero_mul, sub_zero] at h ⊢
    linear_combination h
  have hz {x : ℝ} {l : ℤ} (hx : IsIntegral ℤ x) (hlt : |(m : ℝ) * (x / D)| < 1)
      (hkl : (k : ℝ) * x = (l : ℝ) * D) : x / D = 0 := by
    have hi : IsIntegral ℤ ((m : ℝ) * (x / D)) := by
      convert hmint.mul hx using 1
      simp only [zsmul_eq_mul, div_eq_mul_inv]
      ring
    have hkl' : (k : ℝ) * ((m : ℝ) * (x / D)) = ((m * l : ℤ) : ℝ) := by
      have hne : D ≠ 0 := hdet
      push_cast
      rw [← mul_assoc, mul_comm (k : ℝ), mul_assoc, ← mul_div_assoc, hkl,
        mul_div_cancel_right₀ _ hne]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hzero := eq_zero_of_integral_of_small_of_nat_mul_eq_int hi hlt hk hkl'
    exact (mul_eq_zero.1 hzero).resolve_left hm'
  have hda : a d = 0 := hz (isIntegral_determinant hd hw) hma' hi
  have hdb : b d = 0 := hz (isIntegral_determinant hv hd) hmb' hj
  exact hdne (by simpa only [hda, hdb, zero_smul, add_zero] using hrep)

private theorem exists_small_displacement {n : ℕ} {r : ℝ} {p v w : ℂ}
    (hn : n ≠ 0) {J : AddSubgroup ℂ}
    (hsmall : ∀ ε > 0, ∃ v ∈ J, FrameShift n r p v ∧ v ≠ 0 ∧ ‖v‖ < ε)
    (hv : IsIntegral ℤ v) (hw : IsIntegral ℤ w) (hdet : determinant v w ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℂ) (a b : ℝ), d ∈ J ∧ FrameShift n r p d ∧ ‖d‖ < ε ∧ |a| < 1 ∧ |b| < 1 ∧
      d = a • v + b • w ∧ (determinant v d = 0 → b = 0) ∧
      ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w := by
  obtain ⟨δ, hδ, hbound⟩ := exists_integral_displacement_bound hv hw hdet
  obtain ⟨d, hdJ, hd, hdne, hdlt⟩ := hsmall _ (lt_min hδ hε)
  obtain ⟨a, b, hab⟩ := hbound d (hd.isIntegral hn) hdne (hdlt.trans_le (min_le_left _ _))
  exact ⟨d, a, b, hdJ, hd, hdlt.trans_le (min_le_right _ _), hab⟩

private theorem FrameShift.exists_abs_smul {n : ℕ} {r : ℝ} {p v : ℂ}
    (hv : FrameShift n r p v) (a : ℝ) :
    ∃ u : ℂ, FrameShift n r p u ∧ ‖u‖ = ‖v‖ ∧ a • v = |a| • u ∧
      ∀ i : ℤ, ∃ j : ℤ, i • u = j • v := by
  by_cases ha : 0 ≤ a
  · exact ⟨v, hv, rfl, by rw [abs_of_nonneg ha], fun i ↦ ⟨i, rfl⟩⟩
  · exact ⟨-v, hv.neg, norm_neg _, by simp [abs_of_neg (lt_of_not_ge ha)],
      fun i ↦ ⟨-i, by simp⟩⟩

private theorem exists_frameTile_of_abs_coords {n : ℕ} {r : ℝ} {p v w d : ℂ} {a b ε : ℝ}
    (hv : FrameShift n r p v) (hw : FrameShift n r p w) (hd : FrameShift n r p d)
    (hvlt : ‖v‖ < ε) (hwlt : ‖w‖ < ε) (ha : |a| < 1) (hb : |b| < 1)
    (he : d = a • v + b • w) (hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w)
    {H : AddSubgroup ℂ} (hvH : v ∈ H) (hwH : w ∈ H) :
    ∃ u v' : ℂ, FrameTile n r p u v' d ∧ ‖u‖ < ε ∧ ‖v'‖ < ε ∧ u ∈ H ∧ v' ∈ H := by
  obtain ⟨u, hu, hunorm, heu, hui⟩ := hv.exists_abs_smul a
  obtain ⟨v', hv', hv'norm, hev, hv'i⟩ := hw.exists_abs_smul b
  refine ⟨u, v', ⟨hu, hv', hd, ?_, ?_⟩, hunorm ▸ hvlt, hv'norm ▸ hwlt, ?_, ?_⟩
  · exact ⟨|a|, |b|, ⟨abs_nonneg _, ha.le⟩, ⟨abs_nonneg _, hb.le⟩, by rwa [← heu, ← hev]⟩
  · intro k hk i j h
    obtain ⟨i', hi'⟩ := hui i
    obtain ⟨j', hj'⟩ := hv'i j
    rw [hi', hj'] at h
    exact hne k hk i' j' h
  · obtain ⟨i, hi⟩ := hui 1
    rw [one_zsmul] at hi
    rw [hi]
    exact H.zsmul_mem hvH i
  · obtain ⟨j, hj⟩ := hv'i 1
    rw [one_zsmul] at hj
    rw [hj]
    exact H.zsmul_mem hwH j

/-- Arbitrarily short nonzero frame shifts in a prescribed subgroup give arbitrarily short
tiles in that subgroup. Their three shifts also share a subgroup with a proper height. -/
theorem exists_frameTile_of_small_frameShift_mem {n : ℕ} {r : ℝ} {p : ℂ} {J : AddSubgroup ℂ}
    (hn : n ≠ 0) (hsmall : ∀ ε > 0, ∃ v ∈ J, FrameShift n r p v ∧ v ≠ 0 ∧ ‖v‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v w d : ℂ, FrameTile n r p v w d ∧ ‖v‖ < ε ∧ ‖w‖ < ε ∧ v ∈ J ∧ w ∈ J ∧ d ∈ J ∧
      ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        v ∈ H ∧ w ∈ H ∧ d ∈ H := by
  obtain ⟨v, hvJ, hv, hvne, hvlt⟩ := hsmall _ hε
  by_cases h : ∃ w ∈ J, FrameShift n r p w ∧ ‖w‖ < ε ∧ determinant v w ≠ 0
  · obtain ⟨w, hwJ, hw, hwlt, hdet⟩ := h
    obtain ⟨d, a, b, hdJ, hd, _, ha, hb, he, _, hne⟩ :=
      exists_small_displacement hn hsmall (hv.isIntegral hn) (hw.isIntegral hn) hdet hε
    obtain ⟨H, height, hproper, hvH, hwH, hdH⟩ := exists_addSubgroup_with_proper_height hdet hne
    obtain ⟨v', w', ht, hv', hw', hv'H, hw'H⟩ :=
      exists_frameTile_of_abs_coords (H := J ⊓ H) hv hw hd hvlt hwlt ha hb he hne
        ⟨hvJ, hvH⟩ ⟨hwJ, hwH⟩
    exact ⟨v', w', d, ht, hv', hw', hv'H.1, hw'H.1, hdJ, H, height, hproper,
      hv'H.2, hw'H.2, hdH⟩
  · -- Every sufficiently small shift is collinear with `v`. Use `I * v` to compute
    -- coordinates, then replace this auxiliary side by zero.
    have hw : IsIntegral ℤ (I * v) := isIntegral_I.mul (hv.isIntegral hn)
    have hdet : determinant v (I * v) ≠ 0 := by
      rw [determinant_I_mul]
      exact mul_ne_zero (by norm_num) (fun h ↦ hvne (normSq_eq_zero.1 h))
    obtain ⟨d, a, b, hdJ, hd, hdlt, ha, _, he, hb, hne⟩ :=
      exists_small_displacement hn hsmall (hv.isIntegral hn) hw hdet hε
    have hb' : b = 0 := hb (not_ne_iff.1 (fun hdet' ↦ h ⟨d, hdJ, hd, hdlt, hdet'⟩))
    obtain ⟨H, height, hproper, hvH, _, hdH⟩ := exists_addSubgroup_with_proper_height hdet hne
    obtain ⟨v', w', ht, hv', hw', hv'H, hw'H⟩ :=
      exists_frameTile_of_abs_coords (H := J ⊓ H) hv (FrameShift.zero n r p) hd
        hvlt (by simpa using hε) ha (by norm_num : |(0 : ℝ)| < 1)
        (by simpa only [hb', zero_smul, add_zero] using he)
        (fun k hk i j ↦ by simpa only [zsmul_zero, zero_zsmul, add_zero] using hne k hk i 0)
        ⟨hvJ, hvH⟩ (J ⊓ H).zero_mem
    exact ⟨v', w', d, ht, hv', hw', hv'H.1, hw'H.1, hdJ, H, height, hproper,
      hv'H.2, hw'H.2, hdH⟩

/-- An infinite orbit admits arbitrarily short frame tiles whose shifts belong to a subgroup
with finitely many elements of bounded norm and bounded integer height. -/
theorem exists_frameTile_with_proper_height_of_infinite_orbit {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hp : (orbit n n r r p).Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ v w d : ℂ, FrameTile n r p v w d ∧ ‖v‖ < ε ∧ ‖w‖ < ε ∧
      ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        v ∈ H ∧ w ∈ H ∧ d ∈ H := by
  have hsmall : ∀ δ > 0, ∃ v ∈ (⊤ : AddSubgroup ℂ), FrameShift n r p v ∧ v ≠ 0 ∧ ‖v‖ < δ := by
    intro δ hδ
    obtain ⟨v, hv⟩ := exists_nonzero_frameShift_norm_lt hn hp hδ
    exact ⟨v, AddSubgroup.mem_top _, hv⟩
  obtain ⟨v, w, d, ht, hv, hw, -, -, -, hH⟩ := exists_frameTile_of_small_frameShift_mem hn hsmall hε
  exact ⟨v, w, d, ht, hv, hw, hH⟩

/-- An infinite orbit admits a frame tile with arbitrarily short sides. -/
theorem exists_frameTile_of_infinite_orbit {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0)
    (hp : (orbit n n r r p).Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ v w d : ℂ, FrameTile n r p v w d ∧ ‖v‖ < ε ∧ ‖w‖ < ε := by
  obtain ⟨v, w, d, ht, hv, hw, _⟩ := exists_frameTile_with_proper_height_of_infinite_orbit hn hp hε
  exact ⟨v, w, d, ht, hv, hw⟩

/-- A seed has an infinite orbit exactly when it admits arbitrarily small frame tiles. -/
theorem infinite_orbit_iff_exists_small_frameTile {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0) :
    (orbit n n r r p).Infinite ↔
      ∀ ε > 0, ∃ v w d : ℂ, FrameTile n r p v w d ∧ ‖v‖ < ε ∧ ‖w‖ < ε := by
  refine ⟨fun hp _ hε ↦ exists_frameTile_of_infinite_orbit hn hp hε, fun h hp ↦ ?_⟩
  obtain ⟨ε, hε, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hp
  obtain ⟨v, w, d, ht, hv, hw⟩ := h (ε / 4) (by positivity)
  have hinf := ht.infinite_orbit hn (r := r + ε) (by linarith)
  exact hinf (finite_of_encard_le_coe (hN p (mem_ball_self hε) (r + ε) le_rfl))

/-- Enlarging the disks preserves a frame shift. -/
theorem FrameShift.mono {n : ℕ} {r s : ℝ} {p v : ℂ} (h : FrameShift n r p v)
    (hrs : r ≤ s) : FrameShift n s p v := by
  obtain ⟨u, b, hf, hg⟩ := h
  exact ⟨u, b, hf.mono hrs, hg.mono hrs⟩

/-- Enlarging the disks preserves a frame tile. -/
theorem FrameTile.mono {n : ℕ} {r s : ℝ} {p v w d : ℂ} (h : FrameTile n r p v w d)
    (hrs : r ≤ s) : FrameTile n s p v w d where
  shift_v := h.shift_v.mono hrs
  shift_w := h.shift_w.mono hrs
  shift_d := h.shift_d.mono hrs
  exists_smul_add_smul := h.exists_smul_add_smul
  nat_smul_ne := h.nat_smul_ne

/-- Certified radii approach the critical radius from above. -/
theorem exists_mem_tileRadii_lt {n : ℕ} (hn : (infiniteRadii n).Nonempty) {R : ℝ}
    (hR : criticalRadius n < R) : ∃ s ∈ tileRadii n, s < R := by
  obtain ⟨p, hp⟩ := exists_infinite_orbit_criticalRadius hn
  obtain ⟨v, w, d, ht, hv, hw⟩ := exists_frameTile_of_infinite_orbit
    (order_ne_zero_of_nonempty hn) hp (ε := (R - criticalRadius n) / 8) (by linarith)
  obtain ⟨s, hs, hsR⟩ := exists_rat_btwn (show criticalRadius n < (R + criticalRadius n) / 2 by
    linarith)
  refine ⟨(s : ℝ) + 2 * (‖v‖ + ‖w‖), ?_, by linarith⟩
  exact ⟨s, p, v, w, d, isAlgebraic_ratCast ℚ s, ht.mono hs.le, rfl⟩

/-- The critical radius is the infimum of the radii certified by tiles at algebraic radii. -/
theorem criticalRadius_eq_sInf_tileRadii {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    criticalRadius n = sInf (tileRadii n) := by
  have hnonempty : (tileRadii n).Nonempty := by
    obtain ⟨s, hs, _⟩ := exists_mem_tileRadii_lt hn (lt_add_one (criticalRadius n))
    exact ⟨s, hs⟩
  exact (csInf_eq_of_forall_ge_of_forall_gt_exists_lt hnonempty
    (fun _ ↦ criticalRadius_le_of_mem_tileRadii (order_ne_zero_of_nonempty hn))
    (fun _ ↦ exists_mem_tileRadii_lt hn)).symm

end TDCSG.CriticalRadius

end
