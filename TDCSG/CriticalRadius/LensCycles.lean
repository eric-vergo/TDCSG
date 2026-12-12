/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TDCSG.CriticalRadius.Nonempty

/-!
# Finite lens cycles at the branching bound

At order seven and orders congruent to four modulo eight from twelve onward, regular
polygons give finite sets of lens turns containing the origin at the branching bound.
-/

@[expose] public section

open Complex Metric Set
open scoped Polynomial Real

namespace TDCSG

local notation "q(" n ")" => exp (-(2 * π * I / ((n : ℕ) : ℂ)))
local notation "g(" n ")" => ‖(2 : ℂ) - q(n)‖
local notation "lens(" r ")" => Set.inter (leftDisk r) (rightDisk r)

private theorem neg_mem_rightDisk_iff {z : ℂ} {r : ℝ} : -z ∈ rightDisk r ↔ z ∈ leftDisk r := by
  simp only [leftDisk, rightDisk, leftCenter, rightCenter, mem_closedBall, dist_eq_norm]
  rw [show -z - 1 = -(z - (-1 : ℂ)) by ring, norm_neg]

private theorem neg_mem_leftDisk_iff {z : ℂ} {r : ℝ} : -z ∈ leftDisk r ↔ z ∈ rightDisk r := by
  simpa only [neg_neg] using (neg_mem_rightDisk_iff (z := -z) (r := r)).symm

private theorem neg_mem_lens {z : ℂ} {r : ℝ} (hz : z ∈ lens(r)) : -z ∈ lens(r) :=
  ⟨neg_mem_leftDisk_iff.2 hz.2, neg_mem_rightDisk_iff.2 hz.1⟩

private theorem rotation_left_neg (n : ℕ) (z : ℂ) :
    rotation n leftCenter (-z) = -rotation n rightCenter z := by
  simp only [rotation, leftCenter, rightCenter]
  ring

private theorem rotation_right_neg (n : ℕ) (z : ℂ) :
    rotation n rightCenter (-z) = -rotation n leftCenter z := by
  simpa only [neg_neg] using congrArg Neg.neg (rotation_left_neg n (-z)).symm

private theorem finite_origin_orbit_of_lens_steps {n : ℕ} (hn : n ≠ 0) {Y : Set ℂ}
    (hYfin : Y.Finite) (hY : Y ⊆ lens(g(n))) (h0 : 0 ∈ Y)
    (hnext : ∀ z ∈ Y,
      rotation n leftCenter z ∈ Y ∪ Neg.neg '' Y ∨ rotation n rightCenter z ∈ Y ∪ Neg.neg '' Y)
    (hprev : ∀ z ∈ Y, ∃ w ∈ Y ∪ Neg.neg '' Y,
      rotation n leftCenter w = z ∨ rotation n rightCenter w = z) :
    (orbit n n g(n) g(n) 0).Finite := by
  let S := Y ∪ Neg.neg '' Y
  have hneg : MapsTo Neg.neg S S := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact .inr ⟨z, hz, rfl⟩
    · exact .inl (by simpa only [neg_neg] using hw)
  refine finite_orbit_of_finite_symmetric_lens_steps hn (hYfin.union (hYfin.image _))
    ?_ hneg ?_ ?_ (Or.inl h0)
  · rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hY hz
    · exact neg_mem_lens (hY hw)
  · rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hnext z hz
    · rcases hnext w hw with ha | hb
      · exact .inr (by rw [rotation_right_neg]; exact hneg ha)
      · exact .inl (by rw [rotation_left_neg]; exact hneg hb)
  · rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hprev z hz
    · obtain ⟨v, hv, ha | hb⟩ := hprev w hw
      · exact ⟨-v, hneg hv, .inr (by rw [rotation_right_neg, ha])⟩
      · exact ⟨-v, hneg hv, .inl (by rw [rotation_left_neg, hb])⟩

private theorem one_le_branching_bound (n : ℕ) : 1 ≤ g(n) := by
  have h := norm_sub_le (2 - q(n)) (-q(n))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_exp_rotationAngle, norm_ofNat] at h
  linarith

private theorem re_le_cos_pi_div_of_pow_eq_neg_one {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : z ^ m = -1) : z.re ≤ Real.cos (π / m) := by
  have hnorm : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one
    (by rw [pow_mul, hz]; norm_num : z ^ (m * 2) = 1) (by omega)
  have he : exp ((arg z : ℂ) * I) = z := by
    simpa only [hnorm, ofReal_one, one_mul] using norm_mul_exp_arg_mul_I z
  have hpow : exp (((m * arg z : ℝ) : ℂ) * I) = -1 := by
    simpa only [ofReal_mul, ofReal_natCast, mul_assoc, exp_nat_mul, he] using hz
  have hcos : Real.cos (m * arg z) = -1 := by
    simpa only [exp_ofReal_mul_I_re, neg_re, one_re] using congrArg re hpow
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have harg : π / (m : ℝ) ≤ |arg z| := by
    by_contra! h
    have hlt : (m : ℝ) * |arg z| < π := by
      simpa only [mul_comm (m : ℝ)] using (lt_div_iff₀ hmR).1 h
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (mul_nonneg hmR.le (abs_nonneg (arg z))) le_rfl hlt
    rw [Real.cos_pi, ← abs_of_nonneg hmR.le, ← abs_mul, Real.cos_abs, hcos] at h
    linarith
  rw [← norm_mul_cos_arg, hnorm, one_mul, ← Real.cos_abs (arg z)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (abs_arg_le_pi z) harg

private theorem norm_real_add_mul_sq (a b : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(a : ℂ) + (b : ℂ) * u‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * u.re := by
  have h := normSq_eq_norm_sq u
  rw [normSq_apply, hu, one_pow] at h
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, zero_add, add_zero]
  linear_combination b ^ 2 * h

private theorem finite_roots_of_unity (m : ℕ) (hm : 0 < m) : {u : ℂ | u ^ m = 1}.Finite := by
  refine (Polynomial.rootSet_finite ((Polynomial.X : ℂ[X]) ^ m - Polynomial.C 1) ℂ).subset ?_
  intro u hu
  rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero hm (1 : ℂ))]
  simpa [sub_eq_zero] using hu

/-- The origin orbit at the branching bound for order seven is finite. -/
theorem finite_origin_orbit_at_norm_two_sub_exp_seven :
    (orbit 7 7 g(7) g(7) 0).Finite := by
  let α : ℝ := π / 7
  let q : ℂ := q(7)
  let H : ℂ := (1 - q) / (1 + q)
  let F (z : ℂ) := -rotation 7 leftCenter z
  let X : Set ℂ := (fun u : ℂ ↦ H * (1 - u)) '' {u : ℂ | u ^ 14 = 1}
  let v : ℂ := -I * exp (-((α : ℂ) * I))
  have hq : q = exp (((-2 * α : ℝ) : ℂ) * I) := by
    dsimp [q, α]
    push_cast
    congr 1
    ring
  have hq7 : q ^ 7 = 1 := exp_rotationAngle_pow_self (by decide)
  have hq14 : (-q) ^ 14 = 1 := by
    rw [neg_pow, show (14 : ℕ) = 7 * 2 by decide, pow_mul q, hq7]
    norm_num
  have hqne : 1 + q ≠ 0 := by
    intro he
    have he' : q = -1 := by linear_combination he
    rw [he'] at hq7
    norm_num at hq7
  have hH : H * (1 + q) = 1 - q := div_mul_cancel₀ _ hqne
  have hF (u : ℂ) : F (H * (1 - u)) = H * (1 - (-q) * u) := by
    change -(-1 + q * (H * (1 - u) - -1)) = _
    linear_combination -hH
  have hXfin : X.Finite := (finite_roots_of_unity 14 (by decide)).image _
  have hX0 : 0 ∈ X := ⟨1, one_pow _, by simp⟩
  have hFX : MapsTo F X X := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨-q * u, ?_, (hF u).symm⟩
    change u ^ 14 = 1 at hu
    change (-q * u) ^ 14 = 1
    rw [mul_pow, hq14, hu, one_mul]
  have hFsurj : SurjOn F X X :=
    ((hXfin.injOn_iff_bijOn_of_mapsTo hFX).1
      (fun _ _ _ _ he ↦ (rotationIsometry 7 leftCenter).injective (neg_injective he))).surjOn
  have hv : v ^ 14 = -1 := by
    dsimp [v]
    rw [mul_pow, ← exp_nat_mul, show ((14 : ℕ) : ℂ) * -(↑α * I) = -(2 * π * I) by
      dsimp [α]; push_cast; ring, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
    rw [neg_pow, show (14 : ℕ) = 2 * 7 by decide, pow_mul (a := I), I_sq]
    norm_num
  have hvmax : v * (-q) = exp (((π / 14 : ℝ) : ℂ) * I) := by
    calc
      _ = I * exp (-((α : ℂ) * I)) * exp (((-2 * α : ℝ) : ℂ) * I) := by
        rw [hq]
        dsimp only [v]
        ring
      _ = _ := by
        nth_rw 1 [← exp_pi_div_two_mul_I]
        rw [← exp_add, ← exp_add]
        congr 1
        dsimp [α]
        push_cast
        ring
  -- The coefficient of the vertex in the normalized distance is a positive multiple
  -- of `v`. Its maximal real part is attained at the vertex `-q`.
  have hs : (Real.sin α : ℂ) * v = (q - 1) / 2 := by
    let e := exp (-((α : ℂ) * I))
    let f := exp ((α : ℂ) * I)
    have hef : f * e = 1 := by
      dsimp only [f, e]
      rw [← exp_add, add_neg_cancel, exp_zero]
    have hee : e * e = q := by
      dsimp only [e]
      rw [← exp_add, hq]
      congr 1
      push_cast
      ring
    have hsin : (Real.sin α : ℂ) = (e - f) * I / 2 := by
      dsimp only [e, f]
      rw [ofReal_sin, eq_div_iff (two_ne_zero' ℂ), mul_comm, two_sin, neg_mul]
    rw [hsin]
    change (e - f) * I / 2 * (-I * e) = _
    calc
      _ = (e * e - f * e) / 2 := by linear_combination -((e - f) * e / 2) * I_sq
      _ = _ := by rw [hee, hef]
  have hparam (u : ℂ) :
      1 + H * (1 - u) = (1 + H) * (1 + (Real.sin α : ℂ) * (v * u)) := by
    rw [← mul_assoc _ v u, hs]
    linear_combination -(u / 2) * hH
  have hXleft : X ⊆ leftDisk g(7) := by
    rintro _ ⟨u, hu, rfl⟩
    change u ^ 14 = 1 at hu
    have hu' : (v * u) ^ 14 = -1 := by rw [mul_pow, hv, hu, mul_one]
    have huv := re_le_cos_pi_div_of_pow_eq_neg_one (by decide) hu'
    have hd : ‖1 + (Real.sin α : ℂ) * (v * u)‖ ≤
        ‖1 + (Real.sin α : ℂ) * (v * (-q))‖ := by
      have hnorm : ‖v * u‖ = 1 := norm_eq_one_of_pow_eq_one
        (by rw [pow_mul, hu']; norm_num : (v * u) ^ (14 * 2) = 1) (by decide)
      have hnorm' : ‖v * (-q)‖ = 1 := hvmax ▸ norm_exp_ofReal_mul_I _
      have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi
        (by dsimp [α]; positivity) (by dsimp [α]; linarith [Real.pi_pos])
      have hle : (v * u).re ≤ (v * (-q)).re := by
        rw [hvmax, exp_ofReal_mul_I_re]
        simpa only [Nat.cast_ofNat] using huv
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
      rw [← ofReal_one, norm_real_add_mul_sq 1 _ hnorm, norm_real_add_mul_sq 1 _ hnorm']
      gcongr
    have he : 1 + H * (1 - (-q)) = 2 - q := by linear_combination hH
    change dist (H * (1 - u)) leftCenter ≤ g(7)
    rw [dist_eq_norm, leftCenter, sub_neg_eq_add, add_comm, ← he, hparam u, hparam (-q),
      norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  have hXlens : X ⊆ lens(g(7)) := by
    intro z hz
    refine ⟨hXleft hz, ?_⟩
    obtain ⟨w, hw, he⟩ := hFsurj hz
    rw [← he]
    change -rotation 7 leftCenter w ∈ rightDisk g(7)
    rw [neg_mem_rightDisk_iff, leftDisk, mem_closedBall, dist_rotation]
    exact hXleft hw
  refine finite_origin_orbit_of_lens_steps (by decide) hXfin hXlens hX0 ?_ ?_
  · intro z hz
    exact .inl (.inr ⟨F z, hFX hz, neg_neg _⟩)
  · intro z hz
    obtain ⟨w, hw, he⟩ := hFsurj hz
    exact ⟨-w, .inr ⟨w, hw, rfl⟩, .inr ((rotation_right_neg 7 w).trans he)⟩

/-- The origin orbit at the branching bound is finite at every order `4 * m` with
`m` odd and at least three. -/
theorem finite_origin_orbit_at_norm_two_sub_exp_four_mul {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (orbit (4 * m) (4 * m) g(4 * m) g(4 * m) 0).Finite := by
  let n : ℕ := 4 * m
  let θ : ℝ := 2 * π / n
  let q : ℂ := q(n)
  let c : ℝ := Real.cos θ
  let h : ℝ := 1 / c - 1
  let A := rotation n leftCenter
  let B := rotation n rightCenter
  let J (z : ℂ) := -B (A z)
  let X : Set ℂ := (fun u : ℂ ↦ (h : ℂ) * (1 - u)) '' {u : ℂ | u ^ m = 1}
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hθ : 2 * θ = π / m := by
    dsimp [θ, n]
    push_cast
    ring
  have hθnonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθle : θ ≤ π / 3 := by
    have hnR : (6 : ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by dsimp [n]; omega)
    calc
      θ ≤ 2 * π / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hnR
      _ = π / 3 := by ring
  have hc₁ : 1 / 2 ≤ c := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hθnonneg (by linarith [Real.pi_pos]) hθle
    rwa [Real.cos_pi_div_three] at this
  have hc₂ : c ≤ 1 := Real.cos_le_one _
  have hc : 0 < c := by linarith
  have hh₁ : 0 ≤ h := sub_nonneg.2 ((le_div_iff₀ hc).2 (by simpa using hc₂))
  have hh₂ : h ≤ 1 := by
    have : 1 / c ≤ 2 := (div_le_iff₀ hc).2 (by linarith)
    dsimp [h]
    linarith
  have hq : q = exp (((-θ : ℝ) : ℂ) * I) := by
    dsimp [q, θ]
    push_cast
    congr 1
    ring
  have hqre : q.re = c := by rw [hq, exp_ofReal_mul_I_re, Real.cos_neg]
  have hqnorm : ‖q‖ = 1 := norm_exp_rotationAngle _
  have hqpow : (q ^ 2) ^ m = -1 := by
    rw [← pow_mul, hq, ← exp_nat_mul]
    have harg : ((2 * m : ℕ) : ℂ) * (↑(-θ) * I) = -(π * I) := by
      have he : (m : ℝ) * (2 * θ) = π := by rw [hθ]; field_simp
      have he' : (m : ℂ) * (2 * (θ : ℂ)) = π := by exact_mod_cast he
      push_cast
      linear_combination -(I : ℂ) * he'
    rw [harg, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  have hqJ : (-(q ^ 2)) ^ m = 1 := by rw [hodd.neg_pow, hqpow, neg_neg]
  have hqrel : 1 + q ^ 2 = 2 * (c : ℂ) * q := by
    let e := exp ((θ : ℂ) * I)
    have he : e * q = 1 := by
      dsimp only [e]
      rw [hq, ofReal_neg, neg_mul, ← exp_add, add_neg_cancel, exp_zero]
    have hcq : 2 * (c : ℂ) = e + q := by
      dsimp only [c, e]
      rw [ofReal_cos, Complex.cos, hq, ofReal_neg, neg_mul]
      ring
    rw [hcq, add_mul, he, sq]
  have hhc : (1 + (h : ℂ)) * c = 1 := by
    have he : (1 + h) * c = 1 := by
      dsimp [h]
      field_simp
      ring
    exact_mod_cast he
  have hJ (u : ℂ) :
      J ((h : ℂ) * (1 - u)) = (h : ℂ) * (1 - (-(q ^ 2)) * u) := by
    change -(1 + q * (-1 + q * ((h : ℂ) * (1 - u) - -1) - 1)) = _
    linear_combination -(1 + (h : ℂ)) * hqrel - 2 * q * hhc
  have hXfin : X.Finite := (finite_roots_of_unity m (by omega)).image _
  have hX0 : 0 ∈ X := ⟨1, one_pow _, by simp⟩
  have hJX : MapsTo J X X := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨-(q ^ 2) * u, ?_, (hJ u).symm⟩
    change u ^ m = 1 at hu
    change (-(q ^ 2) * u) ^ m = 1
    rw [mul_pow, hqJ, hu, one_mul]
  have hJsurj : SurjOn J X X :=
    ((hXfin.injOn_iff_bijOn_of_mapsTo hJX).1 (fun _ _ _ _ he ↦
      (rotationIsometry n leftCenter).injective
        ((rotationIsometry n rightCenter).injective (neg_injective he)))).surjOn
  have hXlens : X ⊆ lens(g(n)) := by
    rintro _ ⟨u, hu, rfl⟩
    change u ^ m = 1 at hu
    have hunorm := norm_eq_one_of_pow_eq_one hu (by omega)
    have hu' : (-u) ^ m = -1 := by rw [hodd.neg_pow, hu]
    have hure : -Real.cos (2 * θ) ≤ u.re := by
      have he := re_le_cos_pi_div_of_pow_eq_neg_one (by omega) hu'
      rw [← hθ, neg_re] at he
      linarith
    constructor
    · change dist ((h : ℂ) * (1 - u)) leftCenter ≤ g(n)
      rw [dist_eq_norm, leftCenter, show (h : ℂ) * (1 - u) - -1 =
        ((1 + h : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * u by push_cast; ring]
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
        norm_real_add_mul_sq _ _ hunorm]
      calc
        _ ≤ (1 + h) ^ 2 + h ^ 2 + 2 * (1 + h) * h * Real.cos (2 * θ) := by
          have hm := mul_le_mul_of_nonneg_left hure (show 0 ≤ 2 * (1 + h) * h by positivity)
          linarith only [hm]
        _ = 5 - 4 * c := by
          rw [Real.cos_two_mul, ← show c = Real.cos θ from rfl]
          dsimp only [h]
          field_simp
          ring
        _ = g(n) ^ 2 := by
          change _ = ‖(2 : ℂ) - q‖ ^ 2
          rw [show (2 : ℂ) - q = ((2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * q by push_cast; ring,
            norm_real_add_mul_sq 2 (-1) hqnorm, hqre]
          ring
    · change dist ((h : ℂ) * (1 - u)) rightCenter ≤ g(n)
      rw [dist_eq_norm, rightCenter, show (h : ℂ) * (1 - u) - 1 =
        ((h - 1 : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * u by push_cast; ring]
      refine (norm_add_le _ _).trans ((le_of_eq ?_).trans (one_le_branching_bound n))
      rw [norm_mul, hunorm, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.2 hh₂), abs_neg, abs_of_nonneg hh₁]
      ring
  let Y := X ∪ A '' X
  have hY : Y ⊆ lens(g(n)) := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hXlens hz
    · refine ⟨?_, ?_⟩
      · change dist (A w) leftCenter ≤ g(n)
        dsimp only [A]
        rw [dist_rotation]
        exact (hXlens hw).1
      · have hB : B (A w) ∈ rightDisk g(n) := by
          simpa only [J, neg_neg] using neg_mem_rightDisk_iff.2 (hXlens (hJX hw)).1
        change dist (rotation n rightCenter (A w)) rightCenter ≤ g(n) at hB
        rwa [dist_rotation] at hB
  change (orbit n n g(n) g(n) 0).Finite
  refine finite_origin_orbit_of_lens_steps hn (hXfin.union (hXfin.image A)) hY (.inl hX0) ?_ ?_
  · rintro z (hz | ⟨w, hw, rfl⟩)
    · exact .inl (.inl (.inr ⟨z, hz, rfl⟩))
    · exact .inr (.inr ⟨J w, .inl (hJX hw), neg_neg _⟩)
  · rintro z (hz | ⟨w, hw, rfl⟩)
    · obtain ⟨w, hw, he⟩ := hJsurj hz
      exact ⟨-A w, .inr ⟨A w, .inr ⟨w, hw, rfl⟩, rfl⟩,
        .inl ((rotation_left_neg n (A w)).trans he)⟩
    · exact ⟨w, .inl (.inl hw), .inl rfl⟩

/-- The branching bound is a strict lower bound for the critical radius at order seven. -/
theorem norm_two_sub_exp_lt_criticalRadius_seven : g(7) < criticalRadius 7 :=
  norm_two_sub_exp_lt_criticalRadius_of_finite_origin_orbit
    (CriticalRadius.infiniteRadii_nonempty_iff.2 (.inr le_rfl))
    finite_origin_orbit_at_norm_two_sub_exp_seven

/-- The branching bound is a strict lower bound for the critical radius at every order
`4 * m` with `m` odd and at least three. -/
theorem norm_two_sub_exp_lt_criticalRadius_four_mul {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    g(4 * m) < criticalRadius (4 * m) :=
  norm_two_sub_exp_lt_criticalRadius_of_finite_origin_orbit
    (CriticalRadius.infiniteRadii_nonempty_iff.2 (.inr (by omega)))
    (finite_origin_orbit_at_norm_two_sub_exp_four_mul hm hodd)

end TDCSG

end
