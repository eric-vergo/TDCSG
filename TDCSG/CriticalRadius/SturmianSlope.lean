/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Sturmian
import TDCSG.CriticalRadius.Five.Cyclotomic
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Rigidity of bounded Sturmian returns

Infinite range forces two translations. Their ratio determines the coding slope.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Set Complex Polynomial Metric

variable {n : ℕ} {a x r : ℝ} {z : ℕ → ℂ} {u v : Bool → ℂ}

private theorem linear_trivial (hn : n ≠ 0) (hu : ∀ b, u b ^ n = 1)
    {s : ℕ → Bool} (hf : Flippable s) (step : ∀ i, z (i + 1) = u (s i) * z i + v (s i))
    (bound : ∀ i, ‖z i‖ ≤ r) (inf : (range z).Infinite) (b : Bool) : u b = 1 := by
  let A := fun b : Bool ↦ fun w : ℂ ↦ u b * w + v b
  have H := hf.commute (A := A) (fun c ↦
    ⟨u c, v c, norm_eq_one_of_pow_eq_one (hu c) hn, fun _ ↦ rfl⟩) z step bound
  have commute (c : Bool) : Function.Commute (A b) (A c) := by
    cases b <;> cases c
    · intro w; rfl
    · exact H
    · exact H.symm
    · intro w; rfl
  by_contra h
  let F := fun w ↦ A b w - w
  have inj : Function.Injective F := by
    intro w y he
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u b - 1) * (w - y) = 0 by
      unfold F A at he
      linear_combination he)).resolve_left (sub_ne_zero.mpr h)
  have inv (i : ℕ) : F (z i) ^ n = F (z 0) ^ n := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : F (z (i + 1)) = u (s i) * F (z i) := by
        change A b (z (i + 1)) - z (i + 1) = _
        rw [show z (i + 1) = A (s i) (z i) from step i, commute (s i) (z i)]
        unfold F A
        ring
      rw [e, mul_pow, hu, one_mul, ih]
  apply (inf.image inj.injOn)
  apply (nthRootsFinset n (F (z 0) ^ n)).finite_toSet.subset
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mpr (inv i)

private theorem zero_drift {w : ℕ → ℂ} {d : ℂ} {R : ℝ}
    (step : ∀ i, w (i + 1) = w i + d) (bound : ∀ i, ‖w i‖ ≤ R) : d = 0 := by
  have h (i : ℕ) : w i - w 0 = i * d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step, Nat.cast_succ]
      linear_combination ih
  by_contra hd
  obtain ⟨i, hi⟩ := exists_nat_gt ((R + R) / ‖d‖)
  have H := (norm_sub_le (w i) (w 0)).trans (add_le_add (bound i) (bound 0))
  rw [h, norm_mul, Complex.norm_natCast] at H
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hd)).mp hi).not_ge H

/-- Infinite range, without any injectivity assumption, forces both affine maps
to be translations and determines the slope from their displacement vectors. -/
theorem rigidity (hn : n ≠ 0) (hu : ∀ b, u b ^ n = 1)
    (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (step : ∀ i, z (i + 1) = u (bit a x i) * z i + v (bit a x i))
    (bound : ∀ i, ‖z i‖ ≤ r) (inf : (range z).Infinite) :
    (∀ b, u b = 1) ∧ v false ≠ v true ∧ (a : ℂ) = v false / (v false - v true) := by
  have h := linear_trivial hn hu (flippable_bit ha hp ho x) step bound inf
  simp only [h, one_mul] at step
  let D := v false - v true
  obtain ⟨y, hy, hy'⟩ := translation_walk hp ho x
  let w := fun i ↦ z i - y i * D
  have eq (i) : w (i + 1) = w i + (v false - a * D) := by
    unfold w
    rw [step, hy']
    cases bit a x i <;> simp [D] <;> ring
  have hw (i) : ‖w i‖ ≤ r + ‖D‖ := by
    apply (norm_sub_le _ _).trans (add_le_add (bound i) _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hy i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hy i).2.le
  have he := sub_eq_zero.mp (zero_drift eq hw)
  have ne : v false ≠ v true := by
    intro e
    simp only [D, e, sub_self, mul_zero] at he
    have hv (b) : v b = 0 := by cases b <;> simp [e, he]
    apply inf
    apply (finite_singleton (z 0)).subset
    rintro _ ⟨i, rfl⟩
    induction i with
    | zero => exact mem_singleton _
    | succ i ih => rwa [step, hv, add_zero]
  exact ⟨h, ne, (eq_div_iff (sub_ne_zero.mpr ne)).mpr he.symm⟩

/-- The coding slope belongs to every field containing both constant terms. -/
theorem slope_mem (hn : n ≠ 0) (hu : ∀ b, u b ^ n = 1)
    (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (step : ∀ i, z (i + 1) = u (bit a x i) * z i + v (bit a x i))
    (bound : ∀ i, ‖z i‖ ≤ r) (inf : (range z).Infinite)
    {K : IntermediateField ℚ ℂ} (hv : ∀ b, v b ∈ K) : (a : ℂ) ∈ K := by
  rw [(rigidity hn hu ha hp ho step bound inf).2.2]
  exact K.div_mem (hv _) (K.sub_mem (hv _) (hv _))

private theorem word_form (hn : n ≠ 0) (w : List Letter) :
    ∃ u v : ℂ, u ^ n = 1 ∧ v ∈ cyclotomicField n ∧ ∀ z, globalWord n w z = u * z + v := by
  induction w with
  | nil => exact ⟨1, 0, one_pow _, zero_mem _, by simp [globalWord]⟩
  | cons l w ih =>
    obtain ⟨u, v, hu, hv, h⟩ := ih
    have hl : l.factor n ^ n = 1 := by
      have h₁ := (isPrimitiveRoot_factor hn).pow_eq_one
      have h₂ := (Complex.isPrimitiveRoot_exp n hn).pow_eq_one
      cases l
      · exact h₁
      · exact h₂
      · exact h₁
      · exact h₂
    have hc : l.center ∈ cyclotomicField n := by
      cases l <;> simp [Letter.center, leftCenter, rightCenter]
    have hm := (CyclotomicSize.of_pow_eq_one hn hl).mem_field
    have hm' := (CyclotomicSize.of_pow_eq_one hn hu).mem_field
    refine ⟨u * l.factor n, u * (l.center - l.factor n * l.center) + v,
      by rw [mul_pow, hu, hl, one_mul], add_mem (mul_mem hm' (sub_mem hc (mul_mem hm hc))) hv,
      fun z ↦ ?_⟩
    rw [globalWord, h, Letter.glob]
    ring

private theorem endpoint {p : ℂ} {w : List Letter} {B : ℝ}
    (hw : WordValid n r w p p) (hb : r + 1 ≤ B) (hp : ‖p‖ ≤ B) :
    ‖globalWord n w p‖ ≤ B := by
  induction w generalizing p with
  | nil => exact hp
  | cons l w ih =>
    rw [WordValid] at hw
    apply ih hw.2.2
    have hc : dist l.center 0 = 1 := by
      cases l <;> simp [Letter.center, leftCenter, rightCenter]
    rw [← dist_zero_right]
    apply (dist_triangle _ l.center _).trans
    rw [Letter.dist_glob, hc]
    exact (add_le_add_left (mem_closedBall.mp hw.1) _).trans hb

/-- Two fixed words with valid intermediate tests and infinitely many endpoints
must be translations, and their coding slope lies in the rotation field. -/
theorem word_slope (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (w : Bool → List Letter) (valid : ∀ i, WordValid n r (w (bit a x i)) (z i) (z i))
    (step : ∀ i, z (i + 1) = applyWord n r (w (bit a x i)) (z i))
    (inf : (range z).Infinite) :
    (a : ℂ) ∈ cyclotomicField n ∧
      ∀ b y, globalWord n (w b) y = y + globalWord n (w b) 0 := by
  choose u v hu hv he using fun b ↦ word_form hn (w b)
  have H (i) : z (i + 1) = globalWord n (w (bit a x i)) (z i) :=
    (step i).trans (IntervalWalk.applyWord_eq_globalWord_of_valid (valid i))
  have bound (i) : ‖z i‖ ≤ max ‖z 0‖ (r + 1) := by
    induction i with
    | zero => exact le_max_left _ _
    | succ i ih =>
      rw [H]
      exact endpoint (valid i) (le_max_right _ _) ih
  have G (i) := (H i).trans (he _ _)
  refine ⟨slope_mem hn hu ha hp ho G bound inf hv, fun b y ↦ ?_⟩
  rw [he, he, (rigidity hn hu ha hp ho G bound inf).1, one_mul, one_mul, zero_add]

/-- Adjoining a fifth root would cost at most two dimensions over a field
already containing its trace. For order prime to five the true cost is four. -/
theorem five_dvd_of_alpha_mem (hn : n ≠ 0)
    (ha : (Suspension.alpha : ℂ) ∈ cyclotomicField n) : 5 ∣ n := by
  by_contra h
  have hc := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h
  let K := cyclotomicField n
  let t : K := ⟨_, ha⟩
  let q := Five.zeta
  have he : algebraMap K ℂ t = q + q ^ 4 := by
    change (Suspension.alpha : ℂ) = _
    rw [Suspension.alpha_eq_sub_one, ofReal_sub, ofReal_one, Five.zeta_add_zeta_pow_four]
  let P : K[X] := X ^ 2 + (C (-t) * X + C 1)
  have hP : P.Monic := monic_X_pow_add degree_linear_lt
  have hd : P.natDegree ≤ 2 := by
    simpa only [P, C_1, one_mul, add_assoc] using
      (natDegree_quadratic_le (a := (1 : K)) (b := -t) (c := 1))
  have hr : aeval q P = 0 := by
    simp only [P, map_add, map_pow, aeval_X, aeval_C, map_mul, map_neg, map_one, he]
    linear_combination -Five.zeta_pow_five
  have hi : IsIntegral K q := ⟨P, hP, hr⟩
  let E := IntermediateField.adjoin K {q}
  have hq : q ∈ E := IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have hw : Letter.factor n .a ∈ K := IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have hw' : Letter.factor n .a ∈ E := E.algebraMap_mem ⟨_, hw⟩
  have h5n := Five.isPrimitiveRoot_zeta.pow_mul_pow_lcm (isPrimitiveRoot_factor hn)
    (by decide) hn
  rw [hc.lcm_eq_mul] at h5n
  have hn' : 5 * n ≠ 0 := by omega
  have le : cyclotomicField (5 * n) ≤ E.restrictScalars ℚ := by
    apply IntermediateField.adjoin_le_iff.mpr
    apply singleton_subset_iff.mpr
    let : NeZero (5 * n) := ⟨hn'⟩
    obtain ⟨j, -, hj⟩ := h5n.eq_pow_of_pow_eq_one (isPrimitiveRoot_factor hn').pow_eq_one
    rw [← hj]
    exact pow_mem (mul_mem (pow_mem hq _) (pow_mem hw' _)) _
  have hdvd : Module.finrank ℚ (cyclotomicField (5 * n)) ∣ Module.finrank ℚ E :=
    IntermediateField.finrank_dvd_of_le_right le
  rw [finrank_cyclotomicField_of_ne_zero hn', Nat.totient_mul hc,
    ← Module.finrank_mul_finrank ℚ K E, IntermediateField.adjoin.finrank hi,
    finrank_cyclotomicField_of_ne_zero hn] at hdvd
  have hpos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hle := Nat.le_of_dvd (Nat.mul_pos hpos (minpoly.natDegree_pos hi)) hdvd
  rw [show Nat.totient 5 = 4 by decide] at hle
  have hdeg := (natDegree_le_of_dvd (minpoly.dvd K q hr) hP.ne_zero).trans hd
  nlinarith

/-- Exact field test. Sufficiency concerns the field alone, without any disk tests. -/
theorem alpha_mem_iff (hn : n ≠ 0) :
    (Suspension.alpha : ℂ) ∈ cyclotomicField n ↔ 5 ∣ n := by
  refine ⟨five_dvd_of_alpha_mem hn, fun hd ↦ ?_⟩
  have hq := (CyclotomicSize.of_pow_eq_one hn
    ((Five.isPrimitiveRoot_zeta.pow_eq_one_iff_dvd n).mpr hd)).mem_field
  rw [Suspension.alpha_eq_sub_one, ofReal_sub, ofReal_one, ← Five.zeta_add_zeta_pow_four]
  exact add_mem hq (pow_mem hq _)

/-- Infinite golden itineraries of two fixed valid words require order divisible by five. -/
theorem five_dvd_of_record (hn : n ≠ 0) (hx : x ∈ Ico (0 : ℝ) 1) (w : Bool → List Letter)
    (valid : ∀ i, WordValid n r (w (Physics.Fibonacci.record x i)) (z i) (z i))
    (step : ∀ i, z (i + 1) = applyWord n r (w (Physics.Fibonacci.record x i)) (z i))
    (inf : (range z).Infinite) : 5 ∣ n := by
  have e : Physics.Fibonacci.record x = bit Suspension.alpha x := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [Physics.Fibonacci.record_eq hx, Physics.Fibonacci.lower, bit, decide_eq_true_eq]
    push_cast
    rfl
  rw [e] at valid step
  exact five_dvd_of_alpha_mem hn (word_slope hn Suspension.alpha_irrational
    Suspension.alpha_mem_Ioo.1 Suspension.alpha_mem_Ioo.2 w valid step inf).1

end TDCSG.CriticalRadius.Sturmian
