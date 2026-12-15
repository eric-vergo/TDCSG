/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SigmoidPolesMotion

/-!
# Right rotations of individual points and antipodal pairs

A common left angular sweep allows a right rotation of a single coordinate,
except that a centered antipodal pair initially rotates in opposite directions.
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TDCSG.Smoothing.SigmoidPoles

variable {ι : Type*} {K : Set (ι → ℂ)} {s R h r : ℝ} {n : ℕ} {z : ι → ℂ}

local notation "G" => logisticTurns (· ^ 2) s n R h

/-- At the centered threshold, antipodal points have constant total right turn. -/
theorem antipodal_sum (s h : ℝ) (n : ℕ) {w : ℂ} (hw : ‖w‖ ^ 2 + 1 = R ^ 2) :
    logisticTurns (· ^ 2) s n R h ‖w - 1‖ +
      logisticTurns (· ^ 2) s n R h ‖-w - 1‖ = s / n := by
  have he : (‖-w - 1‖ ^ 2 - R ^ 2) / h = -((‖w - 1‖ ^ 2 - R ^ 2) / h) := by
    rw [← neg_div]
    congr 1
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub, normSq_sub, normSq_neg,
      normSq_one, normSq_eq_norm_sq w, map_one, mul_one, mul_one, neg_re]
    linarith
  rw [logisticTurns, logisticTurns, he, Real.exp_neg, div_mul_eq_div_div,
    div_mul_eq_div_div]
  have hp := Real.exp_pos ((‖w - 1‖ ^ 2 - R ^ 2) / h)
  field_simp
  ring

private theorem right_eq_weight (w : ℂ) (hr : ‖w‖ = r) (s R h t : ℝ) (n : ℕ) :
    logisticTurns (· ^ 2) s n R h ‖exp (t * I) * w - 1‖ =
      s / n * weight ((r ^ 2 + 1 - R ^ 2) / h) (2 * r / h) w.arg t := by
  have he : (exp (t * I) * w).re = r * Real.cos (t + w.arg) := by
    have hm : exp (t * I) * w = r * exp (((t + w.arg : ℝ) : ℂ) * I) := by
      rw [ofReal_add, add_mul, exp_add, ← hr]
      linear_combination exp (t * I) * (norm_mul_exp_arg_mul_I w).symm
    rw [hm, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have ha : (‖exp (t * I) * w - 1‖ ^ 2 - R ^ 2) / h =
      (r ^ 2 + 1 - R ^ 2) / h - 2 * r / h * Real.cos (t + w.arg) := by
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_one, normSq_eq_norm_sq, norm_mul,
      norm_exp_ofReal_mul_I, one_mul, hr, map_one, mul_one, he]
    ring
  rw [logisticTurns, ha, weight, div_mul_eq_div_div]
  ring

private theorem isolated (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    {S : Finset ι} (hr : 0 < r) (hz : ∀ i ∈ S, ‖z i‖ = r)
    {i : ι} (hi : i ∈ S) (hd : ∀ j ∈ S, j ≠ i → z j ≠ z i)
    (ho : r ^ 2 + 1 ≠ R ^ 2 ∨ ∀ j ∈ S, j ≠ i → z j ≠ -z i)
    {a : ι → ℝ} {x b : ℝ}
    (ha : ∀ᶠ t : ℝ in 𝓝 x, ∑ j ∈ S, a j * G ‖exp (t * I) * z j - 1‖ = b) : a i = 0 := by
  let θ (j : ι) := (z j).arg
  have hp (j) (hj : j ∈ S) : (r : ℂ) * exp (θ j * I) = z j := by
    rw [← hz j hj]
    exact norm_mul_exp_arg_mul_I _
  have hB : 2 * r / h ≠ 0 := div_ne_zero (by positivity) hh
  have hrel : ∀ᶠ t in 𝓝 x, ∑ j ∈ S, a j * (s / n) *
      weight ((r ^ 2 + 1 - R ^ 2) / h) (2 * r / h) (θ j) t = b := by
    filter_upwards [ha] with t ht
    rw [← ht]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [right_eq_weight _ (hz j hj), mul_assoc]
  have h₀ : a i * (s / n) = 0 := by
    refine coeff_eq_zero θ (fun j ↦ a j * (s / n)) S hB hrel hi ?_ ?_
    · intro j hj hne he
      exact hd j hj hne (by rw [← hp j hj, ← hp i hi, he])
    · exact fun j hj hne ↦ ho.imp (fun h ↦ div_ne_zero (sub_ne_zero.mpr h) hh)
        (fun h he ↦ h j hj hne (by rw [← hp j hj, ← hp i hi, he, mul_neg]))
  exact (mul_eq_zero.mp h₀).resolve_right (div_ne_zero hs (Nat.cast_ne_zero.mpr hn))

/-- Outside the centered antipodal obstruction, a dense set of common
left angles avoids the right center and all right integer relations at once. -/
theorem dense_free_angles [Fintype ι] (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hr : 0 < r) (hz : ∀ i, ‖z i‖ = r) (hd : Function.Injective z)
    (ho : r ^ 2 + 1 ≠ R ^ 2 ∨ ∀ i j, z i ≠ -z j) :
    Dense {t : ℝ | (∀ i, exp (t * I) * z i ≠ 1) ∧ ∀ k : ι → ℤ,
      (∃ m : ℤ, ∑ i, (k i : ℝ) * G ‖exp (t * I) * z i - 1‖ = m) → k = 0} := by
  classical
  let F (k : ι → ℤ) (t : ℝ) := ∑ i, (k i : ℝ) * G ‖exp (t * I) * z i - 1‖
  let b : Option ℤ → ℝ := fun m ↦ m.elim (G 0) Int.cast
  have hc : Continuous G := continuous_logisticTurns (continuous_id.pow 2) hn _ _ _
  have hF (k) : Continuous (F k) := by unfold F; fun_prop
  have he (x) (k : ι → ℤ) (m) (h : ∀ᶠ t in 𝓝 x, F k t = b m) : k = 0 := by
    funext i
    have hi := isolated hs hn hh hr (fun l _ ↦ hz l) (Finset.mem_univ i)
      (fun _ _ hl ↦ hd.ne hl) (ho.imp_right fun h' l _ _ ↦ h' l i)
      (a := fun l ↦ (k l : ℝ)) h
    exact Int.cast_eq_zero.mp hi
  apply (dense_of_local_relations F b (· = 0) hF he).mono
  intro t ht
  change ∀ k m, F k t = b m → k = 0 at ht
  refine ⟨?_, fun k ⟨m, hm⟩ ↦ ht k (some m) hm⟩
  intro i hi
  have hk := ht (fun j ↦ if j = i then 1 else 0) none (by simp [F, b, ite_mul, hi])
  simpa using congrFun hk i

/-- With unit multiplier a centered antipodal pair obstructs every
one-sweep attempt, witnessed by coefficients equal to the order. -/
theorem locked_angles [Fintype ι] (hn : n ≠ 0) (h : ℝ) (hz : ∀ i, ‖z i‖ = r)
    (hR : r ^ 2 + 1 = R ^ 2) {i j : ι} (hij : i ≠ j) (hop : z j = -z i) (t : ℝ) :
    ∃ k : ι → ℤ, k ≠ 0 ∧
      ∑ l, (k l : ℝ) * logisticTurns (· ^ 2) 1 n R h ‖exp (t * I) * z l - 1‖ = 1 := by
  classical
  refine ⟨fun l ↦ (if l = i then (n : ℤ) else 0) + (if l = j then (n : ℤ) else 0),
    fun he ↦ ?_, ?_⟩
  · simpa [hij, hn] using congrFun he i
  simp only [Int.cast_add, apply_ite Int.cast, Int.cast_natCast, Int.cast_zero, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq', hop, mul_neg]
  rw [← mul_add, antipodal_sum _ _ _ (by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, hz, hR]),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

variable [DecidableEq ι]

/-- A left rotation on just a block suffices to free any unpaired point
of that block. The untouched coordinates impose no extra hypotheses. -/
theorem right_single [Finite ι] (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hK : IsClosed K) (hT : MapsTo (fun y i ↦ twist 1 G (y i)) K K)
    {S : Finset ι} (hS : ∀ t, swing S z t ∈ K)
    (hr : 0 < r) (hz : ∀ i ∈ S, ‖z i‖ = r)
    {i : ι} (hi : i ∈ S) (hd : ∀ j ∈ S, j ≠ i → z j ≠ z i)
    (ho : r ^ 2 + 1 ≠ R ^ 2 ∨ ∀ j ∈ S, j ≠ i → z j ≠ -z i) (u : Circle) :
    Function.update z i (rotation 1 u (z i)) ∈ K := by
  let := Fintype.ofFinite ι
  let v : ι → ℝ := fun j ↦ if j = i then 1 else 0
  have hv (x : ℝ) (k : ι → ℤ) (m : ℤ)
      (hm : ∀ᶠ t in 𝓝 x, ∑ j, (k j : ℝ) * G ‖swing S z t j - 1‖ = m) :
      ∑ j, (k j : ℝ) * v j = 0 := by
    simp only [v, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine isolated hs hn hh hr hz hi hd ho (a := fun j ↦ (k j : ℝ)) (x := x)
      (b := m - ∑ j ∈ Sᶜ, (k j : ℝ) * G ‖z j - 1‖) ?_
    filter_upwards [hm] with t ht
    rw [eq_sub_iff_add_eq, ← ht, ← Finset.sum_add_sum_compl S]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j hj ↦ by simp [swing, hj])
      (Finset.sum_congr rfl fun j hj ↦ by simp [swing, Finset.mem_compl.mp hj])
  obtain ⟨t, ht⟩ := exists_phase_eq u
  have he := displace_of_local hK hT (continuous_logisticTurns (continuous_id.pow 2) hn _ _ _)
    (continuous_swing _ _) hS v hv 0 t
  rw [swing_zero] at he
  convert he using 1
  funext j
  by_cases hj : j = i <;> simp [v, hj, ht, rotation]

omit [DecidableEq ι] in
/-- Under the centered calibration, every local linear relation assigns
equal coefficients to an antipodal pair. -/
theorem antipodal_coeff [Fintype ι] (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hr : 0 < r) (hz : ∀ i, ‖z i‖ = r) (hd : Function.Injective z)
    {i j : ι} (hij : i ≠ j) (hop : z j = -z i) (hR : r ^ 2 + 1 = R ^ 2)
    {a : ι → ℝ} {x b : ℝ}
    (ha : ∀ᶠ t : ℝ in 𝓝 x, ∑ l, a l * G ‖exp (t * I) * z l - 1‖ = b) :
    a i = a j := by
  classical
  let S := Finset.univ.erase j
  have hi : i ∈ S := by simp [S, hij]
  let d (l : ι) := a l - if l = i then a j else 0
  have he : d i = 0 := by
    refine isolated hs hn hh hr (fun l _ ↦ hz l) hi (fun _ _ hl ↦ hd.ne hl) (.inr ?_)
      (R := R) (a := d) (x := x) (b := b - a j * (s / n)) ?_
    · intro l hl _ h
      exact (Finset.mem_erase.mp hl).1 (hd (h.trans hop.symm))
    filter_upwards [ha] with t ht
    let f (l : ι) := G ‖exp (t * I) * z l - 1‖
    have hf : f i + f j = s / n := by
      dsimp only [f]
      rw [hop, mul_neg]
      exact antipodal_sum _ _ _ (by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, hz, hR])
    change ∑ l ∈ S, d l * f l = b - a j * (s / n)
    change ∑ l, a l * f l = b at ht
    simp only [d, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      hi, ite_true]
    rw [show ∑ l ∈ S, a l * f l = b - a j * f j from
      (Finset.sum_erase_eq_sub (f := fun l ↦ a l * f l) (Finset.mem_univ j)).trans
        (congrArg (· - a j * f j) ht)]
    linear_combination -a j * hf
  simpa [d, sub_eq_zero] using he

/-- For a centered antipodal pair a common left sweep gives opposite
right displacements, while all other coordinates stay fixed. -/
theorem right_opposite [Finite ι] (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hK : IsClosed K) (hT : MapsTo (fun y i ↦ twist 1 G (y i)) K K)
    (hS : ∀ t : ℝ, (fun i ↦ exp (t * I) * z i) ∈ K)
    (hr : 0 < r) (hz : ∀ i, ‖z i‖ = r) (hd : Function.Injective z)
    {i j : ι} (hij : i ≠ j) (hop : z j = -z i) (hR : r ^ 2 + 1 = R ^ 2) (u : Circle) :
    Function.update (Function.update z i (rotation 1 u (z i))) j
      (rotation 1 u⁻¹ (z j)) ∈ K := by
  let := Fintype.ofFinite ι
  let v (l : ι) : ℝ := (if l = i then 1 else 0) - (if l = j then 1 else 0)
  have hv (x : ℝ) (k : ι → ℤ) (m : ℤ)
      (hm : ∀ᶠ t : ℝ in 𝓝 x, ∑ l, (k l : ℝ) * G ‖exp (t * I) * z l - 1‖ = m) :
      ∑ l, (k l : ℝ) * v l = 0 := by
    simp only [v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_eq_zero]
    exact antipodal_coeff hs hn hh hr hz hd hij hop hR (a := fun l ↦ (k l : ℝ)) hm
  obtain ⟨t, ht⟩ := exists_phase_eq u
  have hm : phase (-t) = (↑u⁻¹ : ℂ) := by
    have he := phase_add (-t) t
    rw [neg_add_cancel, phase_zero, ht] at he
    apply mul_right_cancel₀ (show (u : ℂ) ≠ 0 by exact Circle.coe_ne_zero u)
    rw [← he]
    simp
  have he := displace_of_local hK hT (continuous_logisticTurns (continuous_id.pow 2) hn _ _ _)
    (z := fun t : ℝ ↦ fun i ↦ exp (t * I) * z i) (by fun_prop) hS v hv 0 t
  convert he using 1
  funext l
  by_cases hli : l = i
  · simp [hli, v, hij, rotation, ht]
  by_cases hlj : l = j
  · simp [hlj, v, hij.symm, rotation, hm]
  simp [hli, hlj, v]

end TDCSG.Smoothing.SigmoidPoles
