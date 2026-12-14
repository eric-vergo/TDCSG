/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalTensorWidths

/-!
# Signed and complex tables have the same rate rigidity
-/

@[expose] public section

namespace TDCSG.Continuation.ThermalTensor

open Polynomial ThermalCover

noncomputable section

variable {m d h n : ℕ} {p q : ℂ[X]} {a b ρ τ : ℝ} {ζ : ℂ}

theorem Gap.trunc (h : Gap q ρ n d) (hn : 0 < n) :
    ∃ A : ℂ[X], A.natDegree ≤ d * (frame ρ 1).natDegree ∧
      X ^ n ∣ q * frame ρ 1 ^ d - A := by
  let H := q * frame ρ 1 ^ d
  let A := H %ₘ X ^ n
  have hx : (X : ℂ[X]) ^ n ≠ 1 := by
    intro he
    have := congrArg natDegree he
    simp only [natDegree_X_pow, natDegree_one] at this
    omega
  have hA : A.natDegree < n := by
    simpa using H.natDegree_modByMonic_lt (monic_X_pow n) hx
  have hd : X ^ n ∣ H - A := dvd_sub_comm.mp (dvd_modByMonic_sub _ _)
  refine ⟨A, natDegree_le_iff_coeff_eq_zero.mpr ?_, hd⟩
  intro j hj
  by_cases hj' : j < n
  · have he := X_pow_dvd_iff.mp hd j hj'
    rw [coeff_sub, sub_eq_zero] at he
    exact he.symm.trans (h j hj hj')
  exact coeff_eq_zero_of_natDegree_lt (hA.trans_le (le_of_not_gt hj'))

theorem Gap.fast_unique (h : Gap q ρ (m * n) d) (hm : Even m) (hm' : 0 < m)
    (hn : Odd n) (hp : p.natDegree < m)
    (hq : q * (1 + X ^ m) = p * (1 + X ^ (m * n)))
    (he : p.eval (Complex.exp (phase m)) ≠ 0) (hd : d * (frame ρ 1).natDegree ≤ m) :
    n = 1 := by
  by_contra hne
  have hbig : m + m < m * n := by
    obtain ⟨k, rfl⟩ := hn
    rw [← mul_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hm'
  obtain ⟨A, hA, B, hB⟩ := h.trunc (by omega)
  let D := frame ρ 1 ^ d
  have hv : X ^ (m * n) ∣ p * D - A * (1 + X ^ m) := by
    refine ⟨B * (1 + X ^ m) - p * D, ?_⟩
    change q * D - A = _ at hB
    linear_combination (1 + X ^ m) * hB - D * hq
  have hlt : (p * D - A * (1 + X ^ m)).natDegree < m * n := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _) (lt_of_le_of_lt ?_ hbig)
    apply max_le
    · apply natDegree_mul_le.trans
      unfold D
      rw [natDegree_pow]
      omega
    · apply natDegree_mul_le.trans
      rw [natDegree_one_add, natDegree_X_pow]
      omega
  have heq : p * D - A * (1 + X ^ m) = 0 := by
    by_contra hn'
    have hh := natDegree_le_of_dvd hv hn'
    rw [natDegree_X_pow] at hh
    omega
  let z := Complex.exp (phase m)
  have hz : z ^ m = -1 := phase_pow hm'
  have hd' : (frame ρ 1).eval z ≠ 0 := by
    have hc := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mp
      (coprime (a := ρ) (b := 0) le_rfl hm) z
    exact hc.resolve_right (by simp [frame, hz])
  have he' := congrArg (eval z) (sub_eq_zero.mp heq)
  simp only [D, eval_mul, eval_pow, eval_add, eval_one, eval_X, hz, add_neg_cancel, mul_zero] at he'
  exact mul_ne_zero he (pow_ne_zero d hd') he'

private theorem rotated_coprime (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hζ : ‖ζ‖ = 1) (hne : ζ ≠ 1) :
    IsCoprime (frame ρ 1) ((frame ρ 1).comp (C ζ * X)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  change eval z _ ≠ 0 ∨ eval z _ ≠ 0
  rw [eval_comp]
  simp only [frame, eval_mul, eval_C, eval_add, eval_one, eval_X, pow_one,
    ne_eq, mul_eq_zero, not_or]
  have hl : ‖(ρ : ℂ)‖ < 1 := by simpa [abs_of_nonneg hρ.1] using hρ.2
  have hu {w : ℂ} (hw : ‖w‖ = 1) : 1 + ρ * w ≠ 0 := by
    intro he
    have hh := congrArg norm (add_eq_zero_iff_neg_eq.mp he)
    rw [norm_neg, norm_one, norm_mul, hw, mul_one] at hh
    exact hl.ne hh.symm
  have hi {w : ℂ} (hw : 1 + w = 0) : ‖w‖ = 1 := by
    rw [← add_eq_zero_iff_neg_eq.mp hw, norm_neg, norm_one]
  by_cases hz : 1 + z = 0
  · right
    refine ⟨?_, hu (by rw [norm_mul, hζ, hi hz, one_mul])⟩
    rw [← add_eq_zero_iff_neg_eq.mp hz]
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr hne.symm
  by_cases hw : 1 + ζ * z = 0
  · left
    refine ⟨hz, hu ?_⟩
    simpa [norm_mul, hζ] using hi hw
  by_cases hz' : 1 + ρ * z = 0
  · right
    refine ⟨hw, ?_⟩
    rw [mul_left_comm, ← add_eq_zero_iff_neg_eq.mp hz']
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr hne.symm
  exact .inl ⟨hz, hz'⟩

private theorem coeff_comp_top {A : ℂ[X]} (ha : A.natDegree ≤ m) {L : ℂ[X]}
    (hl : L.natDegree = 1) : (A.comp L).coeff m = A.coeff m * L.leadingCoeff ^ m := by
  rcases ha.eq_or_lt with rfl | ht
  · simpa only [hl, mul_one, coeff_natDegree] using coeff_comp_degree_mul_degree (p := A)
      (show L.natDegree ≠ 0 by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_comp, hl] using ht :
      (A.comp L).natDegree < m), coeff_eq_zero_of_natDegree_lt ht, zero_mul]

/-- The cross-product of two rotated fractions loses its top
coefficient, including at the exact boundary `h = 2`. -/
private theorem invariant {A D L : ℂ[X]} (ha : A.natDegree ≤ m)
    (hd : D.natDegree ≤ m) (hl : L.natDegree = 1)
    (hb : m + m ≤ n) (hv : X ^ n ∣ A * D.comp L - A.comp L * D) :
    A * D.comp L = A.comp L * D := by
  have ha' : (A.comp L).natDegree ≤ m := by simpa [natDegree_comp, hl]
  have hd' : (D.comp L).natDegree ≤ m := by simpa [natDegree_comp, hl]
  ext j
  rcases lt_trichotomy j (m + m) with hj | rfl | hj
  · exact sub_eq_zero.mp (by rw [← coeff_sub]; exact X_pow_dvd_iff.mp hv j (hj.trans_le hb))
  · rw [coeff_mul_add_eq_of_natDegree_le ha hd', coeff_mul_add_eq_of_natDegree_le ha' hd,
      coeff_comp_top hd hl, coeff_comp_top ha hl]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt
        ((natDegree_mul_le.trans (Nat.add_le_add ha hd')).trans_lt hj),
      coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans (Nat.add_le_add ha' hd)).trans_lt hj)]

private theorem rotated_block (hm : 0 < m) (hh : 0 < h) (hζ : ζ ^ h = 1)
    (hq : q * (1 + X ^ (m * h)) = expand ℂ h p * (1 + X ^ (m * h * n))) :
    q.comp (C ζ * X) = q := by
  let L := C ζ * X
  have he : L ^ h = X ^ h := by simp [L, mul_pow, ← map_pow, hζ]
  have he' : L ^ (m * h) = X ^ (m * h) := by rw [mul_comm m h, pow_mul, he, ← pow_mul]
  have hev : L ^ (m * h * n) = X ^ (m * h * n) := by rw [pow_mul, he', ← pow_mul]
  have hf : 1 + (X : ℂ[X]) ^ (m * h) ≠ 0 := by
    intro hf
    have := congrArg (eval 0) hf
    simp [hm.ne', hh.ne'] at this
  apply mul_right_cancel₀ hf
  have hq' := congrArg (fun f : ℂ[X] ↦ f.comp L) hq
  simp only [expand_eq_comp_X_pow, mul_comp, add_comp, one_comp, pow_comp, X_comp,
    comp_assoc, he, he', hev] at hq'
  exact hq'.trans (by rw [expand_eq_comp_X_pow] at hq; exact hq.symm)

private theorem constant_of_invariant {A D : ℂ[X]} (hD : D ≠ 0)
    (ha : A.natDegree ≤ D.natDegree) (hv : D ∣ A)
    (hc : IsCoprime X D) (hb : X ^ n ∣ q * D - A) (hq : q.natDegree < n) :
    q.natDegree = 0 := by
  obtain ⟨T, rfl⟩ := hv
  have hT : T.natDegree = 0 := by
    by_cases ht : T = 0
    · simp [ht]
    rw [natDegree_mul hD ht] at ha
    omega
  rw [mul_comm D T, ← sub_mul] at hb
  have he : q - T = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd (hc.pow_left.dvd_of_dvd_mul_right hb) hn
    rw [natDegree_X_pow] at this
    have := this.trans (natDegree_sub_le _ _)
    omega
  rwa [sub_eq_zero.mp he]

theorem Gap.slow_unique (hg : Gap q ρ (m * h * n) d) (hr : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hm : 1 < m) (hh : 0 < h) (hn : 0 < n)
    (hp : p.natDegree < m) (hp' : p.coeff 1 ≠ 0)
    (hq : q * (1 + X ^ (m * h)) = expand ℂ h p * (1 + X ^ (m * h * n)))
    (hd : d * (frame ρ 1).natDegree ≤ m) : h = 1 := by
  by_contra hne
  have hh' : 1 < h := by omega
  have hbig : m + m ≤ m * h * n :=
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hh' : m + m ≤ m * h).trans
      (Nat.le_mul_of_pos_right _ hn)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / h)
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp _ hh.ne'
  let L := C ζ * X
  have hL : L.natDegree = 1 := by simp [L, hζ.ne_zero hh.ne']
  let D := frame ρ 1 ^ d
  have hc : IsCoprime D (D.comp L) := by
    unfold D
    rw [pow_comp]
    exact (rotated_coprime hr (hζ.norm'_eq_one hh.ne') (hζ.ne_one hh')).pow
  have hD : D.natDegree = d * (frame ρ 1).natDegree := natDegree_pow _ _
  obtain ⟨A, ha, B, hB⟩ := hg.trunc (by positivity)
  change q * D - A = _ at hB
  have hb' := congrArg (fun f : ℂ[X] ↦ f.comp L) hB
  have hrot : q.comp L = q := rotated_block (by omega) hh hζ.pow_eq_one hq
  simp only [sub_comp, mul_comp, pow_comp, X_comp, hrot] at hb'
  have hpow : L ^ (m * h * n) = X ^ (m * h * n) := by
    rw [pow_mul, mul_comm m h, pow_mul, show L ^ h = X ^ h by
      simp [L, mul_pow, ← map_pow, hζ.pow_eq_one], ← pow_mul, ← pow_mul, mul_assoc]
  rw [hpow] at hb'
  have hv : A * D.comp L = A.comp L * D := by
    apply invariant (ha.trans hd) (hD.trans_le hd) hL hbig
    refine ⟨B.comp L * D - B * D.comp L, ?_⟩
    linear_combination D * hb' - D.comp L * hB
  have hdvd : D ∣ A := hc.dvd_of_dvd_mul_right (hv.symm ▸ dvd_mul_left _ _)
  have hx : IsCoprime X D := by
    apply IsCoprime.pow_right
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro x
    by_cases hx : x = 0
    · right; simp [hx, frame]
    left; simpa
  have ht := constant_of_invariant (pow_ne_zero d (frame_ne _ one_ne_zero))
    (ha.trans_eq hD.symm) hdvd hx (show X ^ (m * h * n) ∣ q * D - A from ⟨_, hB⟩)
    (reduction_degree hp hh hn hq)
  have h₀ : q.coeff h = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have he := congrArg (fun f : ℂ[X] ↦ f.coeff h) hq
  have hj : h < m * h := by simpa using Nat.mul_lt_mul_of_pos_right hm hh
  have hz : (q * X ^ (m * h)).coeff h = 0 := X_pow_dvd_iff.mp (dvd_mul_left _ _) h hj
  have hz' : (expand ℂ h p * X ^ (m * h * n)).coeff h = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_left _ _) h (hj.trans_le (Nat.le_mul_of_pos_right _ hn))
  simp [mul_add, hz, hz', h₀, coeff_expand hh, Nat.div_self hh] at he
  exact hp' he.symm

/-- At or below the canonical budget, the pair of sorted rates is
forced even for complex entries, provided the first frequency and
the distinguished pole survive. -/
theorem Bank.unique (hf : Bank a b ρ τ d (signal p m)) (ha : 0 < a) (hab : a ≤ b)
    (hr : ρ ∈ Set.Ico (0 : ℝ) 1) (ht : τ ∈ Set.Ico (0 : ℝ) 1)
    (hm : 1 < m) (hm' : Even m) (hp : p.natDegree < m)
    (hp₀ : p.coeff 0 = 0) (hp₁ : p.coeff 1 ≠ 0) (he : p.eval (Complex.exp (phase m)) ≠ 0)
    (hd : (d - 1) * (frame ρ 1).natDegree ≤ m) : a = 1 ∧ b = m := by
  obtain ⟨j, k, hj, hk, ha', hb⟩ := hf.rates ha hab hr ht hm hp₀ hp₁ he
  obtain ⟨q, hq⟩ := reduction hk p j m
  have hr' := (reduced_iff ha ha' hb hq (ρ := ρ) (τ := τ)).mp hf
  have hg := (hr'.mono (show d ≤ d - 1 + 1 by omega)).gap infinite_exterior
    (regular_exterior hr.1 ht.1 _) (coprime ht.1 ((hm'.mul_right j).mul_right k))
  have := hg.slow_unique hr hm hj hk.pos hp hp₁ hq hd
  subst j
  simp only [Nat.cast_one, one_mul, mul_one, expand_one] at ha' hq hg
  have := hg.fast_unique hm' (by omega) hk hp hq he hd
  exact ⟨ha', by simpa [this] using hb⟩

/-- Any feasible pair within this budget must be canonical, and
the gap test there is exact. -/
theorem optimal_iff (ha : 0 < a) (hab : a ≤ b)
    (hr : ρ ∈ Set.Ico (0 : ℝ) 1) (ht : τ ∈ Set.Ico (0 : ℝ) 1)
    (hm : 1 < m) (hm' : Even m) (hp : p.natDegree < m)
    (hp₀ : p.coeff 0 = 0) (hp₁ : p.coeff 1 ≠ 0) (he : p.eval (Complex.exp (phase m)) ≠ 0)
    (hd : d * (frame ρ 1).natDegree ≤ m) :
    Bank a b ρ τ (d + 1) (signal p m) ↔ a = 1 ∧ b = m ∧ Gap p ρ m d := by
  have hc : Bank 1 m ρ τ (d + 1) (signal p m) ↔ Gap p ρ m d := by
    rw [canonical]
    exact reads_iff infinite_exterior (regular_exterior hr.1 ht.1 _)
      (Complex.ofReal_ne_one.mpr hr.2.ne) (coprime ht.1 hm') hp
  constructor
  · intro hf
    obtain ⟨rfl, rfl⟩ := hf.unique ha hab hr ht hm hm' hp hp₀ hp₁ he (by simpa)
    exact ⟨rfl, rfl, hc.mp hf⟩
  rintro ⟨rfl, rfl, hg⟩
  exact hc.mpr hg

/-- With the first coefficient and the pole present the degree-zero
edge case of the budget cannot occur. -/
theorem no_constant (ha : 0 < a) (hab : a ≤ b)
    (hr : ρ ∈ Set.Ico (0 : ℝ) 1) (ht : τ ∈ Set.Ico (0 : ℝ) 1)
    (hm : 1 < m) (hm' : Even m) (hp : p.natDegree < m)
    (hp₀ : p.coeff 0 = 0) (hp₁ : p.coeff 1 ≠ 0) (he : p.eval (Complex.exp (phase m)) ≠ 0) :
    ¬ Bank a b ρ τ 0 (signal p m) := by
  intro hf
  have hf' : Bank a b ρ τ (0 + 1) (signal p m) :=
    (hf.mul (.const 1 1)).congr (fun _ _ ↦ mul_one _)
  have hg := ((optimal_iff ha hab hr ht hm hm' hp hp₀ hp₁ he (by simp)).mp hf').2.2
  exact hp₁ (by simpa using hg 1 (by simp) hm)

end

end TDCSG.Continuation.ThermalTensor
