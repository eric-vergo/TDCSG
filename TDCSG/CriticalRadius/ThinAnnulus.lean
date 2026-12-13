/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AlgebraicContacts

/-!
# Exact circles in thin annuli

If nonzero values of two polynomials in point differences have prescribed lower bounds,
a set of points in a sufficiently thin annulus lies on a common circle. The circle can
differ from either boundary of the annulus.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

/-- Numerator of the center of the circle through the origin, `u`, and `v`. -/
noncomputable def circumcenterNum (u v : ℂ) : ℂ :=
  u * conj u * v - v * conj v * u

/-- Determinant testing concyclicity of the origin, `u`, `v`, and `w` when the first three
points are noncollinear. -/
noncomputable def concyclicDet (u v w : ℂ) : ℂ :=
  (conj u * v - conj v * u) * (w * conj w) + (conj v * w - conj w * v) * (u * conj u) +
    (conj w * u - conj u * w) * (v * conj v)

private noncomputable def areaFactor (u v : ℂ) : ℂ := conj u * v - conj v * u

private noncomputable def circleError (z u : ℂ) : ℂ := u * conj u - z * conj u - conj z * u

private theorem circleError_eq (p a x : ℂ) :
    circleError (p - a) (x - a) = ((dist p x ^ 2 - dist p a ^ 2 : ℝ) : ℂ) := by
  rw [dist_eq_norm, dist_eq_norm, ofReal_sub, ofReal_pow, ofReal_pow, ← mul_conj', ← mul_conj']
  simp only [circleError, map_sub]
  ring

private theorem circumcenterNum_ne_zero {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    circumcenterNum (b - a) (c - a) ≠ 0 := by
  rw [show circumcenterNum (b - a) (c - a) =
    (b - a) * (c - a) * conj (b - c) by simp only [circumcenterNum, map_sub]; ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hab.symm) (sub_ne_zero.2 hac.symm))
    (map_ne_zero_iff _ (starRingEnd ℂ).injective |>.2 (sub_ne_zero.2 hbc))

private theorem circumcenterNum_eq (z u v : ℂ) :
    circumcenterNum u v =
      z * areaFactor u v + (circleError z u * v - circleError z v * u) := by
  unfold circumcenterNum areaFactor circleError
  ring

private theorem circumcenterNum_eq_of_sphere {a b c p : ℂ} {r : ℝ}
    (ha : a ∈ sphere p r) (hb : b ∈ sphere p r) (hc : c ∈ sphere p r) :
    circumcenterNum (b - a) (c - a) = (p - a) * areaFactor (b - a) (c - a) := by
  rw [circumcenterNum_eq (p - a), circleError_eq, circleError_eq,
    dist_comm p b, dist_comm p c, dist_comm p a, mem_sphere.1 ha, mem_sphere.1 hb, mem_sphere.1 hc]
  simp

/-- Two circles through the same three distinct points in the plane coincide. -/
theorem sphere_eq_of_three_points {a b c p q : ℂ} {r s : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hap : a ∈ sphere p r) (hbp : b ∈ sphere p r) (hcp : c ∈ sphere p r)
    (haq : a ∈ sphere q s) (hbq : b ∈ sphere q s) (hcq : c ∈ sphere q s) :
    sphere p r = sphere q s := by
  have hp := circumcenterNum_eq_of_sphere hap hbp hcp
  have hq := circumcenterNum_eq_of_sphere haq hbq hcq
  have hne : areaFactor (b - a) (c - a) ≠ 0 := by
    intro he
    exact circumcenterNum_ne_zero hab hac hbc (by rw [hp, he, mul_zero])
  have h : p = q := sub_left_inj.1 (mul_right_cancel₀ hne (hp.symm.trans hq))
  subst q
  rw [(mem_sphere.1 hap).symm.trans (mem_sphere.1 haq)]

/-- Positions satisfying a predicate in a window of a sequence. -/
def annulusWindow (a : ℕ → ℂ) (P : ℕ → Prop) (L s : ℕ) : Set ℂ :=
  {x | ∃ i ∈ Icc s (s + L), P i ∧ a i = x}

/-- If successive windows have three distinct selected positions in common, circles through
the selected positions in individual windows give one circle for the entire sequence. -/
theorem exists_sphere_of_overlapping_windows {a : ℕ → ℂ} {P : ℕ → Prop} {L : ℕ}
    (hc : ∀ s, ∃ z : ℂ, ∃ r : ℝ, annulusWindow a P L s ⊆ sphere z r)
    (ho : ∀ s, ∃ x ∈ annulusWindow a P L s ∩ annulusWindow a P L (s + 1),
      ∃ y ∈ annulusWindow a P L s ∩ annulusWindow a P L (s + 1),
      ∃ z ∈ annulusWindow a P L s ∩ annulusWindow a P L (s + 1),
        x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    ∃ z : ℂ, ∃ r : ℝ, ∀ i, P i → a i ∈ sphere z r := by
  obtain ⟨z, r, h₀⟩ := hc 0
  have hs (s : ℕ) : annulusWindow a P L s ⊆ sphere z r := by
    induction s with
    | zero => exact h₀
    | succ s ih =>
      obtain ⟨q, t, hq⟩ := hc (s + 1)
      obtain ⟨x, hx, y, hy, w, hw, hxy, hxw, hyw⟩ := ho s
      rw [sphere_eq_of_three_points hxy hxw hyw (ih hx.1) (ih hy.1) (ih hw.1)
        (hq hx.2) (hq hy.2) (hq hw.2)]
      exact hq
  exact ⟨z, r, fun i hi ↦ hs i ⟨i, ⟨le_rfl, Nat.le_add_right i L⟩, hi, rfl⟩⟩

private theorem norm_circleError_le {p a x : ℂ} {R δ : ℝ}
    (ha : R ^ 2 - δ < dist p a ^ 2 ∧ dist p a ≤ R)
    (hx : R ^ 2 - δ < dist p x ^ 2 ∧ dist p x ≤ R) :
    ‖circleError (p - a) (x - a)‖ ≤ δ := by
  rw [circleError_eq, norm_real, Real.norm_eq_abs, abs_le]
  have ha' := pow_le_pow_left₀ dist_nonneg ha.2 2
  have hx' := pow_le_pow_left₀ dist_nonneg hx.2 2
  constructor <;> linarith only [ha.1, hx.1, ha', hx']

private theorem areaFactor_ne_zero {u v z : ℂ} {B δ : ℝ}
    (hB : 1 ≤ B) (hu : ‖u‖ ≤ 2 * B) (hv : ‖v‖ ≤ 2 * B)
    (heu : ‖circleError z u‖ ≤ δ) (hev : ‖circleError z v‖ ≤ δ)
    (hT : 24 * B ^ 2 * δ < ‖circumcenterNum u v‖) :
    areaFactor u v ≠ 0 := by
  intro h
  have hδ := (norm_nonneg _).trans heu
  rw [circumcenterNum_eq z, h, mul_zero, zero_add] at hT
  apply hT.not_ge
  calc
    _ ≤ ‖circleError z u * v‖ + ‖circleError z v * u‖ := norm_sub_le _ _
    _ ≤ δ * (2 * B) + δ * (2 * B) := by rw [norm_mul, norm_mul]; gcongr
    _ = (4 * B) * δ := by ring
    _ ≤ 24 * B ^ 2 * δ := by gcongr <;> nlinarith

private theorem norm_areaFactor_mul_le {u v e : ℂ} {B δ : ℝ}
    (hu : ‖u‖ ≤ 2 * B) (hv : ‖v‖ ≤ 2 * B) (he : ‖e‖ ≤ δ) :
    ‖areaFactor u v * e‖ ≤ 8 * B ^ 2 * δ := by
  have hB : 0 ≤ B := by linarith only [norm_nonneg u, hu]
  have hδ := (norm_nonneg _).trans he
  rw [norm_mul]
  refine mul_le_mul ?_ he (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖conj u * v‖ + ‖conj v * u‖ := norm_sub_le _ _
    _ ≤ (2 * B) * (2 * B) + (2 * B) * (2 * B) := by
      simp only [norm_mul, norm_conj]
      gcongr
    _ = 8 * B ^ 2 := by ring

private theorem norm_concyclicDet_le {u v w z : ℂ} {B δ : ℝ}
    (hu : ‖u‖ ≤ 2 * B) (hv : ‖v‖ ≤ 2 * B) (hw : ‖w‖ ≤ 2 * B)
    (heu : ‖circleError z u‖ ≤ δ) (hev : ‖circleError z v‖ ≤ δ)
    (hew : ‖circleError z w‖ ≤ δ) :
    ‖concyclicDet u v w‖ ≤ 24 * B ^ 2 * δ := by
  have hid : concyclicDet u v w =
      areaFactor u v * circleError z w + areaFactor v w * circleError z u +
        areaFactor w u * circleError z v := by
    unfold concyclicDet areaFactor circleError
    ring
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  linarith only [norm_areaFactor_mul_le hu hv hew, norm_areaFactor_mul_le hv hw heu,
    norm_areaFactor_mul_le hw hu hev]

private theorem circleError_eq_zero_of_concyclicDet {u v w : ℂ} (h : areaFactor u v ≠ 0)
    (hd : concyclicDet u v w = 0) :
    circleError (circumcenterNum u v / areaFactor u v) w = 0 := by
  have hconj : conj (areaFactor u v) = -areaFactor u v := by
    simp only [areaFactor, map_sub, map_mul, starRingEnd_self_apply]
    ring
  apply mul_left_cancel₀ h
  rw [mul_zero, ← hd, circleError, map_div₀, hconj, div_neg]
  field_simp
  simp only [concyclicDet, circumcenterNum, areaFactor, map_sub, map_mul, starRingEnd_self_apply]
  ring

/-- A thin annulus contains only concyclic points of a set with the indicated lower bounds
on its nonzero circumcenter numerators and concyclicity determinants. -/
theorem exists_sphere_of_thin_annulus {S : Set ℂ} {p a b c : ℂ} {R B δ : ℝ}
    (hB : 1 ≤ B) (hR : R ≤ B) (hs : ∀ x ∈ S, R ^ 2 - δ < dist p x ^ 2 ∧ dist p x ≤ R)
    (hT : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, circumcenterNum (y - x) (z - x) ≠ 0 →
      24 * B ^ 2 * δ < ‖circumcenterNum (y - x) (z - x)‖)
    (hD : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      concyclicDet (y - x) (z - x) (w - x) ≠ 0 →
      24 * B ^ 2 * δ < ‖concyclicDet (y - x) (z - x) (w - x)‖)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ z : ℂ, ∃ r : ℝ, S ⊆ sphere z r := by
  have hnorm (x : ℂ) (hx : x ∈ S) : ‖x - a‖ ≤ 2 * B := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle_left x a p).trans
      (add_le_add ((hs x hx).2.trans hR) ((hs a ha).2.trans hR))
  have he (x : ℂ) (hx : x ∈ S) := norm_circleError_le (hs a ha) (hs x hx)
  have hne := areaFactor_ne_zero hB (hnorm b hb) (hnorm c hc) (he b hb) (he c hc)
    (hT a ha b hb c hc (circumcenterNum_ne_zero hab hac hbc))
  let z := circumcenterNum (b - a) (c - a) / areaFactor (b - a) (c - a) + a
  refine ⟨z, dist z a, ?_⟩
  intro w hw
  have hd : concyclicDet (b - a) (c - a) (w - a) = 0 := by
    by_contra h
    exact (hD a ha b hb c hc w hw h).not_ge (norm_concyclicDet_le
      (hnorm b hb) (hnorm c hc) (hnorm w hw) (he b hb) (he c hc) (he w hw))
  have hzero : circleError (z - a) (w - a) = 0 := by
    rw [show z - a = _ from add_sub_cancel_right _ _]
    exact circleError_eq_zero_of_concyclicDet hne hd
  rw [circleError_eq, ofReal_eq_zero, sub_eq_zero] at hzero
  rw [mem_sphere, dist_comm]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 hzero

end TDCSG.CriticalRadius

end
