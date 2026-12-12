/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.StrictOrbit

/-!
# Collisions of reachable frames

If distinct reachable frames evaluate to the same point, the seed belongs to the rotation
field and has a controlled denominator. This gives finiteness of collision points on the
boundary and integrality of the corresponding scaled radii.
-/

@[expose] public section

open Complex Finset Metric Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

/-- Two distinct reachable frames evaluate to the same point at the seed. -/
def HasFrameCollision (n : ℕ) (r : ℝ) (p : ℂ) : Prop :=
  ¬ (reachableFrames n r p).InjOn (fun f : ℂ × ℂ ↦ f.1 * p + f.2)

private theorem HasFrameCollision.exists_frames {n : ℕ} {r : ℝ} {p : ℂ}
    (h : HasFrameCollision n r p) :
    ∃ u b v d : ℂ, ReachableFrame n r p (u, b) ∧ ReachableFrame n r p (v, d) ∧
      u ≠ v ∧ (u - v) * p = d - b := by
  classical
  unfold HasFrameCollision Set.InjOn at h
  push Not at h
  obtain ⟨⟨u, b⟩, hf, ⟨v, d⟩, hg, he, hne⟩ := h
  refine ⟨u, b, v, d, hf, hg, ?_, ?_⟩
  · rintro rfl
    exact hne (Prod.ext rfl (add_left_cancel he))
  · change u * p + b = v * p + d at he
    linear_combination he

/-- A seed with a frame collision lies in the rotation field. -/
theorem HasFrameCollision.mem_cyclotomicField {n : ℕ} {r : ℝ} {p : ℂ}
    (h : HasFrameCollision n r p) : p ∈ cyclotomicField n := by
  obtain ⟨u, b, v, d, hf, hg, huv, he⟩ := h.exists_frames
  have hp : p = (d - b) / (u - v) := (eq_div_iff (sub_ne_zero.mpr huv)).2 (by rwa [mul_comm])
  rw [hp]
  exact (cyclotomicField n).div_mem
    (sub_mem hg.mem_cyclotomicField_snd hf.mem_cyclotomicField_snd)
    (sub_mem hf.mem_cyclotomicField_fst hg.mem_cyclotomicField_fst)

private theorem ReachableFrame.isIntegral_centered_snd {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hn : n ≠ 0) :
    IsIntegral ℤ ((f.2 + 1 - f.1) / 2) := by
  let q := Letter.factor n .a
  have hq : IsIntegral ℤ q :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (exp_rotationAngle_pow_self hn ▸ isIntegral_one)
  induction hf with
  | one => simpa using (isIntegral_zero (R := ℤ) (B := ℂ))
  | @step u b c _ hc _ ih =>
    change IsIntegral ℤ ((c + q * (b - c) + 1 - q * u) / 2)
    rcases hc with rfl | rfl
    · convert hq.mul ih using 1
      unfold leftCenter
      ring
    · convert (hq.mul ih).add (isIntegral_one.sub hq) using 1
      unfold rightCenter
      ring

private theorem isIntegral_div_sub_of_pow_eq_one {n : ℕ} {u v : ℂ} (hn : n ≠ 0)
    (hu : u ^ n = 1) (hv : v ^ n = 1) (huv : u ≠ v) :
    IsIntegral ℤ ((n : ℂ) / (u - v)) := by
  have hu₀ : u ≠ 0 := fun h ↦ by simp [h, hn] at hu
  let w := v / u
  have hw : w ^ n = 1 := by rw [div_pow, hv, hu, div_one]
  have hw₁ : 1 - w ≠ 0 := by
    intro h
    apply huv
    exact (one_mul u).symm.trans ((div_eq_iff hu₀).1 (sub_eq_zero.1 h).symm).symm
  have hwint : IsIntegral ℤ w :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (hw ▸ isIntegral_one)
  have huinv : IsIntegral ℤ u⁻¹ :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by rw [inv_pow, hu, inv_one]; exact isIntegral_one)
  have hsum : (∑ j ∈ range n, w ^ j) = 0 :=
    (mul_eq_zero.1 (show (∑ j ∈ range n, w ^ j) * (1 - w) = 0 by
      rw [geom_sum_mul_neg, hw, sub_self])).resolve_right hw₁
  let S := ∑ j ∈ range n, ∑ i ∈ range j, w ^ i
  have hS : S * (1 - w) = (n : ℂ) := by
    dsimp only [S]
    rw [sum_mul]
    simp only [geom_sum_mul_neg, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      hsum, sub_zero]
  have he : u⁻¹ * S = (n : ℂ) / (u - v) := by
    apply (eq_div_iff (sub_ne_zero.mpr huv)).2
    calc
      _ = S * (1 - w) := by dsimp [w]; field_simp
      _ = _ := hS
  rw [← he]
  exact huinv.mul (IsIntegral.sum _ fun _ _ ↦ IsIntegral.sum _ fun i _ ↦ hwint.pow i)

/-- For a seed with a frame collision, multiplying its centered coordinate by the order
gives an algebraic integer. -/
theorem HasFrameCollision.isIntegral_half {n : ℕ} {r : ℝ} {p : ℂ}
    (h : HasFrameCollision n r p) (hn : n ≠ 0) :
    IsIntegral ℤ ((n : ℂ) * (p + 1) / 2) := by
  obtain ⟨u, b, v, d, hf, hg, huv, he⟩ := h.exists_frames
  have hi : IsIntegral ℤ ((u - v) * ((p + 1) / 2)) := by
    convert (hg.isIntegral_centered_snd hn).sub (hf.isIntegral_centered_snd hn) using 1
    dsimp only
    linear_combination (1 / 2 : ℂ) * he
  convert (isIntegral_div_sub_of_pow_eq_one hn (hf.pow_fst_eq_one hn)
    (hg.pow_fst_eq_one hn) huv).mul hi using 1
  field_simp [sub_ne_zero.mpr huv]

/-- At a fixed radius, only finitely many boundary points have a frame collision. -/
theorem finite_diskBoundary_frameCollision {n : ℕ} (hn : n ≠ 0) (r : ℝ) :
    {p : ℂ | p ∈ diskBoundary r ∧ HasFrameCollision n r p}.Finite := by
  have hfin (c : ℂ) := finite_scaled_cyclotomicIntegers_inter_sphere n hn c r
  refine ((hfin leftCenter).union (hfin rightCenter)).subset ?_
  rintro p ⟨hp, h⟩
  have hint : IsIntegral ℤ ((n : ℂ) * p) := by
    have hi := h.isIntegral_half hn
    convert (hi.add hi).sub (isIntegral_natCast (R := ℤ) (B := ℂ) n) using 1
    ring
  have hf : p ∈ cyclotomicField n ∧ IsIntegral ℤ ((n : ℂ) * p) :=
    ⟨h.mem_cyclotomicField, hint⟩
  rcases hp with hp | hp
  · exact .inl ⟨hf, hp⟩
  · exact .inr ⟨hf, hp⟩

/-- A frame collision on the boundary puts the square of the radius in the rotation field. -/
theorem HasFrameCollision.sq_radius_mem_cyclotomicField {n : ℕ} {r : ℝ} {p : ℂ}
    (h : HasFrameCollision n r p) (hp : p ∈ diskBoundary r) :
    (r : ℂ) ^ 2 ∈ cyclotomicField n := by
  obtain ⟨c, hc, hpc⟩ := mem_diskBoundary_iff.1 hp
  have hc' : c ∈ cyclotomicField n := by
    rcases hc with rfl | rfl
    · exact neg_mem (one_mem _)
    · exact one_mem _
  have hsub := sub_mem h.mem_cyclotomicField hc'
  have hmul := mul_mem hsub (conj_mem_cyclotomicField hsub)
  rwa [Complex.mul_conj', ← dist_eq_norm, mem_sphere.1 hpc] at hmul

/-- A frame collision on the boundary makes the radius scaled by half the order an
algebraic integer. -/
theorem HasFrameCollision.isIntegral_radius {n : ℕ} {r : ℝ} {p : ℂ}
    (h : HasFrameCollision n r p) (hn : n ≠ 0) (hp : p ∈ diskBoundary r) :
    IsIntegral ℤ ((n : ℝ) * r / 2) := by
  obtain ⟨c, hc, hpc⟩ := mem_diskBoundary_iff.1 hp
  have hsub : IsIntegral ℤ ((n : ℂ) * (p - c) / 2) := by
    rcases hc with rfl | rfl
    · simpa only [leftCenter, sub_neg_eq_add] using h.isIntegral_half hn
    · convert (h.isIntegral_half hn).sub (isIntegral_natCast (R := ℤ) (B := ℂ) n) using 1
      unfold rightCenter
      ring
  have hnorm : ‖(n : ℂ) * (p - c) / 2‖ = (n : ℝ) * r / 2 := by
    rw [norm_div, norm_mul, ← dist_eq_norm, mem_sphere.1 hpc, Complex.norm_natCast]
    norm_num
  have hconj : IsIntegral ℤ (conj ((n : ℂ) * (p - c) / 2)) :=
    hsub.map (conjAe.restrictScalars ℤ)
  have hsq := hsub.mul hconj
  rw [Complex.mul_conj', hnorm, ← ofReal_pow] at hsq
  exact IsIntegral.of_pow (n := 2) (by decide)
    ((isIntegral_algHom_iff ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) ofReal_injective).1 hsq)

/-- The radius is algebraic if a boundary point has a frame collision. -/
theorem HasFrameCollision.isAlgebraic_radius {n : ℕ} {r : ℝ} {p : ℂ}
    (h : HasFrameCollision n r p) (hp : p ∈ diskBoundary r) : IsAlgebraic ℚ r := by
  obtain ⟨c, hc, hpc⟩ := mem_diskBoundary_iff.1 hp
  exact mem_sphere.1 hpc ▸ isAlgebraic_dist
    (isAlgebraic_of_mem_cyclotomicField h.mem_cyclotomicField) (isAlgebraic_of_mem_centers hc)

end TDCSG.CriticalRadius

end
