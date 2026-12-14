/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ProjectionHeightThreshold
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Algebraic contacts from discounted addresses

A discounted sum of several independent successors can expose a point only
if each successor is exposed by the same normal. A fixed normal selects at
most one point per state. Strict discounting then forces those points into
the field of the coefficients.
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical
open scoped ComplexConjugate RealInnerProductSpace

namespace TDCSG.CriticalRadius.RestrictedCycle

open ProjectionHeight

/-- The given real functional has a unique maximizer in the state. -/
def Exposes (v : ℂ) (S : Set ℂ) (x : ℂ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ⟪v, x⟫ ≤ ⟪v, y⟫ → y = x

variable {ι : Type*} {K : IntermediateField ℚ ℂ} {S : ι → Set ℂ}
  {v x p : ℂ} {r : ℝ} {m n : ℕ} {i : ι}

/-- At exposed points only, allow a finite discounted sum of successors.
Each successor can be varied separately while remaining in the state.
Zero successors encode a terminal point in the input field. -/
def Cover {ι : Type*} (K : IntermediateField ℚ ℂ) (S : ι → Set ℂ) : Prop :=
  ∀ i v x, Exposes v (S i) x →
    ∃ (d : ℕ) (J : Fin d → ι) (a : ℂ) (b : Fin d → ℝ) (y : Fin d → ℂ),
      a ∈ K ∧ (∀ j, (b j : ℂ) ∈ K ∧ 0 < b j ∧ y j ∈ S (J j)) ∧
      (∑ j, b j) < 1 ∧ x = a + ∑ j, b j • y j ∧
      ∀ j, ∀ z ∈ S (J j), x + b j • (z - y j) ∈ S i

private theorem expose_child {y : ℂ} {b : ℝ} {j : ι}
    (hx : Exposes v (S i) x) (hb : 0 < b) (hy : y ∈ S j)
    (hs : ∀ z ∈ S j, x + b • (z - y) ∈ S i) : Exposes v (S j) y := by
  refine ⟨hy, fun z hz he ↦ ?_⟩
  have hh : x + b • (z - y) = x := by
    apply hx.2 _ (hs z hz)
    rw [inner_add_right, real_inner_smul_right, inner_sub_right]
    exact le_add_of_nonneg_right (mul_nonneg hb.le (sub_nonneg.mpr he))
  exact sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp hh)).resolve_left hb.ne')

variable [Finite ι]

/-- A discounted sum may use arbitrarily many successors at different
states. No common bound below one on the discount sums is required. -/
theorem Cover.mem_of_exposes (h : Cover K S) (hx : Exposes v (S i) x) : x ∈ K := by
  classical
  by_contra hxK
  let U := LinearMap.range (Algebra.linearMap K ℂ)
  have hxU : x ∉ U := fun ⟨a, ha⟩ ↦ hxK (ha ▸ a.property)
  obtain ⟨f, hf, hfx⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] ℂ) hxU 1
  have hfzero {a : ℂ} (ha : a ∈ K) : f a = 0 := by
    have hu : a ∈ U := ⟨⟨a, ha⟩, rfl⟩
    simpa using congrArg (fun g : U →ₗ[K] ℂ ↦ g ⟨a, hu⟩) hf
  let E (j : ι) := {z | Exposes v (S j) z}
  have he : (⋃ j, E j).Finite := finite_iUnion fun j ↦ Set.Subsingleton.finite <| by
    intro y hy z hz
    exact (le_total ⟪v, y⟫ ⟪v, z⟫).elim (fun hle ↦ (hy.2 z hz.1 hle).symm) (hz.2 y hy.1)
  obtain ⟨z, hz, hmax⟩ := he.toFinset.exists_max_image (fun u ↦ ‖f u‖)
    ⟨x, he.mem_toFinset.mpr (mem_iUnion.mpr ⟨i, hx⟩)⟩
  simp only [Set.Finite.mem_toFinset] at hz hmax
  have hp : 0 < ‖f z‖ :=
    (show 0 < ‖f x‖ by simp [hfx]).trans_le (hmax x (mem_iUnion.mpr ⟨i, hx⟩))
  obtain ⟨l, hl⟩ := mem_iUnion.mp hz
  obtain ⟨d, J, a, b, y, ha, hb, hsum, hz', hm⟩ := h l v z hl
  have hchild (j : Fin d) : ‖f (y j)‖ ≤ ‖f z‖ :=
    hmax _ (mem_iUnion.mpr ⟨J j, expose_child hl (hb j).2.1 (hb j).2.2 (hm j)⟩)
  have hmap (j : Fin d) : f (b j • y j) = (b j : ℂ) * f (y j) := by
    let k : K := ⟨b j, (hb j).1⟩
    change f (k • y j) = _
    rw [map_smul]
    rfl
  have heq : f z = ∑ j, (b j : ℂ) * f (y j) := by
    conv => lhs; rw [hz', map_add, hfzero ha, zero_add, map_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ hmap j)
  apply (lt_irrefl ‖f z‖)
  calc
    ‖f z‖ = ‖∑ j, (b j : ℂ) * f (y j)‖ := congrArg norm heq
    _ ≤ ∑ j, ‖(b j : ℂ) * f (y j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, b j * ‖f z‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hb j).2.1.le]
      exact mul_le_mul_of_nonneg_left (hchild j) (hb j).2.1.le
    _ < ‖f z‖ := by rw [← Finset.sum_mul]; exact (mul_lt_of_lt_one_left hp hsum)

/-- Every contact with an enclosing disk is exposed by its radius vector. -/
theorem Cover.mem_of_contact (h : Cover K S) (hs : S i ⊆ closedBall p r)
    (hx : x ∈ S i ∩ sphere p r) : x ∈ K := by
  apply h.mem_of_exposes (v := x - p)
  refine ⟨hx.1, fun y hy he ↦ ?_⟩
  have hl : ‖y - p‖ ≤ ‖x - p‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hx.2]
    exact mem_closedBall.mp (hs hy)
  have hi : ⟪x - p, x - p⟫ ≤ ⟪x - p, y - p⟫ := by
    rw [inner_sub_right, inner_sub_right]
    exact sub_le_sub he le_rfl
  rw [real_inner_self_eq_norm_sq] at hi
  have hz : ‖(x - p) - (y - p)‖ ^ 2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real]
    linarith only [hi, pow_le_pow_left₀ (norm_nonneg _) hl 2]
  simpa only [sub_sub_sub_cancel_right, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] using
    (show ‖(y - p) - (x - p)‖ ^ 2 = 0 by rwa [norm_sub_rev])

/-- The center and squared radius of a positive minimum enclosing disk
belong to the conjugation-stable input field. -/
theorem Cover.disk (h : Cover K S) (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K)
    (hc : IsCompact (S i)) (hr : 0 < r) (hs : S i ⊆ closedBall p r)
    (hl : IsLeast {t : ℝ | ∃ q : ℂ, S i ⊆ closedBall q t} r) :
    p ∈ K ∧ (r : ℂ) ^ 2 ∈ K := by
  have finish (x : ℂ) (hx : x ∈ S i ∩ sphere p r) (hp : p ∈ K) : (r : ℂ) ^ 2 ∈ K := by
    have hd := K.sub_mem (h.mem_of_contact hs hx) hp
    rw [← mem_sphere.mp hx.2, dist_eq_norm, ← Complex.mul_conj']
    exact K.mul_mem hd (hconj hd)
  rcases exists_antipodal_pair_or_three_contacts_of_isLeast_enclosing_radius hc hr hs hl with
    ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩
  · have hp : p ∈ K := by
      rw [show p = (a + b) / 2 by rw [hab]; ring]
      exact K.div_mem (K.add_mem (h.mem_of_contact hs ha) (h.mem_of_contact hs hb))
        (natCast_mem _ 2)
    exact ⟨hp, finish a ha hp⟩
  · have hp := center_mem_of_three_points hconj (h.mem_of_contact hs ha)
      (h.mem_of_contact hs hb) (h.mem_of_contact hs hc') hab hac hbc ha.2 hb.2 hc'.2
    exact ⟨hp, finish a ha hp⟩

/-- A test set supporting infinitely many mixed frames has
enclosing radius at least the first radius. -/
theorem first_le_of_frames {A : Set ℂ} (h : Admissible m n) (hf : (frames m n A).Infinite)
    (hs : A ⊆ closedBall p r) : firstRadius m n ≤ r := by
  rw [firstRadius_eq_iSup_threshold h]
  apply ciSup_le
  intro k
  apply (isLeast_threshold h k).2
  refine ⟨p, ?_⟩
  rw [(hf.mono (frames_mono hs)).encard_eq]
  exact le_top

/-- For equal or mixed orders, only one state must be compact and support
infinitely many frames. The rest can be auxiliary address sets. -/
theorem Cover.first (h : Cover K S) (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K)
    (had : Admissible m n) (hc : IsCompact (S i)) (hf : (frames m n (S i)).Infinite)
    (hs : S i ⊆ closedBall p (firstRadius m n)) :
    p ∈ K ∧ (firstRadius m n : ℂ) ^ 2 ∈ K := by
  refine h.disk hconj hc (zero_lt_one.trans (one_lt_firstRadius had)) hs ⟨⟨p, hs⟩, ?_⟩
  rintro t ⟨q, hq⟩
  exact first_le_of_frames had hf hq

/-- A cover over the common rotation field gives algebraicity at the first threshold. -/
theorem algebraic_first (had : Admissible m n) (h : Cover (cyclotomicField (m.lcm n)) S)
    (hc : IsCompact (S i)) (hf : (frames m n (S i)).Infinite)
    (hs : S i ⊆ closedBall p (firstRadius m n)) :
    IsAlgebraic ℚ (firstRadius m n) := by
  have hsq := (h.first (fun _ hz ↦ conj_mem_cyclotomicField hz) had hc hf hs).2
  apply (isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).mp
  exact IsAlgebraic.of_pow (n := 2) (by decide) (isAlgebraic_of_mem_cyclotomicField hsq)

end TDCSG.CriticalRadius.RestrictedCycle

end
