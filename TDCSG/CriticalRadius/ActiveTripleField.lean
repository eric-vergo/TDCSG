/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ActiveTripleLimit
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Discounting just one limiting support

All three points are on the rim. This fixes their centered coordinates on the whole
extreme subset of translates, even if the original model tuple was not extreme.
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ActiveTriple

open ProjectionHeight ReducedPair

variable {m n : ℕ} {p : ℂ} {r : ℝ} {x y : Triple} {M : Set Triple}

/-- Registration up to translation. -/
def translates (x : Triple) : Set Triple := {y | ∀ j, y j - y 0 = x j - x 0}

private theorem closed_translates (x : Triple) : IsClosed (translates x) := by
  unfold translates
  rw [ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_eq ((continuous_apply j).sub
    (continuous_apply 0)) continuous_const

private theorem offset (hy : y ∈ translates x) (j : Fin 3) :
    y j = x j + (y 0 - x 0) := by linear_combination hy j

theorem Supports.translate (h : Supports x r) (hy : y ∈ translates x) : Supports y r := by
  intro q
  obtain ⟨j, hj⟩ := h (q - (y 0 - x 0))
  refine ⟨j, ?_⟩
  rw [offset hy j, dist_eq_norm, show x j + (y 0 - x 0) - q = x j - (q - (y 0 - x 0)) by abel]
  rwa [← dist_eq_norm]

private theorem combo_eq (h : Supports x r) (hx : ∀ j, dist (x j) p = r)
    {u v : Triple} {c d : ℂ} (hu : ∀ j, dist (u j) c ≤ r) (hv : ∀ j, dist (v j) d ≤ r)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hm : a • u + b • v ∈ translates x) (j : Fin 3) : u j - c = x j - p := by
  let t := (a • u + b • v) 0 - x 0
  let q := a • c + b • d - t
  have he (l : Fin 3) : x l - q = a • (u l - c) + b • (v l - d) := by
    have ho : a • u l + b • v l = x l + t := offset hm l
    unfold q
    rw [smul_sub, smul_sub]
    linear_combination (norm := abel) -ho
  have hu' (l) : ‖u l - c‖ ≤ r := by rw [← dist_eq_norm]; exact hu l
  have hv' (l) : ‖v l - d‖ ≤ r := by rw [← dist_eq_norm]; exact hv l
  have hq (l) : dist (x l) q ≤ r := by
    rw [dist_eq_norm, he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg ha.le, norm_smul_of_nonneg hb.le]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hu' l) ha.le)
      (mul_le_mul_of_nonneg_left (hv' l) hb.le)).trans (by rw [← add_mul, hab, one_mul])
  have hc := h.center_bound (dist_nonneg.trans (hx j).le) (fun l ↦ (hx l).le) hq
  have hp : p = q := dist_eq_zero.mp (by nlinarith [dist_nonneg (x := p) (y := q)])
  have heq : u j - c = v j - d := by
    by_contra hn
    have hl := norm_combo_lt_of_ne (hu' j) (hv' j) hn ha hb hab
    rw [← he, ← dist_eq_norm, ← hp, hx] at hl
    exact lt_irrefl _ hl
  rw [hp, he, ← heq, ← add_smul, hab, one_smul]

/-- Each prescribed full-rim shape is represented by an extreme tuple in the same model. -/
theorem Supports.extreme (h : Supports x r) (hx : ∀ j, dist (x j) p = r)
    (hc : IsCompact M) (hs : Fits M r) (hm : x ∈ M) :
    ∃ y ∈ extremePoints ℝ M, y ∈ translates x := by
  have he : IsExtreme ℝ M (M ∩ translates x) := by
    refine ⟨inter_subset_left, ?_⟩
    rintro u hu v hv _ ⟨_, ht⟩ ⟨a, b, ha, hb, hab, rfl⟩
    obtain ⟨c, hcu⟩ := hs u hu
    obtain ⟨d, hdv⟩ := hs v hv
    have hh := combo_eq h hx (u := u) (v := v) (c := c) (d := d)
      (fun j ↦ hcu ⟨j, rfl⟩) (fun j ↦ hdv ⟨j, rfl⟩) ha hb hab ht
    refine ⟨hu, fun j ↦ ?_⟩
    linear_combination hh j - hh 0
  obtain ⟨y, hy⟩ := (hc.inter_right (closed_translates x)).extremePoints_nonempty
    ⟨x, hm, fun _ ↦ rfl⟩
  exact ⟨y, he.extremePoints_subset_extremePoints hy, hy.1.2⟩

variable {ι : Type*} [Finite ι] {S : ι → Set Triple} {i : ι} {K : IntermediateField ℚ ℂ}

/-- Discounting yields field-valued differences even when translations vary. -/
theorem Supports.sub_mem (h : Supports x r) (hx : ∀ j, dist (x j) p = r)
    (hd : Discounts K S) (hc : IsCompact (S i)) (hs : Fits (S i) r)
    (hm : x ∈ S i) (j k : Fin 3) : x j - x k ∈ K := by
  obtain ⟨y, hy, ht⟩ := h.extreme hx hc hs hm
  have he : x j - x k = y j - y k := by rw [offset ht j, offset ht k]; abel
  rw [he]
  exact _root_.sub_mem (hd.mem hy j) (hd.mem hy k)

/-- A single limiting registration determines three field-valued centered vectors.
All other tuples of the model may choose their own centers. -/
theorem Along.vectors {a : ActiveFrameRay m n p (firstRadius m n)} {s : ℕ → ℕ}
    (hx : Along a s x) (h : Admissible m n) (hd : Discounts (cyclotomicField (m.lcm n)) S)
    (hc : IsCompact (S i)) (hs : Fits (S i) (firstRadius m n))
    (f : ℂ ≃ᵢ ℂ) (hm : f ∘ x ∈ S i) (j : Fin 3) :
    f (x j) - f p ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨ht, hr⟩ := hx.tight h
  have hf : Supports (f ∘ x) (firstRadius m n) := by
    intro q
    obtain ⟨k, hk⟩ := ht (f.symm q)
    rw [← f.dist_eq, f.apply_symm_apply] at hk
    exact ⟨k, hk⟩
  have he (k) : dist ((f ∘ x) k) (f p) = firstRadius m n := by
    rw [Function.comp_apply, f.dist_eq, hr]
  let z : Triple := fun k ↦ f (x k) - f (x 0)
  have hz : z ∈ translates (f ∘ x) := fun k ↦ by simp [z]
  have hb : range z ⊆ closedBall (f p - f (x 0)) (firstRadius m n) := by
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall, show z k = _ from rfl, dist_sub_right, f.dist_eq, hr]
  have hl : IsLeast {r : ℝ | ∃ q, range z ⊆ closedBall q r} (firstRadius m n) := by
    refine ⟨⟨_, hb⟩, ?_⟩
    rintro t ⟨q, hq⟩
    obtain ⟨k, hk⟩ := hf.translate hz q
    exact hk.trans (mem_closedBall.mp (hq ⟨k, rfl⟩))
  have hK : range z ⊆ cyclotomicField (m.lcm n) := by
    rintro _ ⟨k, rfl⟩
    exact hf.sub_mem he hd hc hs hm k 0
  obtain ⟨_, _, hp⟩ := exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius
    (finite_range z).isCompact hb hK hl
  simpa only [z, sub_sub_sub_cancel_right] using
    sub_mem (hK (show z j ∈ range z from ⟨j, rfl⟩)) hp

private theorem square_dist {a b : ℂ} (h : a - b ∈ cyclotomicField n) :
    (dist a b : ℂ) ^ 2 ∈ cyclotomicField n := by
  rw [dist_eq_norm, ← mul_conj']
  exact mul_mem h (conj_mem_cyclotomicField h)

/-- One limiting support gives the radius and all three squared chords in the
common rotation field. The field test needs no model for the rest of the walk. -/
theorem Along.field {a : ActiveFrameRay m n p (firstRadius m n)} {s : ℕ → ℕ}
    (hx : Along a s x) (h : Admissible m n) (hd : Discounts (cyclotomicField (m.lcm n)) S)
    (hc : IsCompact (S i)) (hs : Fits (S i) (firstRadius m n))
    (f : ℂ ≃ᵢ ℂ) (hm : f ∘ x ∈ S i) :
    (firstRadius m n : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) ∧
      (∀ j k, (dist (x j) (x k) : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n)) ∧
      IsAlgebraic ℚ (firstRadius m n) := by
  have hv := hx.vectors h hd hc hs f hm
  have hr := square_dist (hv 0)
  rw [f.dist_eq, (hx.tight h).2] at hr
  refine ⟨hr, ?_, ?_⟩
  · intro j k
    rw [← f.dist_eq]
    apply square_dist
    simpa only [sub_sub_sub_cancel_right] using sub_mem (hv j) (hv k)
  · apply (isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).mp
    exact IsAlgebraic.of_pow (n := 2) (by decide) (isAlgebraic_of_mem_cyclotomicField hr)

end TDCSG.CriticalRadius.ActiveTriple

end
