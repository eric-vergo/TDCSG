/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Basic
public import TDCSG.Family.Universal

/-!
# Orbit properties under a change of centres

Normalization takes the two physical disks to the standard disks. The seed domain
may be any set, independently of the closed union used as the target of density.
The same four properties define loci in the universal family of spin pairs.
-/

@[expose] public section

open Metric Set TDCSG.Family

namespace TDCSG.Supercritical

variable {a b : ℂ}

/-- Closed disks at the physical centres. -/
noncomputable def closedUnionAt (a b : ℂ) (R : ℝ) : Set ℂ :=
  closedBall a R ∪ closedBall b R

/-- Open disks at the physical centres. -/
noncomputable def openUnionAt (a b : ℂ) (R : ℝ) : Set ℂ :=
  ball a R ∪ ball b R

/-- Closed overlap at the physical centres. -/
noncomputable def overlapAt (a b : ℂ) (R : ℝ) : Set ℂ :=
  closedBall a R ∩ closedBall b R

private theorem dist_normalize (hab : a ≠ b) (x y : ℂ) :
    dist (normalize hab x) (normalize hab y) = 2 * dist x y / dist a b := by
  unfold Family.normalize
  rw [dist_similarity, Complex.norm_div, Complex.norm_two, ← dist_eq_norm, dist_comm b a,
    div_mul_eq_mul_div]

private theorem image_closedBall (hab : a ≠ b) (x : ℂ) (R : ℝ) :
    normalize hab '' closedBall x R = closedBall (normalize hab x) (2 * R / dist a b) := by
  ext y
  obtain ⟨z, rfl⟩ := (normalize hab).surjective y
  rw [(normalize hab).image_eq_preimage_symm, mem_preimage, Equiv.symm_apply_apply,
    mem_closedBall, mem_closedBall,
    dist_normalize, div_le_div_iff_of_pos_right (dist_pos.mpr hab),
    mul_le_mul_iff_right₀ zero_lt_two]

private theorem image_ball (hab : a ≠ b) (x : ℂ) (R : ℝ) :
    normalize hab '' ball x R = ball (normalize hab x) (2 * R / dist a b) := by
  ext y
  obtain ⟨z, rfl⟩ := (normalize hab).surjective y
  rw [(normalize hab).image_eq_preimage_symm, mem_preimage, Equiv.symm_apply_apply,
    mem_ball, mem_ball,
    dist_normalize, div_lt_div_iff_of_pos_right (dist_pos.mpr hab),
    mul_lt_mul_iff_right₀ zero_lt_two]

theorem image_closedUnionAt (hab : a ≠ b) (R : ℝ) :
    normalize hab '' closedUnionAt a b R = closedUnion (2 * R / dist a b) := by
  rw [closedUnionAt, image_union, image_closedBall, image_closedBall,
    normalize_left, normalize_right]
  rfl

theorem image_openUnionAt (hab : a ≠ b) (R : ℝ) :
    normalize hab '' openUnionAt a b R = openUnion (2 * R / dist a b) := by
  rw [openUnionAt, image_union, image_ball, image_ball, normalize_left, normalize_right]
  rfl

theorem image_overlapAt (hab : a ≠ b) (R : ℝ) :
    normalize hab '' overlapAt a b R = overlap (2 * R / dist a b) := by
  rw [overlapAt, image_inter (normalize hab).injective, image_closedBall, image_closedBall,
    normalize_left, normalize_right]
  rfl

private theorem normalize_closure (hab : a ≠ b) (S : Set ℂ) :
    normalize hab '' closure S = closure (normalize hab '' S) := by
  let u : ℂ := 2 / (b - a)
  let v := -(u * a) - 1
  let e : ℂ ≃ₜ ℂ := {
    toEquiv := normalize hab
    continuous_toFun := by
      change Continuous (fun x : ℂ ↦ u * x + v)
      fun_prop
    continuous_invFun := by
      change Continuous (fun x : ℂ ↦ u⁻¹ * (x - v))
      fun_prop }
  exact e.image_closure S

/-- Density for a seed in the original coordinates. -/
def DenseOrbitAt (m n : ℕ) (a b : ℂ) (R : ℝ) (x : ℂ) : Prop :=
  closedUnionAt a b R ⊆ closure (orbitAt m n a b R R x)

/-- Existence of an infinite orbit in the physical seed domain. -/
def HasInfiniteAt (m n : ℕ) (a b : ℂ) (R : ℝ) (D : Set ℂ) : Prop :=
  ∃ x ∈ D, (orbitAt m n a b R R x).Infinite

/-- Infinitude for every seed in a nonempty physical domain. -/
def AllInfiniteAt (m n : ℕ) (a b : ℂ) (R : ℝ) (D : Set ℂ) : Prop :=
  D.Nonempty ∧ ∀ x ∈ D, (orbitAt m n a b R R x).Infinite

/-- Existence of a dense orbit in the physical seed domain. -/
def HasDenseAt (m n : ℕ) (a b : ℂ) (R : ℝ) (D : Set ℂ) : Prop :=
  ∃ x ∈ D, DenseOrbitAt m n a b R x

/-- Density for every seed in a nonempty physical domain. -/
def AllDenseAt (m n : ℕ) (a b : ℂ) (R : ℝ) (D : Set ℂ) : Prop :=
  D.Nonempty ∧ ∀ x ∈ D, DenseOrbitAt m n a b R x

theorem denseOrbitAt_iff (hab : a ≠ b) (m n : ℕ) (R : ℝ) (x : ℂ) :
    DenseOrbitAt m n a b R x ↔ DenseOrbit m n (2 * R / dist a b) (normalize hab x) := by
  rw [DenseOrbitAt, ← image_subset_image_iff (normalize hab).injective, image_closedUnionAt,
    normalize_closure, image_orbitAt_normalize]
  rfl

theorem hasInfiniteAt_iff (hab : a ≠ b) (m n : ℕ) (R : ℝ) (D : Set ℂ) :
    HasInfiniteAt m n a b R D ↔ HasInfinite m n (2 * R / dist a b) (normalize hab '' D) := by
  simp only [HasInfiniteAt, HasInfinite, exists_mem_image, infinite_orbitAt_iff hab]

theorem allInfiniteAt_iff (hab : a ≠ b) (m n : ℕ) (R : ℝ) (D : Set ℂ) :
    AllInfiniteAt m n a b R D ↔ AllInfinite m n (2 * R / dist a b) (normalize hab '' D) := by
  simp only [AllInfiniteAt, AllInfinite, image_nonempty, forall_mem_image, infinite_orbitAt_iff hab]

theorem hasDenseAt_iff (hab : a ≠ b) (m n : ℕ) (R : ℝ) (D : Set ℂ) :
    HasDenseAt m n a b R D ↔ HasDense m n (2 * R / dist a b) (normalize hab '' D) := by
  simp only [HasDenseAt, HasDense, exists_mem_image, denseOrbitAt_iff hab]

theorem allDenseAt_iff (hab : a ≠ b) (m n : ℕ) (R : ℝ) (D : Set ℂ) :
    AllDenseAt m n a b R D ↔ AllDense m n (2 * R / dist a b) (normalize hab '' D) := by
  simp only [AllDenseAt, AllDense, image_nonempty, forall_mem_image, denseOrbitAt_iff hab]

/-- The ambient closed union on the spin parameter space, allowing unequal radii. -/
noncomputable def spinUnion (p : SpinPair) : Set ℂ :=
  diskUnion (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)

/-- The locus where a universal orbit from the closed union is infinite. -/
def spinHasInfinite : Set SpinPair :=
  {p | ∃ x ∈ spinUnion p, (universalOrbit p x).Infinite}

/-- The locus where all universal orbits from the closed union are infinite. -/
def spinAllInfinite : Set SpinPair :=
  {p | (spinUnion p).Nonempty ∧ ∀ x ∈ spinUnion p, (universalOrbit p x).Infinite}

/-- The locus where a universal orbit from the closed union is dense there. -/
def spinHasDense : Set SpinPair :=
  {p | ∃ x ∈ spinUnion p, spinUnion p ⊆ closure (universalOrbit p x)}

/-- The locus where all universal orbits from the closed union are dense there. -/
def spinAllDense : Set SpinPair :=
  {p | (spinUnion p).Nonempty ∧ ∀ x ∈ spinUnion p, spinUnion p ⊆ closure (universalOrbit p x)}

variable {r : ℝ}

theorem spinUnion_encode (m n : ℕ) (hr : 0 ≤ r) :
    spinUnion (encode m r, encode n r) = closedUnion r := by
  simp only [spinUnion, norm_encode_sq _ hr]
  rfl

theorem mem_spinHasInfinite (m n : ℕ) (hr : 0 ≤ r) :
    (encode m r, encode n r) ∈ spinHasInfinite ↔ HasInfinite m n r (closedUnion r) := by
  simp only [spinHasInfinite, mem_ofPred_eq, spinUnion_encode _ _ hr,
    universalOrbit_encode _ _ hr hr, HasInfinite]

theorem mem_spinAllInfinite (m n : ℕ) (hr : 0 ≤ r) :
    (encode m r, encode n r) ∈ spinAllInfinite ↔ AllInfinite m n r (closedUnion r) := by
  simp only [spinAllInfinite, mem_ofPred_eq, spinUnion_encode _ _ hr,
    universalOrbit_encode _ _ hr hr, AllInfinite]

theorem mem_spinHasDense (m n : ℕ) (hr : 0 ≤ r) :
    (encode m r, encode n r) ∈ spinHasDense ↔ HasDense m n r (closedUnion r) := by
  simp only [spinHasDense, mem_ofPred_eq, spinUnion_encode _ _ hr,
    universalOrbit_encode _ _ hr hr, HasDense, DenseOrbit]

theorem mem_spinAllDense (m n : ℕ) (hr : 0 ≤ r) :
    (encode m r, encode n r) ∈ spinAllDense ↔ AllDense m n r (closedUnion r) := by
  simp only [spinAllDense, mem_ofPred_eq, spinUnion_encode _ _ hr,
    universalOrbit_encode _ _ hr hr, AllDense, DenseOrbit]

end TDCSG.Supercritical
