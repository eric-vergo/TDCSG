/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Basic
public import TDCSG.SmallRadii
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.Supercritical.Domains

/-!
# Points that can reach the closed overlap

Rotating the overlap about either center gives a compact invariant region.
Every orbit outside this region stays in a single finite rotation orbit or is fixed.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Supercritical

/-- The union of the images of the closed overlap under all powers of either turn. -/
noncomputable def activeCore (m n : ℕ) (r : ℝ) : Set ℂ :=
  {p | ∃ z ∈ overlap r, p ∈ rotOrbit m leftCenter z ∨ p ∈ rotOrbit n rightCenter z}

variable {m n k : ℕ} {r : ℝ} {p q c : ℂ}

private theorem compact_turns (k : ℕ) (c : ℂ) (r : ℝ) :
    IsCompact {p | ∃ z ∈ overlap r, p ∈ rotOrbit k c z} := by
  have he : {p | ∃ z ∈ overlap r, p ∈ rotOrbit k c z} =
      ⋃ i ∈ {i : ℕ | i ≤ k}, (rotation k c)^[i] '' overlap r := by
    ext x
    constructor
    · rintro ⟨z, hz, i, rfl⟩
      rcases eq_or_ne k 0 with rfl | hk
      · have h : rotation 0 c = id := funext (rotation_zero c)
        exact mem_iUnion₂.mpr ⟨0, by simp, z, hz, by simp [h]⟩
      refine mem_iUnion₂.mpr ⟨i % k, (Nat.mod_lt _ (Nat.pos_of_ne_zero hk)).le, z, hz, ?_⟩
      change (rotation k c)^[i % k] z = (rotation k c)^[i] z
      conv_rhs => rw [← Nat.mod_add_div i k]
      rw [Function.iterate_add_apply, Function.iterate_mul, iterate_rotation_self hk,
        Function.iterate_id]
      rfl
    · intro hx
      obtain ⟨i, -, z, hz, rfl⟩ := mem_iUnion₂.mp hx
      exact ⟨z, hz, i, rfl⟩
  rw [he]
  have hK : IsCompact (overlap r) := (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hc : Continuous (rotation k c) := (rotationIsometry k c).continuous
  exact (finite_le_nat k).isCompact_biUnion fun i _ ↦ hK.image (hc.iterate i)

/-- The active region is a finite union of compact rotated lenses. -/
theorem isCompact_activeCore (m n : ℕ) (r : ℝ) : IsCompact (activeCore m n r) := by
  convert (compact_turns m leftCenter r).union (compact_turns n rightCenter r) using 1
  ext x
  simp only [activeCore, mem_ofPred_eq, mem_union]
  aesop

theorem overlap_subset_activeCore (m n : ℕ) (r : ℝ) : overlap r ⊆ activeCore m n r :=
  fun z hz ↦ ⟨z, hz, Or.inl (mem_rotOrbit_self _ _ _)⟩

private theorem turn_in_disk (hp : p ∈ closedBall c r) (hq : q ∈ rotOrbit k c p) :
    q ∈ closedBall c r :=
  mem_closedBall.mpr ((dist_of_mem_rotOrbit hq).trans_le (mem_closedBall.mp hp))

theorem activeCore_subset_closedUnion (m n : ℕ) (r : ℝ) : activeCore m n r ⊆ closedUnion r := by
  rintro x ⟨z, hz, hx | hx⟩
  · exact Or.inl (turn_in_disk hz.1 hx)
  · exact Or.inr (turn_in_disk hz.2 hx)

private theorem preserves_core {k : ℕ} (c : ℂ)
    (h : ∀ z ∈ activeCore m n r, z ∈ closedBall c r → rotation k c z ∈ activeCore m n r) :
    diskPerm k c r ∈ preserving (activeCore m n r) := by
  have hp : ∃ i : ℕ, i ≠ 0 ∧ (diskRotation k c r)^[i] = id := by
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨1, one_ne_zero, by simp [diskRotation_zero]⟩
    · exact ⟨k, hk, iterate_diskRotation_self hk c r⟩
  obtain ⟨i, hi, he⟩ := hp
  apply mem_preserving_of_mapsTo hi he
  intro z hz
  rw [diskPerm_apply]
  by_cases hc : z ∈ closedBall c r
  · rw [diskRotation_of_mem hc]
    exact h z hz hc
  · rwa [diskRotation_of_notMem hc]

/-- Every orbit from the active core stays there, including at boundary contacts. -/
theorem orbit_subset_activeCore (hp : p ∈ activeCore m n r) :
    orbit m n r r p ⊆ activeCore m n r := by
  refine orbit_subset hp (preserves_core leftCenter ?_) (preserves_core rightCenter ?_)
  · rintro z ⟨x, hx, hz | hz⟩ h
    · exact ⟨x, hx, Or.inl (rotation_mem_rotOrbit hz)⟩
    · exact ⟨z, ⟨h, turn_in_disk hx.2 hz⟩, Or.inl (rotation_mem_rotOrbit (mem_rotOrbit_self _ _ _))⟩
  · rintro z ⟨x, hx, hz | hz⟩ h
    · exact ⟨z, ⟨turn_in_disk hx.1 hz, h⟩, Or.inr (rotation_mem_rotOrbit (mem_rotOrbit_self _ _ _))⟩
    · exact ⟨x, hx, Or.inr (rotation_mem_rotOrbit hz)⟩

private theorem turn_in_orbit (hg : diskPerm k c r ∈ GG m n r r)
    (hp : p ∈ closedBall c r) (hq : q ∈ rotOrbit k c p) : q ∈ orbit m n r r p := by
  obtain ⟨i, rfl⟩ := hq
  have ht : MapsTo (diskRotation k c r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hx ↦ apply_mem_orbit hg hx
  change (rotation k c)^[i] p ∈ orbit m n r r p
  rw [← iterate_diskRotation_of_mem hp]
  exact ht.iterate i (mem_orbit_self _ _ _ _ _)

/-- A seed is active exactly when its orbit meets the closed overlap. -/
theorem mem_activeCore_iff :
    p ∈ activeCore m n r ↔ ∃ z ∈ orbit m n r r p, z ∈ overlap r := by
  constructor
  · rintro ⟨z, hz, hp⟩
    have h : p ∈ orbit m n r r z := hp.elim
      (turn_in_orbit (permA_mem_GG m n r r) hz.1)
      (turn_in_orbit (permB_mem_GG m n r r) hz.2)
    exact ⟨z, (CriticalRadius.orbit_eq_of_mem h).symm.subset (mem_orbit_self _ _ _ _ _), hz⟩
  · rintro ⟨z, hz, hz'⟩
    exact orbit_subset_activeCore (overlap_subset_activeCore m n r hz')
      ((CriticalRadius.orbit_eq_of_mem hz).symm.subset (mem_orbit_self _ _ _ _ _))

/-- From radius two onward every point of the union is active for orders at least three. -/
theorem activeCore_eq_closedUnion (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : 2 ≤ r) :
    activeCore m n r = closedUnion r :=
  Subset.antisymm (activeCore_subset_closedUnion _ _ _)
    (fun _ hp ↦ mem_activeCore_iff.mpr (orbit_meets_overlap hm hn hr hp))

/-- Outside the active region an orbit consists precisely of the powers of the turns
whose disks contain the seed, together with the seed itself. -/
theorem orbit_eq_of_notMem_activeCore (hp : p ∉ activeCore m n r) :
    orbit m n r r p = {p} ∪ {z | p ∈ leftDisk r ∧ z ∈ rotOrbit m leftCenter p} ∪
      {z | p ∈ rightDisk r ∧ z ∈ rotOrbit n rightCenter p} := by
  let S := {p} ∪ {z | p ∈ leftDisk r ∧ z ∈ rotOrbit m leftCenter p} ∪
    {z | p ∈ rightDisk r ∧ z ∈ rotOrbit n rightCenter p}
  have hf : S.Finite := ((finite_singleton p).union ((finite_rotOrbit m leftCenter p).subset
    fun _ ↦ And.right)).union ((finite_rotOrbit n rightCenter p).subset fun _ h ↦ h.2)
  have hsub : S ⊆ orbit m n r r p := by
    rintro z ((rfl | ⟨h, hz⟩) | ⟨h, hz⟩)
    · exact mem_orbit_self _ _ _ _ _
    · exact turn_in_orbit (permA_mem_GG _ _ _ _) h hz
    · exact turn_in_orbit (permB_mem_GG _ _ _ _) h hz
  have hmiss {z : ℂ} (hz : z ∈ S) (h₁ : z ∈ leftDisk r) (h₂ : z ∈ rightDisk r) : False :=
    hp (mem_activeCore_iff.mpr ⟨z, hsub hz, h₁, h₂⟩)
  refine Subset.antisymm (orbit_subset (Or.inl (Or.inl rfl) : p ∈ S)
    (diskPerm_mem_preserving_of_finite hf ?_) (diskPerm_mem_preserving_of_finite hf ?_)) hsub
  · rintro z ((rfl | ⟨h, hz⟩) | ⟨h, hz⟩) hc
    · exact Or.inl (Or.inr ⟨hc, rotation_mem_rotOrbit (mem_rotOrbit_self _ _ _)⟩)
    · exact Or.inl (Or.inr ⟨h, rotation_mem_rotOrbit hz⟩)
    · exact (hmiss (Or.inr ⟨h, hz⟩) hc (turn_in_disk h hz)).elim
  · rintro z ((rfl | ⟨h, hz⟩) | ⟨h, hz⟩) hc
    · exact Or.inr ⟨hc, rotation_mem_rotOrbit (mem_rotOrbit_self _ _ _)⟩
    · exact (hmiss (Or.inl (Or.inr ⟨h, hz⟩)) (turn_in_disk h hz) hc).elim
    · exact Or.inr ⟨h, rotation_mem_rotOrbit hz⟩

theorem finite_orbit_of_notMem_activeCore (hp : p ∉ activeCore m n r) :
    (orbit m n r r p).Finite := by
  rw [orbit_eq_of_notMem_activeCore hp]
  exact ((finite_singleton p).union ((finite_rotOrbit m leftCenter p).subset
    fun _ ↦ And.right)).union ((finite_rotOrbit n rightCenter p).subset fun _ h ↦ h.2)

end TDCSG.Supercritical
