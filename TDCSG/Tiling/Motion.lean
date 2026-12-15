/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.Rhombs
public import TDCSG.CriticalRadius.Basic
import TDCSG.Physics.Exterior
import TDCSG.Walls.StarLowerAffine

/-!
# Transporting closed tiles by disk rotations

A disk rotation can remove a limit point of the fixed exterior part of a tile.
This happens at a single corner of a fivefold rhomb. A word with uniform disk
tests on a region acts there by a single isometry. At order five this transports
every rhomb in the region to a placement in the same palette.
-/

@[expose] public section

open DiscreteTiling Metric

namespace TDCSG.Tiling.Motion

open Five Five.Label Rhombs

variable {S : Set ℂ} {n : ℕ} {c : ℂ} {r : ℝ} {w : List Letter}

theorem image_diskRotation (n : ℕ) (c : ℂ) (r : ℝ) (S : Set ℂ) :
    diskRotation n c r '' S =
      rotation n c '' (S ∩ closedBall c r) ∪ (S \ closedBall c r) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h : x ∈ closedBall c r
    · exact .inl ⟨x, ⟨hx, h⟩, (diskRotation_of_mem h).symm⟩
    · rw [diskRotation_of_notMem h]
      exact .inr ⟨hx, h⟩
  · rintro (⟨x, ⟨hx, h⟩, rfl⟩ | ⟨hy, h⟩)
    · exact ⟨x, hx, diskRotation_of_mem h⟩
    · exact ⟨y, hy, diskRotation_of_notMem h⟩

/-- Closedness survives exactly when the rotated part contains every limit of
the fixed part that lies in the disk. -/
theorem isClosed_image_diskRotation_iff (hS : IsClosed S) :
    IsClosed (diskRotation n c r '' S) ↔
      closure (S \ closedBall c r) ∩ closedBall c r ⊆ rotation n c '' (S ∩ closedBall c r) := by
  rw [image_diskRotation]
  constructor
  · intro h x hx
    exact (closure_minimal Set.subset_union_right h hx.1).resolve_right fun he ↦ he.2 hx.2
  · intro h
    have hi : IsClosed (rotation n c '' (S ∩ closedBall c r)) :=
      (rotationIsometry n c).toHomeomorph.isClosedMap _ (hS.inter isClosed_closedBall)
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm ?_ subset_closure
    rw [closure_union, hi.closure_eq]
    refine Set.union_subset Set.subset_union_left fun x hx ↦ ?_
    by_cases hd : x ∈ closedBall c r
    · exact .inl (h ⟨hx, hd⟩)
    · exact .inr ⟨closure_minimal Set.sdiff_subset hS hx, hd⟩

/-- A unit rhomb meeting the closed left unit disk at its base vertex. -/
noncomputable def tangent : PlacedTile palette :=
  ⟨⟨(0, 1), by decide⟩, ⟦Multiplicative.ofAdd (0 : ℂ)⟧⟩

theorem coe_tangent : (tangent : Set ℂ) = gridRhomb 0 0 1 :=
  coe_translate 0 ⟨(0, 1), by decide⟩

theorem tangent_inter_leftDisk : (tangent : Set ℂ) ∩ leftDisk 1 = {0} := by
  have hS : (tangent : Set ℂ) ⊆ {z : ℂ | 0 ≤ z.re} := by
    rw [coe_tangent]
    apply convexHull_min _ (convex_halfSpace_ge Complex.reLm.isLinear 0)
    intro z hz
    change 0 ≤ z.re
    simp only [rhombVertices, dir_zero, zero_add, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp [show dir 1 = zeta from pow_one zeta, re_zeta] <;> linarith [Real.one_lt_goldenRatio]
  ext z
  constructor
  · rintro ⟨hz, hd⟩
    have h : 0 ≤ z.re := hS hz
    rw [leftDisk, leftCenter, mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hd
    have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im] at hs
    apply Set.mem_singleton_iff.mpr
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg z.im]
  · rintro rfl
    rw [coe_tangent]
    exact ⟨subset_convexHull ℝ _ (by simp [rhombVertices]),
      by simp [leftDisk, leftCenter, mem_closedBall]⟩

theorem zero_mem_closure_tangent_sdiff :
    (0 : ℂ) ∈ closure ((tangent : Set ℂ) \ leftDisk 1) := by
  have h₀ : (0 : ℂ) ∈ (tangent : Set ℂ) := by
    rw [coe_tangent]
    exact subset_convexHull ℝ _ (by simp [rhombVertices])
  have h₁ : (1 : ℂ) ∈ (tangent : Set ℂ) := by
    rw [coe_tangent]
    exact subset_convexHull ℝ _ (by simp [rhombVertices])
  refine closure_mono (s := openSegment ℝ (0 : ℂ) 1) ?_
    (segment_subset_closure_openSegment (left_mem_segment ..))
  intro z hz
  have ht := (Rhombs.convex tangent).segment_subset h₀ h₁ (openSegment_subset_segment _ _ _ hz)
  refine ⟨ht, fun hd ↦ ?_⟩
  have he : z ∈ (tangent : Set ℂ) ∩ leftDisk 1 := ⟨ht, hd⟩
  rw [tangent_inter_leftDisk, Set.mem_singleton_iff] at he
  subst z
  exact zero_ne_one (left_mem_openSegment_iff.mp hz)

/-- The corner at zero moves while the rest of its outgoing edge stays fixed. -/
theorem not_isClosed_image_tangent (hn : 1 < n) :
    ¬ IsClosed (genA n 1 '' (tangent : Set ℂ)) := by
  intro h
  have he := (isClosed_image_diskRotation_iff (n := n) (c := leftCenter) (r := 1)
    (Rhombs.isCompact tangent).isClosed).mp h
  have hm : (0 : ℂ) ∈ rotation n leftCenter '' ((tangent : Set ℂ) ∩ leftDisk 1) :=
    he ⟨zero_mem_closure_tangent_sdiff, by simp [leftCenter, mem_closedBall]⟩
  rw [tangent_inter_leftDisk, Set.image_singleton, Set.mem_singleton_iff,
    rotation, leftCenter, zero_sub, neg_neg, mul_one, Complex.exp_neg] at hm
  apply (Complex.isPrimitiveRoot_exp n (by omega)).ne_one hn
  apply inv_eq_one.mp
  exact neg_add_eq_zero.mp hm.symm |>.symm

/-- No placement in the palette represents the resulting pointwise image. -/
theorem image_tangent_ne (hn : 1 < n) (q : PlacedTile palette) :
    genA n 1 '' (tangent : Set ℂ) ≠ (q : Set ℂ) := by
  intro he
  exact not_isClosed_image_tangent hn (he.symm ▸ (Rhombs.isCompact q).isClosed)

/-- Before each letter, the whole region has the same answer to that letter's
disk test along the actual trajectory. Boundary points count as inside. -/
def UniformTests (n : ℕ) (r : ℝ) (w : List Letter) (S : Set ℂ) : Prop :=
  ∀ (u : List Letter) (l : Letter) (v : List Letter), w = u ++ l :: v →
    applyWord n r u '' S ⊆ closedBall l.center r ∨
      Disjoint (applyWord n r u '' S) (closedBall l.center r)

private theorem perm_eq_of_outside {l : Letter} {x : ℂ} (hx : x ∉ closedBall l.center r) :
    l.perm n r x = x := by
  have h : diskPerm n l.center r x = x := diskRotation_of_notMem hx
  cases l
  · exact h
  · exact Equiv.Perm.inv_eq_iff_eq.mpr h.symm
  · exact h
  · exact Equiv.Perm.inv_eq_iff_eq.mpr h.symm

/-- Deleting the inactive letters works simultaneously for all points of the region. -/
theorem UniformTests.exists_isometry (h : UniformTests n r w S) :
    ∃ v : List Letter, v.Sublist w ∧ Set.EqOn (applyWord n r w) (globalWord n v) S ∧
      Isometry (globalWord n v) := by
  induction w generalizing S with
  | nil => exact ⟨[], List.Sublist.refl _, fun _ _ ↦ rfl, Exterior.isometry_global _ _⟩
  | cons l w ih =>
    have ht : UniformTests n r w (l.perm n r '' S) := by
      intro u m v hu
      rw [Set.image_image]
      exact h (l :: u) m v (by rw [hu]; rfl)
    obtain ⟨v, hv, he, -⟩ := ih ht
    have he' (x : ℂ) (hx : x ∈ S) :
        applyWord n r (l :: w) x = globalWord n v (l.perm n r x) :=
      he (Set.mem_image_of_mem _ hx)
    rcases h [] l w rfl with hi | ho
    · refine ⟨l :: v, hv.cons_cons _, ?_, Exterior.isometry_global _ _⟩
      intro x hx
      have hm : x ∈ closedBall l.center r := hi ⟨x, hx, rfl⟩
      rw [he' x hx, Letter.perm_apply_of_mem hm, globalWord]
    · refine ⟨v, hv.cons _, ?_, Exterior.isometry_global _ _⟩
      intro x hx
      have hm : x ∉ closedBall l.center r := Set.disjoint_left.mp ho ⟨x, hx, rfl⟩
      rw [he' x hx, perm_eq_of_outside hm]

theorem UniformTests.isCompact_image (h : UniformTests n r w S) (hS : IsCompact S) :
    IsCompact (applyWord n r w '' S) := by
  obtain ⟨v, -, he, hi⟩ := h.exists_isometry
  rw [he.image_eq]
  exact hS.image hi.continuous

/-- An unrestricted fivefold word shifts both direction indices by the same amount
on a closed rhomb and on its corner set. -/
theorem globalWord_image_gridRhomb (w : List Letter) :
    ∃ d : Fin 5, ∀ (z : ℂ) (i j : Fin 5),
      globalWord 5 w '' gridRhomb z i j = gridRhomb (globalWord 5 w z) (d + i) (d + j) ∧
      globalWord 5 w '' rhombVertices z i j = rhombVertices (globalWord 5 w z) (d + i) (d + j) := by
  obtain ⟨d, a, -, he, -⟩ := globalWord_affine_bound w
  let f : ℂ →ᵃ[ℝ] ℂ := (LinearMap.mulLeft ℝ (dir d)).toAffineMap + AffineMap.const ℝ ℂ (proj a)
  have hf : globalWord 5 w = f := funext he
  have h (x : ℂ) (k : Fin 5) : f (x + dir k) = f x + dir (d + k) := by
    rw [← hf, he, he, dir_add]
    ring
  refine ⟨d, fun z i j ↦ ?_⟩
  rw [hf, gridRhomb, gridRhomb, f.image_convexHull]
  simp only [rhombVertices, Set.image_insert_eq, Set.image_singleton, h, and_self]

/-- The four-corner test still detects a transported rhomb among the transported sites.
Uniformity is only needed on the rhomb, even when the site set is larger. -/
theorem UniformTests.image_mem_rhombTiles (h : UniformTests 5 r w S) {U T : Set ℂ}
    (ht : T ∈ rhombTiles U) (hs : T ⊆ S) :
    applyWord 5 r w '' T ∈ rhombTiles (applyWord 5 r w '' U) := by
  obtain ⟨v, -, he, -⟩ := h.exists_isometry
  obtain ⟨d, hd⟩ := globalWord_image_gridRhomb v
  obtain ⟨z, i, j, hij, hu, rfl⟩ := ht
  obtain ⟨hT, hV⟩ := hd z i j
  refine ⟨globalWord 5 v z, d + i, d + j, fun h ↦ hij (add_left_cancel h), ?_,
    (he.mono hs).image_eq.trans hT⟩
  have hv : rhombVertices z i j ⊆ S := (subset_convexHull ℝ _).trans hs
  rw [← hV, ← (he.mono hv).image_eq]
  exact Set.image_mono hu

/-- Every fivefold placement inside a region with uniform tests moves to a placement
of the same palette. -/
theorem UniformTests.image_placement (h : UniformTests 5 r w S) (p : PlacedTile palette)
    (hp : (p : Set ℂ) ⊆ S) :
    ∃ q : PlacedTile palette, applyWord 5 r w '' (p : Set ℂ) = (q : Set ℂ) := by
  obtain ⟨z, hz⟩ := exists_base p
  have ht : (p : Set ℂ) ∈ rhombTiles (rhombVertices z p.index.1.1 p.index.1.2) :=
    ⟨_, _, _, p.index.2.ne, Set.Subset.rfl, hz⟩
  obtain ⟨q, hq⟩ := exists_placement ⟨_, h.image_mem_rhombTiles ht hp⟩
  exact ⟨q, hq.symm⟩

/-- The same rhomb that loses a corner at radius one moves rigidly for radii at least three. -/
theorem image_tangent_of_three_le (hr : 3 ≤ r) :
    ∃ q : PlacedTile palette, genA 5 r '' (tangent : Set ℂ) = (q : Set ℂ) := by
  have h : UniformTests 5 r [.a] (tangent : Set ℂ) := by
    intro u l v hw
    cases u with
    | cons _ _ => simp at hw
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      left
      rintro _ ⟨x, hx, rfl⟩
      rw [coe_tangent] at hx
      have hx' := mem_closedBall.mp (gridRhomb_subset_closedBall _ _ _ hx)
      change x ∈ closedBall leftCenter r
      rw [mem_closedBall]
      exact (dist_triangle x 0 leftCenter).trans (by simpa [leftCenter] using
        (show dist x 0 + 1 ≤ r by linarith))
  exact h.image_placement tangent Set.Subset.rfl

end TDCSG.Tiling.Motion

end
