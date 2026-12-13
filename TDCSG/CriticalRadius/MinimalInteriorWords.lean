/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalInterior
public import TDCSG.CriticalRadius.OrbitRankGrowth
import TDCSG.CriticalRadius.FrameChord
import TDCSG.CriticalRadius.MinimalAvoidance

/-!
# Finite disk descriptions of bounded orbit reachability

The points from which a closed target can be reached within a fixed number of full moves form a
closed set. For a target given by intersecting finitely many disks with algebraic centers, the
set is a finite union of such intersections, with the same formula for every move radius.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

variable {n j : ℕ} {r : ℝ} {K U : Set ℂ}

/-- The seeds that reach a target within the given number of full moves. -/
def orbitWordHits (n : ℕ) (r : ℝ) (j : ℕ) (U : Set ℂ) : Set ℂ :=
  {p | ∃ q ∈ orbitWordBall n r j p, q ∈ U}

@[simp]
private theorem orbitWordHits_zero : orbitWordHits n r 0 U = U := by
  ext p
  simp [orbitWordHits, orbitWordBall]

private theorem orbitWordHits_succ :
    orbitWordHits n r (j + 1) U = orbitWordHits n r j U ∪
      orbitWordHits n r j (closedBall leftCenter r ∩ rotation n leftCenter ⁻¹' U) ∪
      orbitWordHits n r j (closedBall rightCenter r ∩ rotation n rightCenter ⁻¹' U) := by
  classical
  ext p
  change (∃ q ∈ orbitWordBall n r (j + 1) p, q ∈ U) ↔ _
  rw [orbitWordBall]
  have hstep (c : ℂ) {y : ℂ} (hy : y ∈ orbitWordBall n r j p)
      (hz : diskRotation n c r y ∈ U) :
      p ∈ orbitWordHits n r j U ∨
        p ∈ orbitWordHits n r j (closedBall c r ∩ rotation n c ⁻¹' U) := by
    by_cases h : y ∈ closedBall c r
    · exact Or.inr ⟨y, hy, h, by simpa only [mem_preimage, diskRotation_of_mem h] using hz⟩
    · exact Or.inl ⟨y, hy, by simpa only [diskRotation_of_notMem h] using hz⟩
  constructor
  · rintro ⟨z, hz, hzU⟩
    rcases Finset.mem_union.1 hz with hz | hz
    · rcases Finset.mem_union.1 hz with hz | hz
      · exact Or.inl (Or.inl ⟨z, hz, hzU⟩)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        exact Or.inl (hstep leftCenter hy hzU)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      rcases hstep rightCenter hy hzU with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  · rintro ((⟨y, hy, hyU⟩ | ⟨y, hy, hyC, hyU⟩) | ⟨y, hy, hyC, hyU⟩)
    · exact ⟨y, Finset.mem_union_left _ (Finset.mem_union_left _ hy), hyU⟩
    · refine ⟨genA n r y, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hy)), ?_⟩
      rwa [genA, diskRotation_of_mem hyC]
    · refine ⟨genB n r y, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy), ?_⟩
      rwa [genB, diskRotation_of_mem hyC]

/-- Reaching a closed target within a fixed number of full moves is a closed condition. -/
theorem isClosed_orbitWordHits (hU : IsClosed U) : IsClosed (orbitWordHits n r j U) := by
  induction j generalizing U with
  | zero => simpa using hU
  | succ j ih =>
    have hcont (c : ℂ) : Continuous (rotation n c) := (rotationIsometry n c).continuous
    rw [orbitWordHits_succ]
    exact ((ih hU).union (ih (isClosed_closedBall.inter (hU.preimage (hcont leftCenter))))).union
      (ih (isClosed_closedBall.inter (hU.preimage (hcont rightCenter))))

private theorem exists_finite_disk_formula_orbitWordHits_of_pred (hn : n ≠ 0)
    (P : Option ℝ → Prop) (hNone : P none) (A : Finset (ℂ × Option ℝ))
    (hA : ∀ b ∈ A, IsAlgebraic ℚ b.1 ∧ P b.2) :
    ∃ T : Finset (Finset (ℂ × Option ℝ)),
      (∀ B ∈ T, ∀ b ∈ B, IsAlgebraic ℚ b.1 ∧ P b.2) ∧
      ∀ s : ℝ, orbitWordHits n s j (⋂ b ∈ A, closedBall b.1 (b.2.getD s)) =
        ⋃ B ∈ T, ⋂ b ∈ B, closedBall b.1 (b.2.getD s) := by
  classical
  induction j generalizing A with
  | zero =>
    refine ⟨{A}, ?_, fun s ↦ ?_⟩
    · intro B hB
      exact (Finset.mem_singleton.1 hB).symm ▸ hA
    · simp [orbitWordHits_zero]
  | succ j ih =>
    let u := Letter.factor n .a
    have hu : u ^ n = 1 := exp_rotationAngle_pow_self hn
    have huAlg := isAlgebraic_of_pow_eq_one hn hu
    let pullback (c : ℂ) (b : ℂ × Option ℝ) : ℂ × Option ℝ :=
      ((b.1 - (c - u * c)) / u, b.2)
    let B (c : ℂ) := insert (c, none) (A.image (pullback c))
    have hB (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
        ∀ b ∈ B c, IsAlgebraic ℚ b.1 ∧ P b.2 := by
      have hcAlg := isAlgebraic_of_mem_centers hc
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨hcAlg, hNone⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨hdAlg, hdRadius⟩ := hA d hd
        refine ⟨?_, hdRadius⟩
        change IsAlgebraic ℚ ((d.1 - (c - u * c)) / u)
        rw [div_eq_mul_inv]
        exact (hdAlg.sub (hcAlg.sub (huAlg.mul hcAlg))).mul huAlg.inv
    have hpull (c x : ℂ) (b : ℂ × Option ℝ) :
        dist (rotation n c x) b.1 = dist x (pullback c b).1 := by
      rw [show rotation n c x = u * x + (c - u * c) from by
        simp only [rotation, u, Letter.factor]
        ring]
      exact dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one hu hn)
    have htests (c : ℂ) (s : ℝ) :
        closedBall c s ∩ rotation n c ⁻¹' (⋂ b ∈ A, closedBall b.1 (b.2.getD s)) =
          ⋂ b ∈ B c, closedBall b.1 (b.2.getD s) := by
      ext x
      simp only [B, mem_inter_iff, mem_preimage, mem_iInter, Finset.forall_mem_insert,
        Finset.forall_mem_image, mem_closedBall, hpull]
      rfl
    obtain ⟨T₀, hT₀, he₀⟩ := ih A hA
    obtain ⟨T₁, hT₁, he₁⟩ := ih (B leftCenter) (hB leftCenter (by simp))
    obtain ⟨T₂, hT₂, he₂⟩ := ih (B rightCenter) (hB rightCenter (by simp))
    refine ⟨T₀ ∪ T₁ ∪ T₂, ?_, fun s ↦ ?_⟩
    · intro S hS
      rcases Finset.mem_union.1 hS with hS | hS
      · rcases Finset.mem_union.1 hS with hS | hS
        · exact hT₀ S hS
        · exact hT₁ S hS
      · exact hT₂ S hS
    · rw [orbitWordHits_succ, htests, htests, he₀, he₁, he₂]
      ext x
      simp only [mem_union, mem_iUnion, Finset.mem_union]
      constructor
      · rintro ((⟨S, hS, hx⟩ | ⟨S, hS, hx⟩) | ⟨S, hS, hx⟩)
        · exact ⟨S, Or.inl (Or.inl hS), hx⟩
        · exact ⟨S, Or.inl (Or.inr hS), hx⟩
        · exact ⟨S, Or.inr hS, hx⟩
      · rintro ⟨S, (hS | hS) | hS, hx⟩
        · exact Or.inl (Or.inl ⟨S, hS, hx⟩)
        · exact Or.inl (Or.inr ⟨S, hS, hx⟩)
        · exact Or.inr ⟨S, hS, hx⟩

/-- Bounded reachability of a finite intersection of disks is a finite union of finite
intersections of disks. Each disk has algebraic center, and its radius is either fixed and
algebraic or is the move radius, encoded by `none`. The formula holds for every move radius. -/
theorem exists_finite_disk_formula_orbitWordHits (hn : n ≠ 0)
    (A : Finset (ℂ × Option ℝ))
    (hA : ∀ b ∈ A, IsAlgebraic ℚ b.1 ∧ ∀ a ∈ b.2, IsAlgebraic ℚ a) :
    ∃ T : Finset (Finset (ℂ × Option ℝ)),
      (∀ B ∈ T, ∀ b ∈ B, IsAlgebraic ℚ b.1 ∧ ∀ a ∈ b.2, IsAlgebraic ℚ a) ∧
      ∀ s : ℝ, orbitWordHits n s j (⋂ b ∈ A, closedBall b.1 (b.2.getD s)) =
        ⋃ B ∈ T, ⋂ b ∈ B, closedBall b.1 (b.2.getD s) :=
  exists_finite_disk_formula_orbitWordHits_of_pred hn (fun b ↦ ∀ a ∈ b, IsAlgebraic ℚ a)
    (by simp) A hA

/-- If the target disks all have the move radius, every disk in the reachability formula can
have that radius. -/
theorem exists_finite_disk_formula_orbitWordHits_uniform_radius (hn : n ≠ 0)
    (A : Finset ℂ) (hA : ∀ a ∈ A, IsAlgebraic ℚ a) :
    ∃ T : Finset (Finset ℂ), (∀ B ∈ T, ∀ b ∈ B, IsAlgebraic ℚ b) ∧
      ∀ s : ℝ, orbitWordHits n s j (⋂ a ∈ A, closedBall a s) =
        ⋃ B ∈ T, ⋂ b ∈ B, closedBall b s := by
  classical
  let C := A.image fun a ↦ (a, (none : Option ℝ))
  have hC : ∀ b ∈ C, IsAlgebraic ℚ b.1 ∧ b.2 = none := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨hA a ha, rfl⟩
  obtain ⟨T, hT, he⟩ := exists_finite_disk_formula_orbitWordHits_of_pred (j := j) hn
    (· = none) rfl C hC
  let F (B : Finset (ℂ × Option ℝ)) := B.image Prod.fst
  refine ⟨T.image F, ?_, fun s ↦ ?_⟩
  · intro B hB b hb
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hb
    exact (hT S hS d hd).1
  · have hinput : (⋂ a ∈ A, closedBall a s) = ⋂ b ∈ C, closedBall b.1 (b.2.getD s) := by
      ext x
      simp only [C, mem_iInter, Finset.forall_mem_image, Option.getD_none]
    have houtput (B : Finset (ℂ × Option ℝ)) (hB : B ∈ T) :
        (⋂ b ∈ B, closedBall b.1 (b.2.getD s)) = ⋂ a ∈ F B, closedBall a s := by
      ext x
      simp only [F, mem_iInter, Finset.forall_mem_image]
      exact forall₂_congr fun b hb ↦ by rw [(hT B hB b hb).2, Option.getD_none]
    rw [hinput, he s]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨B, hB, hx⟩
      exact ⟨F B, Finset.mem_image_of_mem _ hB, houtput B hB ▸ hx⟩
    · rintro ⟨S, hS, hx⟩
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hS
      exact ⟨B, hB, (houtput B hB).symm ▸ hx⟩

private theorem exists_algebraic_dist_lt_lt_dist {p x : ℂ} (hx : x ≠ p) (hr : 0 < r) :
    ∃ a : ℂ, IsAlgebraic ℚ a ∧ dist p a < r ∧ r < dist x a := by
  let d := dist x p
  have hd : 0 < d := dist_pos.2 hx
  let δ := min r d / 2
  have hδ : 0 < δ := half_pos (lt_min hr hd)
  have hδr : δ < r := (half_lt_self (lt_min hr hd)).trans_le (min_le_left _ _)
  have hδd : δ < d := (half_lt_self (lt_min hr hd)).trans_le (min_le_right _ _)
  let t := (r - δ) / d
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hδr.le) hd.le
  have htd : t * d = r - δ := div_mul_cancel₀ _ hd.ne'
  let c := p + t • (p - x)
  have hnorm : ‖p - x‖ = d := by rw [← dist_eq_norm, dist_comm]
  have hpc : dist p c < r := by
    rw [dist_comm, dist_eq_norm, show c - p = t • (p - x) by simp [c], norm_smul,
      Real.norm_of_nonneg ht, hnorm, htd]
    linarith
  have hxc : r < dist x c := by
    have hcx : c - x = (1 + t) • (p - x) := by
      change p + t • (p - x) - x = (1 + t) • (p - x)
      rw [add_smul, one_smul]
      abel
    rw [dist_comm, dist_eq_norm, hcx, norm_smul, Real.norm_of_nonneg (by positivity), hnorm,
      add_mul, one_mul, htd]
    linarith
  obtain ⟨a, ha, hnear⟩ := exists_algebraic_near c
    (lt_min (sub_pos.2 hpc) (sub_pos.2 hxc))
  rw [← dist_eq_norm] at hnear
  exact ⟨a, ha, (dist_triangle p c a).trans_lt (by
    rw [dist_comm c a]
    linarith [hnear.trans_le (min_le_left _ _)]),
    by linarith [dist_triangle x a c, hnear.trans_le (min_le_right _ _)]⟩

/-- Each neighborhood of a point contains a finite intersection of disks of any given positive
radius with algebraic centers and with the point in its interior. -/
theorem exists_finite_algebraic_disk_inter_subset {p : ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hr : 0 < r) :
    ∃ A : Finset ℂ, (∀ a ∈ A, IsAlgebraic ℚ a) ∧
      p ∈ interior (⋂ a ∈ A, closedBall a r) ∧ (⋂ a ∈ A, closedBall a r) ⊆ U := by
  classical
  obtain ⟨a₀, hAlg₀, ha₀⟩ := exists_algebraic_near p hr
  have hp₀ : p ∈ ball a₀ r := by rwa [mem_ball, dist_comm, dist_eq_norm]
  let E := closedBall a₀ r \ U
  let C := {a : ℂ | IsAlgebraic ℚ a ∧ p ∈ ball a r}
  let V (a : C) := (closedBall (a : ℂ) r)ᶜ
  have hcover : E ⊆ ⋃ a, V a := by
    intro x hx
    have hxp : x ≠ p := fun h ↦ hx.2 (h.symm ▸ hp)
    obtain ⟨a, ha, hpa, hxa⟩ := exists_algebraic_dist_lt_lt_dist hxp hr
    exact mem_iUnion.2 ⟨⟨a, ha, mem_ball.2 hpa⟩, fun hz ↦ hxa.not_ge (mem_closedBall.1 hz)⟩
  have hE : IsCompact E := (isCompact_closedBall a₀ r).diff hU
  obtain ⟨T, hT⟩ := hE.elim_finite_subcover V (fun _ ↦ isClosed_closedBall.isOpen_compl) hcover
  let A := insert a₀ (T.image Subtype.val)
  have ha (a : ℂ) (ha : a ∈ A) : IsAlgebraic ℚ a ∧ p ∈ ball a r := by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact ⟨hAlg₀, hp₀⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 ha
      exact a.2
  refine ⟨A, fun a hab ↦ (ha a hab).1, ?_, ?_⟩
  · refine interior_maximal (t := ⋂ a ∈ A, ball a r) ?_
      (isOpen_biInter_finset fun _ _ ↦ isOpen_ball) (mem_iInter₂.2 fun a hab ↦ (ha a hab).2)
    intro x hx
    exact mem_iInter₂.2 fun a hab ↦ ball_subset_closedBall (mem_iInter₂.1 hx a hab)
  · intro x hx
    by_contra h
    have hxE : x ∈ E := ⟨mem_iInter₂.1 hx a₀ (Finset.mem_insert_self _ _), h⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT hxE)
    exact hxa (mem_iInter₂.1 hx (a : ℂ) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)))

/-- A target with nonempty interior contained in the interior of a minimal strict set describes
the entire set by uniformly bounded full reachability. -/
theorem IsMinimalStrictSet.exists_eq_orbitWordHits (hK : IsMinimalStrictSet n r K)
    (hr : ¬ IsAlgebraic ℚ r) (hne : (interior U).Nonempty)
    (hsub : U ⊆ interior K) : ∃ j : ℕ, orbitWordHits n r j U = K := by
  obtain ⟨a, ha⟩ := hne
  have hInt : (interior K).Nonempty := ⟨a, hsub (interior_subset ha)⟩
  have hne' : (K ∩ interior U).Nonempty := ⟨a, interior_subset (hsub (interior_subset ha)), ha⟩
  obtain ⟨j, M, t, ht, hhits⟩ := hK.exists_uniform_orbitWordBall_hit isOpen_interior hne'
  refine ⟨j, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨y, hy, hyU⟩
    have hyx := orbitWordBall_subset_orbit n r j x hy
    have hxy : x ∈ orbit n n r r y := (orbit_eq_of_mem hyx).symm ▸ mem_orbit_self n n r r x
    exact hK.orbit_subset hInt hr (interior_subset (hsub hyU)) hxy
  · intro x hx
    have hcard : (M : ℕ∞) < (orbit n n r r x).encard := by
      rw [(hK.infinite x hx).encard_eq]
      exact ENat.natCast_lt_top _
    obtain ⟨y, hy, hyU⟩ := hhits r ⟨ht.le, le_rfl⟩ x (hK.orbit_subset hInt hr hx) hcard
    exact ⟨y, hy, interior_subset hyU⟩

/-- A minimal strict set with nonempty interior at a transcendental radius is the set of seeds
that reach a finite intersection of disks of the move radius in uniformly bounded full moves. -/
theorem IsMinimalStrictSet.exists_eq_orbitWordHits_disk_inter (hK : IsMinimalStrictSet n r K)
    (hInt : (interior K).Nonempty) (hr : ¬ IsAlgebraic ℚ r) :
    ∃ A : Finset ℂ, (∀ a ∈ A, IsAlgebraic ℚ a) ∧
      (interior (⋂ a ∈ A, closedBall a r)).Nonempty ∧
      (⋂ a ∈ A, closedBall a r) ⊆ interior K ∧
      ∃ j : ℕ, orbitWordHits n r j (⋂ a ∈ A, closedBall a r) = K := by
  obtain ⟨p, hp⟩ := hInt
  have hrpos := zero_lt_one.trans_le (one_le_of_mem_infiniteRadii
    (infinite_GG_of_infinite_orbit (hK.infinite p (interior_subset hp))))
  obtain ⟨A, hA, hne, hsub⟩ := exists_finite_algebraic_disk_inter_subset isOpen_interior hp hrpos
  exact ⟨A, hA, ⟨p, hne⟩, hsub, hK.exists_eq_orbitWordHits hr ⟨p, hne⟩ hsub⟩

/-- Any closed disk of positive radius in the interior gives a bounded reachability
description of the minimal strict set at a transcendental radius. -/
theorem IsMinimalStrictSet.exists_eq_orbitWordHits_closedBall
    (hK : IsMinimalStrictSet n r K) (hr : ¬ IsAlgebraic ℚ r)
    {a : ℂ} {ε : ℝ} (hε : 0 < ε) (hsub : closedBall a ε ⊆ interior K) :
    ∃ j : ℕ, orbitWordHits n r j (closedBall a ε) = K :=
  hK.exists_eq_orbitWordHits hr
    ⟨a, ball_subset_interior_closedBall (mem_ball_self hε)⟩ hsub

end TDCSG.CriticalRadius

end
