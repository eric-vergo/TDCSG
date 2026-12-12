/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk
public import TDCSG.CriticalRadius.LensBranch

/-!
# Three reflections on the normalized lens

An equal-order, equal-radius two-disk group is infinite exactly when the graph of
three reflections restricted to the intersection of three disks has an infinite
component. The physical point corresponding to the normalized coordinate `z` is
`2 * z - 1`, so the three disks have radius `r / 2` for a physical radius `r`.
-/

@[expose] public section

open Complex Function Metric Relation Set
open scoped ComplexConjugate

namespace TDCSG

/-- Reachability using `E` only between points of `S`. The empty path is available at
any point. -/
def ReachOn {α : Type*} (S : Set α) (E : α → α → Prop) : α → α → Prop :=
  ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ E x y)

/-- A path starting in the restricted set stays in it. -/
theorem ReachOn.mem {α : Type*} {S : Set α} {E : α → α → Prop} {x y : α}
    (h : ReachOn S E x y) (hx : x ∈ S) : y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hstep _ => exact hstep.2.1

namespace CriticalRadius.ThreeReflections

open FoldedWalk (physical zeta)

/-- The lens in normalized coordinates, for physical radius `r`. -/
def lens (r : ℝ) : Set ℂ := {z | ‖z‖ ≤ r / 2 ∧ ‖1 - z‖ ≤ r / 2}

/-- The part of the normalized lens from which the reflection `B` stays in the lens. -/
noncomputable def region (n : ℕ) (r : ℝ) : Set ℂ :=
  lens r ∩ {z | ‖zeta n - z‖ ≤ r / 2}

/-- Reflection in the perpendicular bisector of the interval from `0` to `1`. -/
def A (z : ℂ) : ℂ := 1 - conj z

/-- Reflection in the bisector of the directions `1` and `ζ`, using angle `π / n`. -/
noncomputable def B (n : ℕ) (z : ℂ) : ℂ := zeta n * conj z

/-- Reflection in the real axis. -/
def C (z : ℂ) : ℂ := conj z

/-- The half-turn about `1 / 2`. -/
def D (z : ℂ) : ℂ := 1 - z

/-- A step by one of the reflections `A`, `B`, or `C`. -/
noncomputable def Step (n : ℕ) (x y : ℂ) : Prop := y = A x ∨ y = B n x ∨ y = C x

/-- A step by one of `A`, `B`, `C`, or the half-turn `D`. -/
noncomputable def FourStep (n : ℕ) (x y : ℂ) : Prop := Step n x y ∨ y = D x

@[simp]
private theorem A_apply_A (z : ℂ) : A (A z) = z := by
  simp [A]

@[simp]
private theorem C_apply_C (z : ℂ) : C (C z) = z := conj_conj z

@[simp]
private theorem D_apply_D (z : ℂ) : D (D z) = z := sub_sub_cancel _ _

private theorem norm_zeta (n : ℕ) : ‖zeta n‖ = 1 := Letter.norm_factor n .aInv

private theorem zeta_mul_conj (n : ℕ) : zeta n * conj (zeta n) = 1 := by
  rw [Complex.mul_conj', norm_zeta, ofReal_one, one_pow]

@[simp]
private theorem B_apply_B (n : ℕ) (z : ℂ) : B n (B n z) = z := by
  simp only [B, map_mul, conj_conj, ← mul_assoc, zeta_mul_conj, one_mul]

/-- The reflection `B` preserves the norm. -/
theorem norm_B (n : ℕ) (z : ℂ) : ‖B n z‖ = ‖z‖ := by
  simp only [B, norm_mul, norm_zeta, one_mul, norm_conj]

/-- The reflection `B` preserves distance. -/
theorem dist_B (n : ℕ) (x y : ℂ) : dist (B n x) (B n y) = dist x y := by
  simp only [dist_eq_norm, B, ← mul_sub, ← map_sub, norm_mul, norm_zeta, one_mul, norm_conj]

/-- Every vertex has at most three neighbors under `Step`. -/
theorem finite_step_neighbors (n : ℕ) (x : ℂ) : {y | Step n x y}.Finite :=
  ((finite_singleton (C x)).insert (B n x)).insert (A x)

/-- Every vertex has at most four neighbors under `FourStep`. -/
theorem finite_fourStep_neighbors (n : ℕ) (x : ℂ) : {y | FourStep n x y}.Finite :=
  ((finite_step_neighbors n x).insert (D x)).subset fun _ hy ↦ hy.symm

/-- Each of the three reflections is an involution. -/
theorem step_symmetric (n : ℕ) : Std.Symm (Step n) where
  symm := by
    rintro x y (rfl | rfl | rfl)
    · exact .inl (A_apply_A x).symm
    · exact .inr (.inl (B_apply_B n x).symm)
    · exact .inr (.inr (C_apply_C x).symm)

/-- The four moves all reverse themselves. -/
theorem fourStep_symmetric (n : ℕ) : Std.Symm (FourStep n) where
  symm := by
    rintro x y (h | rfl)
    · exact .inl ((step_symmetric n).symm x y h)
    · exact .inr (D_apply_D x).symm

private theorem physical_D (z : ℂ) : physical (D z) = -physical z := by
  unfold physical D
  ring

private theorem D_mem_lens {r : ℝ} {z : ℂ} (hz : z ∈ lens r) : D z ∈ lens r := by
  exact ⟨hz.2, by simpa only [D, sub_sub_cancel] using hz.1⟩

private theorem C_mem_lens {r : ℝ} {z : ℂ} (hz : z ∈ lens r) : C z ∈ lens r := by
  refine ⟨by simpa only [C, norm_conj] using hz.1, ?_⟩
  change ‖1 - conj z‖ ≤ r / 2
  rw [show 1 - conj z = conj (1 - z) by simp, norm_conj]
  exact hz.2

private theorem A_mem_lens {r : ℝ} {z : ℂ} (hz : z ∈ lens r) : A z ∈ lens r :=
  D_mem_lens (C_mem_lens hz)

/-- Membership in the normalized lens is equivalent to membership in both physical disks. -/
theorem physical_mem_lens {r : ℝ} {z : ℂ} :
    physical z ∈ leftDisk r ∩ rightDisk r ↔ z ∈ lens r := by
  have hright : physical z ∈ rightDisk r ↔ physical (D z) ∈ leftDisk r := by
    rw [physical_D]
    change dist (physical z) 1 ≤ r ↔ dist (-physical z) (-1) ≤ r
    rw [dist_neg_neg]
  simp only [mem_inter_iff, hright, FoldedWalk.physical_mem_leftDisk]
  rfl

/-- In the lens, the domain of `B` is the intersection of the three normalized disks. -/
theorem mem_region_iff {n : ℕ} {r : ℝ} {z : ℂ} :
    z ∈ region n r ↔ z ∈ lens r ∧ B n z ∈ lens r := by
  have hB : 1 - B n z = zeta n * conj (zeta n - z) := by
    simp only [B, map_sub, mul_sub, zeta_mul_conj]
  change (z ∈ lens r ∧ ‖zeta n - z‖ ≤ r / 2) ↔
    z ∈ lens r ∧ (‖zeta n * conj z‖ ≤ r / 2 ∧ ‖1 - B n z‖ ≤ r / 2)
  simp only [hB, norm_mul, norm_zeta, one_mul, norm_conj]
  exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

/-- The intersection of the three disks is invariant under `B`. -/
theorem mapsTo_B_region (n : ℕ) (r : ℝ) : MapsTo (B n) (region n r) (region n r) := by
  intro z hz
  obtain ⟨hzL, hBzL⟩ := mem_region_iff.1 hz
  exact mem_region_iff.2 ⟨hBzL, by simpa only [B_apply_B] using hzL⟩

private theorem norm_sub_C_le {a z : ℂ} (h : a.im * z.im ≤ 0) :
    ‖a - C z‖ ≤ ‖a - z‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
  simp only [← normSq_eq_norm_sq, normSq_apply, C, sub_re, conj_re, sub_im, conj_im]
  nlinarith only [h]

private theorem C_mem_region_of_im_mul_nonpos {n : ℕ} {r : ℝ} {z : ℂ}
    (hz : z ∈ region n r) (h : (zeta n).im * z.im ≤ 0) : C z ∈ region n r :=
  ⟨C_mem_lens hz.1, (norm_sub_C_le h).trans hz.2⟩

private theorem reachOn_D {n : ℕ} {r : ℝ} {z : ℂ}
    (hz : z ∈ region n r) (hDz : D z ∈ region n r) :
    ReachOn (region n r) (Step n) z (D z) := by
  by_cases h : (zeta n).im * z.im ≤ 0
  · have hCz := C_mem_region_of_im_mul_nonpos hz h
    exact .tail (.single ⟨hz, hCz, .inr (.inr rfl)⟩)
      ⟨hCz, hDz, .inl (by simp [A, C, D])⟩
  · have him : (zeta n).im * (D z).im ≤ 0 := by
      simpa [D] using (neg_nonpos.mpr (le_of_not_ge h))
    have hAz : A z ∈ region n r := by
      simpa only [A, C, D, map_sub, map_one] using C_mem_region_of_im_mul_nonpos hDz him
    exact .tail (.single ⟨hz, hAz, .inl rfl⟩)
      ⟨hAz, hDz, .inr (.inr (by simp [A, C, D]))⟩

/-- The three- and four-move paths have exactly the same reachable endpoints in the region. -/
theorem reachOn_fourStep_iff {n : ℕ} {r : ℝ} {x y : ℂ} :
    ReachOn (region n r) (FourStep n) x y ↔ ReachOn (region n r) (Step n) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨hu, hv, h | rfl⟩ := hstep
      · exact ih.tail ⟨hu, hv, h⟩
      · exact ih.trans (reachOn_D hu hv)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ⟨hstep.1, hstep.2.1, .inl hstep.2.2⟩

private noncomputable def normalized (p : ℂ) : ℂ := (p + 1) / 2

@[simp]
private theorem physical_normalized (p : ℂ) : physical (normalized p) = p := by
  unfold physical normalized
  ring

private theorem physical_injective : Injective physical := by
  intro x y h
  change 2 * x - 1 = 2 * y - 1 at h
  linear_combination h / 2

private theorem rotation_physical (n : ℕ) (a z : ℂ) :
    rotation n (physical a) (physical z) = physical (a + conj (zeta n) * (z - a)) := by
  rw [← FoldedWalk.conj_factor_a, conj_conj]
  change (2 * a - 1) + Letter.factor n .a * ((2 * z - 1) - (2 * a - 1)) = _
  unfold physical
  ring

private theorem rotationIsometry_symm_physical (n : ℕ) (a z : ℂ) :
    (rotationIsometry n (physical a)).symm (physical z) = physical (a + zeta n * (z - a)) := by
  change (2 * a - 1) + zeta n * ((2 * z - 1) - (2 * a - 1)) = _
  unfold physical
  ring

private theorem fourStep_mem_symmetrizedOrbit {n : ℕ} {r : ℝ} {p x y : ℂ} (hn : n ≠ 0)
    (hx : x ∈ lens r) (h : FourStep n x y)
    (hox : physical x ∈ FoldedWalk.symmetrizedOrbit n r p) :
    physical y ∈ FoldedWalk.symmetrizedOrbit n r p := by
  have hC : physical (C x) ∈ FoldedWalk.symmetrizedOrbit n r p := by
    simpa only [FoldedWalk.post_apply, pow_zero, one_mul, ite_true, C] using
      FoldedWalk.post_mem_symmetrizedOrbit (k := 0) (c := true) hn hx.1 hox
  rcases h with (rfl | rfl | rfl) | rfl
  · change physical (D (C x)) ∈ _
    rw [physical_D]
    exact FoldedWalk.neg_mem_symmetrizedOrbit hn hC
  · simpa only [FoldedWalk.post_apply, pow_one, Bool.false_eq_true, ite_false, B, C] using
      FoldedWalk.post_mem_symmetrizedOrbit (k := 1) (c := false) hn (C_mem_lens hx).1 hC
  · exact hC
  · rw [physical_D]
    exact FoldedWalk.neg_mem_symmetrizedOrbit hn hox

private theorem infinite_GG_of_infinite_fourStep {n : ℕ} {r : ℝ} (hn : n ≠ 0) {x : ℂ}
    (hinf : {y | ReachOn (region n r) (FourStep n) x y}.Infinite) : Infinite (GG n n r r) := by
  apply infinite_GG_of_infinite_orbit (p := physical x)
  intro hfin
  apply hinf
  refine ((FoldedWalk.finite_symmetrizedOrbit hn hfin).preimage physical_injective.injOn).subset ?_
  intro y hy
  change physical y ∈ FoldedWalk.symmetrizedOrbit n r (physical x)
  change ReachOn (region n r) (FourStep n) x y at hy
  induction hy with
  | refl => exact mem_iUnion₂.2 ⟨_, mem_insert _ _, mem_orbit_self n n r r _⟩
  | tail _ hstep ih => exact fourStep_mem_symmetrizedOrbit hn hstep.1.1 hstep.2.2 ih

private def kleinOrbit (z : ℂ) : Set ℂ := {z, A z, C z, D z}

private theorem finite_kleinOrbit (z : ℂ) : (kleinOrbit z).Finite :=
  (((finite_singleton (D z)).insert (C z)).insert (A z)).insert z

private theorem kleinOrbit_subset_lens {r : ℝ} {z : ℂ} (hz : z ∈ lens r) :
    kleinOrbit z ⊆ lens r := by
  rintro y (rfl | rfl | rfl | rfl)
  exacts [hz, A_mem_lens hz, C_mem_lens hz, D_mem_lens hz]

private theorem kleinOrbit_trans {x y z : ℂ} (hy : y ∈ kleinOrbit x) (hz : z ∈ kleinOrbit y) :
    z ∈ kleinOrbit x := by
  rcases hy with rfl | rfl | rfl | rfl
  · exact hz
  all_goals rcases hz with rfl | rfl | rfl | rfl <;> simp [kleinOrbit, A, C, D]

private theorem reachOn_of_mem_kleinOrbit {n : ℕ} {r : ℝ} {x y : ℂ}
    (hx : x ∈ region n r) (hy : y ∈ region n r) (h : y ∈ kleinOrbit x) :
    ReachOn (region n r) (FourStep n) x y := by
  rcases h with rfl | rfl | rfl | rfl
  · exact .refl
  · exact .single ⟨hx, hy, .inl (.inl rfl)⟩
  · exact .single ⟨hx, hy, .inl (.inr (.inr rfl))⟩
  · exact .single ⟨hx, hy, .inr rfl⟩

private theorem exists_infinite_reachOn_of_infinite_orbit {n : ℕ} {r : ℝ} {x : ℂ}
    (hn : n ≠ 0) (hxL : x ∈ lens r) (hinf : (orbit n n r r (physical x)).Infinite) :
    ∃ q ∈ kleinOrbit x ∩ region n r, {w | ReachOn (region n r) (FourStep n) q w}.Infinite := by
  by_contra! hfin
  -- The starting Klein orbit gives every possible first entrance into the region.
  -- Saturate each component reached there to include its excursions in the lens.
  let U := kleinOrbit x ∩ region n r
  let T := {x} ∪ ⋃ q ∈ U, {w | ReachOn (region n r) (FourStep n) q w}
  let S := ⋃ y ∈ T, kleinOrbit y
  have hUfin : U.Finite := (finite_kleinOrbit x).inter_of_left _
  have hTfin : T.Finite :=
    (finite_singleton x).union (hUfin.biUnion fun q hq ↦ hfin q hq)
  have hSfin : S.Finite := hTfin.biUnion fun y _ ↦ finite_kleinOrbit y
  have hTS : T ⊆ S := fun y hy ↦ mem_iUnion₂.2 ⟨y, hy, mem_insert _ _⟩
  have hxS : x ∈ S := hTS (.inl rfl)
  have hSL : S ⊆ lens r := by
    intro z hz
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
    apply kleinOrbit_subset_lens ?_ hz
    rcases hy with hy | hy
    · rwa [mem_singleton_iff.1 hy]
    · obtain ⟨q, hq, hqy⟩ := mem_iUnion₂.1 hy
      exact (ReachOn.mem hqy hq.2).1
  have hsat {y z : ℂ} (hy : y ∈ S) (hz : z ∈ kleinOrbit y) : z ∈ S := by
    obtain ⟨w, hw, hy⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨w, hw, kleinOrbit_trans hy hz⟩
  have hC {z : ℂ} (hz : z ∈ S) : C z ∈ S := hsat hz (.inr (.inr (.inl rfl)))
  have hD {z : ℂ} (hz : z ∈ S) : D z ∈ S := hsat hz (.inr (.inr (.inr rfl)))
  -- Any point of the saturation that lies in the region is reached by a Klein shortcut.
  have hB {z : ℂ} (hz : z ∈ S) (hBzL : B n z ∈ lens r) : B n z ∈ S := by
    have hzM := mem_region_iff.2 ⟨hSL hz, hBzL⟩
    have hBzM := mapsTo_B_region n r hzM
    obtain ⟨q, hq, hqz⟩ : ∃ q ∈ U, ReachOn (region n r) (FourStep n) q z := by
      obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
      rcases hy with hy | hy
      · exact ⟨z, ⟨mem_singleton_iff.1 hy ▸ hz, hzM⟩, .refl⟩
      · obtain ⟨q, hq, hqy⟩ := mem_iUnion₂.1 hy
        exact ⟨q, hq, hqy.trans (reachOn_of_mem_kleinOrbit (ReachOn.mem hqy hq.2) hzM hz)⟩
    exact hTS (.inr (mem_iUnion₂.2 ⟨q, hq, hqz.tail ⟨hzM, hBzM, .inl (.inr (.inl rfl))⟩⟩))
  -- Compositions of `B` and `C` give both turns about the left center.
  have hleft {u z : ℂ} (hu : u ∈ ({zeta n, conj (zeta n)} : Set ℂ))
      (hz : z ∈ S) (huz : u * z ∈ lens r) : u * z ∈ S := by
    rcases hu with rfl | rfl
    · have he : zeta n * z = B n (C z) := by simp only [B, C, conj_conj]
      rw [he] at huz ⊢
      exact hB (hC hz) huz
    · have he : C (B n z) = conj (zeta n) * z := by simp only [B, C, map_mul, conj_conj]
      rw [← he] at huz ⊢
      exact hC (hB hz (by simpa only [C_apply_C] using C_mem_lens huz))
  have hturn {a u z : ℂ} (ha : a ∈ ({0, 1} : Set ℂ))
      (hu : u ∈ ({zeta n, conj (zeta n)} : Set ℂ)) (hz : z ∈ S)
      (hrot : a + u * (z - a) ∈ lens r) : a + u * (z - a) ∈ S := by
    rcases ha with rfl | rfl
    · simp only [zero_add, sub_zero] at hrot ⊢
      exact hleft hu hz hrot
    · have he : 1 + u * (z - 1) = D (u * D z) := by unfold D; ring
      rw [he] at hrot ⊢
      exact hD (hleft hu (hD hz) (by simpa only [D_apply_D] using D_mem_lens hrot))
  have hcenter {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      normalized c ∈ ({0, 1} : Set ℂ) := by
    rcases hc with rfl | rfl <;> norm_num [normalized, leftCenter, rightCenter]
  refine hinf (finite_orbit_of_finite_lens_steps hn (hSfin.image physical) ?_ ?_ ?_ ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact physical_mem_lens.2 (hSL hz)
  · rintro c hc _ ⟨z, hz, rfl⟩ hrot
    rw [← physical_normalized c, rotation_physical] at hrot ⊢
    exact mem_image_of_mem _ (hturn (hcenter hc) (.inr rfl) hz (physical_mem_lens.1 hrot))
  · rintro c hc _ ⟨z, hz, rfl⟩ w hw hwrot
    have he : w = (rotationIsometry n c).symm (physical z) := by
      rw [← hwrot, ← rotationIsometry_apply, IsometryEquiv.symm_apply_apply]
    rw [he, ← physical_normalized c, rotationIsometry_symm_physical] at hw ⊢
    exact mem_image_of_mem _ (hturn (hcenter hc) (.inl rfl) hz (physical_mem_lens.1 hw))
  · exact mem_image_of_mem _ hxS

/-- A point of the region with infinite physical orbit has infinite four-move reachable set. -/
theorem infinite_reachOn_of_infinite_orbit {n : ℕ} {r : ℝ} {x : ℂ} (hn : n ≠ 0)
    (hx : x ∈ region n r) (hinf : (orbit n n r r (physical x)).Infinite) :
    {y | ReachOn (region n r) (FourStep n) x y}.Infinite := by
  obtain ⟨q, hq, hqinf⟩ := exists_infinite_reachOn_of_infinite_orbit hn hx.1 hinf
  exact hqinf.mono fun _ hw ↦ (reachOn_of_mem_kleinOrbit hx hq.2 hq.1).trans hw

private theorem infinite_fourStep_of_infinite_GG {n : ℕ} {r : ℝ} (hn : n ≠ 0)
    (hinf : Infinite (GG n n r r)) :
    ∃ z ∈ region n r, {w | ReachOn (region n r) (FourStep n) z w}.Infinite := by
  obtain ⟨p, hpL, hpinf, _⟩ := exists_infinite_orbit_mem_lens_with_two_turns hinf
  have hxL : normalized p ∈ lens r := physical_mem_lens.1 (by rwa [physical_normalized])
  obtain ⟨q, hq, hqinf⟩ := exists_infinite_reachOn_of_infinite_orbit hn hxL
    (by simpa only [physical_normalized] using hpinf)
  exact ⟨q, hq.2, hqinf⟩

/-- The two-disk group is infinite exactly when the four-move graph has an infinite
component in the intersection of the three normalized disks. -/
theorem infinite_GG_iff_fourStep {n : ℕ} (hn : n ≠ 0) (r : ℝ) :
    Infinite (GG n n r r) ↔
      ∃ z ∈ region n r, {w | ReachOn (region n r) (FourStep n) z w}.Infinite :=
  ⟨infinite_fourStep_of_infinite_GG hn,
    fun ⟨_, _, h⟩ ↦ infinite_GG_of_infinite_fourStep hn h⟩

/-- The two-disk group is infinite exactly when the three-reflection graph has an
infinite component in the intersection of the three normalized disks. -/
theorem infinite_GG_iff {n : ℕ} (hn : n ≠ 0) (r : ℝ) :
    Infinite (GG n n r r) ↔
      ∃ z ∈ region n r, {w | ReachOn (region n r) (Step n) z w}.Infinite := by
  simp only [← reachOn_fourStep_iff, infinite_GG_iff_fourStep hn r]

end CriticalRadius.ThreeReflections
end TDCSG
