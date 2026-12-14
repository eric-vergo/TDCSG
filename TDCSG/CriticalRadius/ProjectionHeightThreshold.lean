/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ProjectionHeightPaths

/-!
# Mixed-order frame thresholds

At each finite frame count only finitely many sets of short tests are needed.
Their minimum enclosing disks give attained algebraic thresholds, with squares
in one common cyclotomic field. The supremum is the first infinite-orbit radius.
-/

@[expose] public section

open Complex Metric Polynomial Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ProjectionHeight

/-- Radii allowing at least `k + 2` distinct affine frames at some seed. -/
def radii (m n k : ℕ) : Set ℝ :=
  {r | ∃ x : ℂ, ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n (closedBall x r)).encard}

/-- The mixed-order analogue of the finite frame threshold. -/
noncomputable def threshold (m n k : ℕ) : ℝ := sInf (radii m n k)

variable {m n k : ℕ} {A : Set ℂ} {r : ℝ}

theorem three_le_lcm (h : Admissible m n) : 3 ≤ m.lcm n := by
  rcases h.lcm with h | h <;> omega

private theorem lcm_ne (h : Admissible m n) : m.lcm n ≠ 0 :=
  (by have := three_le_lcm h; omega)

private theorem nonempty_of_frames (h : ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n A).encard) :
    A.Nonempty := by
  by_contra ha
  have hsub : frames m n A ⊆ {(1, 0)} := by
    rintro f ⟨i, hi⟩
    cases hi with
    | one => exact mem_singleton _
    | step _ _ ht => exact (ha ⟨_, ht⟩).elim
  have hle := h.trans (encard_le_encard hsub)
  rw [encard_singleton] at hle
  exact (ENat.natCast_lt_natCast.mpr (show 1 < k + 2 by omega)).not_ge hle

theorem nonneg_of_mem_radii (hr : r ∈ radii m n k) : 0 ≤ r := by
  obtain ⟨x, hx⟩ := hr
  obtain ⟨a, ha⟩ := nonempty_of_frames hx
  exact dist_nonneg.trans (mem_closedBall.mp ha)

private theorem isClosed_enclosing (hA : A.Finite) (hne : A.Nonempty) :
    IsClosed {r : ℝ | ∃ x : ℂ, A ⊆ closedBall x r} := by
  classical
  have ht := hA.toFinset_nonempty.mpr hne
  let f : ℂ → ℝ := fun x ↦ hA.toFinset.sup' ht fun a ↦ dist a x
  have hc : Continuous f :=
    Continuous.finset_sup'_apply (f := fun a x : ℂ ↦ dist a x) ht
      fun _ _ ↦ continuous_const.dist continuous_id
  have hf (x : ℂ) (r : ℝ) : f x ≤ r ↔ A ⊆ closedBall x r := by
    simp only [f, Finset.sup'_le_iff, hA.mem_toFinset, subset_def, mem_closedBall]
  obtain ⟨a, ha⟩ := hne
  have h (x : ℂ) : x ∈ closedBall a (f x) := by
    rw [mem_closedBall, dist_comm]
    exact mem_closedBall.mp ((hf x _).mp le_rfl ha)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall a (f a)).exists_isMinOn ⟨a, h a⟩ hc.continuousOn
  suffices {r : ℝ | ∃ y : ℂ, A ⊆ closedBall y r} = Ici (f x) by
    rw [this]
    exact isClosed_Ici
  ext r
  constructor
  · rintro ⟨y, hy⟩
    refine le_trans ?_ ((hf y _).mpr hy)
    rcases le_total (f y) (f a) with he | he
    · exact hx (closedBall_subset_closedBall he (h y))
    · exact (hx (h a)).trans he
  · exact fun hr ↦ ⟨x, (hf x _).mp hr⟩

private theorem frames_of_paths {F : Finset (ℂ × ℂ)} (hF : F.card = k + 2)
    (hp : ∀ f ∈ F, ∃ i ≤ k + 1, Path m n A i f) :
    ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n A).encard := by
  have h : (F : Set (ℂ × ℂ)) ⊆ frames m n A := by
    intro f hf
    obtain ⟨i, _, hi⟩ := hp f hf
    exact ⟨i, hi⟩
  simpa only [encard_coe_eq_coe_finsetCard, hF] using encard_le_encard h

/-- A finite union of closed rays. Candidate centers are restricted by the
height of short paths, independently of the radius and seed. -/
theorem isClosed_radii (h : Admissible m n) (k : ℕ) : IsClosed (radii m n k) := by
  let U := {a | CyclotomicSize (m.lcm n) (2 * (↑(k + 1 : ℕ) : ℝ) - 1) a}
  let T := {A : Set ℂ | A ⊆ U ∧ ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n A).encard}
  have hU : U.Finite := finite_cyclotomicSize (three_le_lcm h) _
  have hT : T.Finite := hU.finite_subsets.subset fun _ ha ↦ ha.1
  have he : radii m n k = ⋃ A ∈ T, {r : ℝ | ∃ x : ℂ, A ⊆ closedBall x r} := by
    ext r
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨F, B, _, hF, _, hsub, hb, hp⟩ := short_support (lcm_ne h) (k + 1) hx
      exact mem_iUnion₂.mpr ⟨B, ⟨fun a ha ↦ hb a ha, frames_of_paths hF hp⟩, x, hsub⟩
    · intro hr
      obtain ⟨B, ⟨_, hc⟩, x, hx⟩ := mem_iUnion₂.mp hr
      exact ⟨x, hc.trans (encard_le_encard (frames_mono hx))⟩
  rw [he]
  exact hT.isClosed_biUnion fun _ ha ↦
    isClosed_enclosing (hU.subset ha.1) (nonempty_of_frames ha.2)

theorem firstRadius_mem (h : Admissible m n) (k : ℕ) : firstRadius m n ∈ radii m n k := by
  obtain ⟨x, _, hx⟩ := hasInfinite_firstRadius h
  have hi : (frames m n (closedBall x (firstRadius m n))).Infinite := by
    intro hf
    apply hx
    rw [← image_frames_eq_orbit (lcm_ne h)]
    exact hf.image _
  exact ⟨x, hi.encard_eq.symm ▸ le_top⟩

theorem isLeast_threshold (h : Admissible m n) (k : ℕ) :
    IsLeast (radii m n k) (threshold m n k) := by
  have hb : BddBelow (radii m n k) := ⟨0, fun _ hr ↦ nonneg_of_mem_radii hr⟩
  exact ⟨(isClosed_radii h k).csInf_mem ⟨_, firstRadius_mem h k⟩ hb,
    fun _ hr ↦ csInf_le hb hr⟩

/-- A short support at the attained threshold, including the replayable paths. -/
theorem threshold_support (h : Admissible m n) (k : ℕ) :
    ∃ (F : Finset (ℂ × ℂ)) (A : Finset ℂ), F.card = k + 2 ∧ A.card ≤ k + 1 ∧
      (∀ a ∈ A, CyclotomicSize (m.lcm n) (2 * k + 1) a) ∧
      (∀ f ∈ F, ∃ i ≤ k + 1, Path m n A i f) ∧
      IsLeast {r : ℝ | ∃ x : ℂ, (A : Set ℂ) ⊆ closedBall x r} (threshold m n k) := by
  obtain ⟨x, hx⟩ := (isLeast_threshold h k).1
  obtain ⟨F, A, _, hF, ha, hsub, hb, hp⟩ := short_support (lcm_ne h) (k + 1) hx
  refine ⟨F, A, hF, ha, fun a hmem ↦ (hb a hmem).mono (by push_cast; linarith), hp,
    ⟨x, hsub⟩, ?_⟩
  rintro r ⟨y, hy⟩
  exact (isLeast_threshold h k).2 ⟨y, (frames_of_paths hF hp).trans
    (encard_le_encard (frames_mono hy))⟩

theorem threshold_sq_mem (h : Admissible m n) (k : ℕ) :
    (threshold m n k : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨_, A, _, _, ha, _, hl⟩ := threshold_support h k
  obtain ⟨x, hx⟩ := hl.1
  obtain ⟨a, ⟨ham, has⟩, hfield⟩ :=
    exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius
      (Finset.finite_toSet A).isCompact hx (fun b hb ↦ (ha b hb).mem_field) hl
  have hd := sub_mem (ha a ham).mem_field hfield
  rw [← mem_sphere.mp has, dist_eq_norm, ← mul_conj']
  exact mul_mem hd (conj_mem_cyclotomicField hd)

theorem isAlgebraic_threshold (h : Admissible m n) (k : ℕ) :
    IsAlgebraic ℚ (threshold m n k) := by
  obtain ⟨_, A, _, _, ha, _, hl⟩ := threshold_support h k
  obtain ⟨x, hx⟩ := hl.1
  exact isAlgebraic_of_isLeast_enclosing_radius (Finset.finite_toSet A).isCompact hx hl
    fun a ham ↦ isAlgebraic_of_mem_cyclotomicField (ha a ham.1).mem_field

theorem monotone_threshold (h : Admissible m n) : Monotone (threshold m n) := by
  intro k l hkl
  obtain ⟨x, hx⟩ := (isLeast_threshold h l).1
  exact (isLeast_threshold h k).2 ⟨x, (ENat.natCast_le_natCast.mpr
    (Nat.add_le_add_right hkl 2)).trans hx⟩

/-- Uniform frame counts below the first radius force the finite thresholds
to have precisely that supremum, even when the orders differ. -/
theorem firstRadius_eq_iSup_threshold (h : Admissible m n) :
    firstRadius m n = ⨆ k : ℕ, threshold m n k := by
  have hb (k : ℕ) : threshold m n k ≤ firstRadius m n :=
    (isLeast_threshold h k).2 (firstRadius_mem h k)
  refine le_antisymm ?_ (ciSup_le hb)
  apply le_of_forall_lt_imp_le_of_dense
  intro s hs
  let _ : Finite (GG m n s s) := not_infinite_iff_finite.mp fun hi ↦
    hs.not_ge ((hasInfinite_iff_firstRadius_le h).mp (hasInfinite_closedUnion_iff.mpr hi))
  let k := (nthRootsFinset (m.lcm n) (1 : ℂ)).card * Nat.card (GG m n s s)
  have hle : s ≤ threshold m n k := by
    by_contra! hl
    obtain ⟨x, hx⟩ := (isLeast_threshold h k).1
    have hcount : (frames m n (closedBall x s)).encard ≤ (k : ℕ∞) := by
      simpa only [k, Nat.cast_mul] using encard_frames_le_card (r := s) (lcm_ne h) x
    exact (ENat.natCast_lt_natCast.mpr (show k < k + 2 by omega)).not_ge
      (hx.trans ((encard_le_encard (frames_mono (closedBall_subset_closedBall hl.le))).trans
        hcount))
  exact hle.trans (le_ciSup (show BddAbove (range (threshold m n)) from
    ⟨_, forall_mem_range.mpr hb⟩) k)

end TDCSG.CriticalRadius.ProjectionHeight

end
