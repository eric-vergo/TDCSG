/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FiniteWindowSupports
public import TDCSG.Tensor.CapacitySynthesisMixed

/-!
# Algebraic lower bounds with arbitrary right radius

The finite frame thresholds are attained at seeds in the common rotation
field. Their supremum is the least left radius allowing an infinite orbit.
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

namespace TDCSG.CriticalRadius.FiniteWindow

/-- Some right radius gives an infinite orbit. -/
def Works (m n : ℕ) (h : ℝ) : Prop := ∃ r x, (orbit m n h r x).Infinite

/-- Both orders are nontrivial and their common rotation is noncrystallographic. -/
structure Orders (m n : ℕ) : Prop where
  left : 2 ≤ m
  right : 2 ≤ n
  lcm : m.lcm n ∉ ({1, 2, 3, 4, 6} : Finset ℕ)

/-- Least left radius giving more than `lcm + k` frames. -/
noncomputable def threshold (m n k : ℕ) : ℝ := sInf {h | (seeds m n k h).Nonempty}

/-- Limit of finite frame thresholds. -/
noncomputable def limit (m n : ℕ) : ℝ := ⨆ k, threshold m n k

variable {m n i k : ℕ} {x : ℂ} {h : ℝ}

theorem Orders.three (hd : Orders m n) : 3 ≤ m.lcm n := by
  have H := hd.lcm
  have := hd.left.trans (Nat.le_lcm_left (n := n) m (by have := hd.right; omega))
  simp only [Finset.mem_insert, Finset.mem_singleton] at H
  omega

theorem Orders.ne (hd : Orders m n) : m.lcm n ≠ 0 := by have := hd.three; omega

theorem Orders.works (hd : Orders m n) : Works m n (firstRadius m n) :=
  ⟨_, Supercritical.infinite_GG_iff_exists_infinite_orbit.mp
    ((infinite_group_iff hd.left hd.right).mpr ⟨hd.lcm, le_rfl⟩)⟩

theorem encard_orbit_le_frames (hN : m.lcm n ≠ 0) (x : ℂ) (h r : ℝ) :
    (orbit m n h r x).encard ≤ (frames m n (closedBall x h)).encard :=
  (encard_le_encard (orbit_subset_sites hN x h r)).trans (encard_image_le _ _)

theorem Works.seeds_nonempty (hw : Works m n h) (hN : m.lcm n ≠ 0) (k : ℕ) :
    (seeds m n k h).Nonempty := by
  obtain ⟨r, x, hx⟩ := hw
  exact ⟨x, le_trans (by rw [hx.encard_eq]; exact le_top) (encard_orbit_le_frames hN x h r)⟩

private theorem isClosed_enclosing {A : Set ℂ} (hA : A.Finite) (hne : A.Nonempty) :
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

theorem isLeast_threshold (hd : Orders m n) (k : ℕ) :
    IsLeast {h | (seeds m n k h).Nonempty} (threshold m n k) := by
  let T := {A | Supports m n (m.lcm n + k) A}
  have he : {s | (seeds m n k s).Nonempty} =
      ⋃ A ∈ T, {s | ∃ x : ℂ, A ⊆ closedBall x s} := by
    ext s
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨A, hs, ha⟩ := (count_iff hd.ne).mp hx
      exact mem_iUnion₂.mpr ⟨A, ha, x, hs⟩
    · intro hs
      obtain ⟨A, ha, x, hx⟩ := mem_iUnion₂.mp hs
      exact ⟨x, (count_iff hd.ne).mpr ⟨A, hx, ha⟩⟩
  have hc : IsClosed {s | (seeds m n k s).Nonempty} := by
    rw [he]
    exact (finite_supports hd.three _).isClosed_biUnion fun _ ha ↦
      isClosed_enclosing (ha.finite hd.three) (ha.nonempty hd.ne)
  have hb : BddBelow {s | (seeds m n k s).Nonempty} := by
    refine ⟨0, ?_⟩
    rintro s ⟨x, hx⟩
    obtain ⟨A, hs, ha⟩ := (count_iff hd.ne).mp hx
    obtain ⟨a, ham⟩ := ha.nonempty hd.ne
    exact dist_nonneg.trans (mem_closedBall.mp (hs ham))
  exact ⟨hc.csInf_mem ⟨_, hd.works.seeds_nonempty hd.ne k⟩ hb, fun _ hs ↦ csInf_le hb hs⟩

/-- An optimal finite support, together with all its short paths. -/
theorem threshold_support (hd : Orders m n) (k : ℕ) :
    ∃ A, Supports m n (m.lcm n + k) A ∧
      IsLeast {s | ∃ x : ℂ, A ⊆ closedBall x s} (threshold m n k) := by
  obtain ⟨x, hx⟩ := (isLeast_threshold hd k).1
  obtain ⟨A, hs, ha⟩ := (count_iff hd.ne).mp hx
  refine ⟨A, ha, ⟨x, hs⟩, ?_⟩
  rintro s ⟨y, hy⟩
  exact (isLeast_threshold hd k).2 ⟨y, (count_iff hd.ne).mpr ⟨A, hy, ha⟩⟩

theorem isAlgebraic_threshold (hd : Orders m n) (k : ℕ) :
    IsAlgebraic ℚ (threshold m n k) := by
  obtain ⟨A, ha, hl⟩ := threshold_support hd k
  obtain ⟨x, hx⟩ := hl.1
  exact isAlgebraic_of_isLeast_enclosing_radius (ha.finite hd.three).isCompact hx hl
    fun a ham ↦ isAlgebraic_of_mem_cyclotomicField (ha.2.1 a ham.1).mem_field

/-- Every minimizing seed and the squared threshold lie in the rotation field. -/
theorem mem_field (hd : Orders m n) (hx : x ∈ seeds m n k (threshold m n k)) :
    x ∈ cyclotomicField (m.lcm n) ∧
      (threshold m n k : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨A, hs, ha⟩ := (count_iff hd.ne).mp hx
  have hl : IsLeast {s | ∃ y : ℂ, A ⊆ closedBall y s} (threshold m n k) := by
    refine ⟨⟨x, hs⟩, ?_⟩
    rintro s ⟨y, hy⟩
    exact (isLeast_threshold hd k).2 ⟨y, (count_iff hd.ne).mpr ⟨A, hy, ha⟩⟩
  obtain ⟨a, ⟨ham, has⟩, hfield⟩ :=
    exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius
      (ha.finite hd.three).isCompact hs (fun b hb ↦ (ha.2.1 b hb).mem_field) hl
  have hd' := sub_mem (ha.2.1 a ham).mem_field hfield
  refine ⟨hfield, ?_⟩
  rw [← mem_sphere.mp has, dist_eq_norm, ← mul_conj']
  exact mul_mem hd' (conj_mem_cyclotomicField hd')

theorem threshold_sq_mem (hd : Orders m n) (k : ℕ) :
    (threshold m n k : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨x, hx⟩ := (isLeast_threshold hd k).1
  exact (mem_field hd hx).2

theorem antitone_seeds (h : ℝ) : Antitone (fun i ↦ seeds m n i h) := by
  intro k l hkl x hx
  exact (ENat.natCast_le_natCast.mpr (by omega : m.lcm n + k + 1 ≤ m.lcm n + l + 1)).trans hx

theorem monotone_threshold (hd : Orders m n) : Monotone (threshold m n) := by
  intro k l hkl
  obtain ⟨x, hx⟩ := (isLeast_threshold hd l).1
  exact (isLeast_threshold hd k).2 ⟨x, antitone_seeds _ hkl hx⟩

theorem threshold_le_limit (hd : Orders m n) (k : ℕ) : threshold m n k ≤ limit m n :=
  le_ciSup (show BddAbove (range (threshold m n)) from ⟨firstRadius m n, forall_mem_range.mpr
    fun i ↦ (isLeast_threshold hd i).2 (hd.works.seeds_nonempty hd.ne i)⟩) k

theorem Works.limit_le (hd : Orders m n) (hw : Works m n h) : limit m n ≤ h :=
  ciSup_le fun k ↦ (isLeast_threshold hd k).2 (hw.seeds_nonempty hd.ne k)

/-- One compact seed locus at each stage suffices to attain the limiting radius. -/
theorem exists_infinite_orbit (hd : Orders m n) (hh : limit m n ≤ h) :
    ∃ x, (orbit m n h (h + 2) x).Infinite := by
  have hn (k : ℕ) : (seeds m n k h).Nonempty := by
    obtain ⟨x, hx⟩ := (isLeast_threshold hd k).1
    exact ⟨x, le_trans hx (encard_le_encard
      (frames_mono (closedBall_subset_closedBall ((threshold_le_limit hd k).trans hh))))⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ seeds m n k h) (fun k ↦ antitone_seeds h (Nat.le_succ k)) hn
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_seeds hd.three 0 h)
      (seeds_subset hd.ne)) (fun k ↦ isClosed_seeds hd.three k h)
  have hseed (k : ℕ) : x ∈ seeds m n k h := mem_iInter.mp hx k
  refine ⟨x, ?_⟩
  rw [← sites_eq_orbit hd.ne (seeds_subset hd.ne (hseed 0))]
  intro hf
  let d := m.lcm n * (sites m n (closedBall x h) x).ncard
  have hu := encard_frames_le hd.ne (closedBall x h) x
  rw [← hf.cast_ncard_eq, ← Nat.cast_mul] at hu
  exact (ENat.natCast_lt_natCast.mpr (show d < m.lcm n + d + 1 by omega)).not_ge
    (le_trans (hseed d) hu)

theorem works_iff (hd : Orders m n) : Works m n h ↔ limit m n ≤ h :=
  ⟨Works.limit_le hd, fun hh ↦ ⟨_, exists_infinite_orbit hd hh⟩⟩

theorem isLeast_limit (hd : Orders m n) : IsLeast {h | Works m n h} (limit m n) :=
  ⟨(works_iff hd).mpr le_rfl, fun _ hw ↦ (works_iff hd).mp hw⟩

theorem encard_orbit_le (hd : Orders m n) (hh : h < threshold m n k) (r : ℝ) (x : ℂ) :
    (orbit m n h r x).encard ≤ ↑(m.lcm n + k) := by
  refine (encard_orbit_le_frames hd.ne x h r).trans (ENat.lt_natCast_add_one_iff.mp ?_)
  rw [← Nat.cast_succ]
  exact lt_of_not_ge fun hc ↦ hh.not_ge ((isLeast_threshold hd k).2 ⟨x, hc⟩)

theorem finite_of_lt (hd : Orders m n) (hh : h < threshold m n k) (r : ℝ) :
    Finite (GG m n h r) :=
  finite_of_encard_orbit_le _ (encard_orbit_le hd hh r)

end TDCSG.CriticalRadius.FiniteWindow

end
