/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarModel
import TDCSG.CriticalRadius.SturmianPlacement
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Boundary tests for monotone disk formulas

A finite family of closed disks determines membership monotonically if adding
positive disk tests preserves membership. At a boundary point on only one
circle, the full formula agrees locally with that disk.
-/

@[expose] public section

open Filter Metric Set TDCSG.CriticalRadius
open TDCSG.Walls.FiniteCut TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel
open scoped Topology

namespace TDCSG.Walls.ArcTomography

local notation "R" => criticalRadius 5

/-- A closed set determined by a monotone Boolean function of equal-radius disk tests. -/
structure DiskCut (K : Set ℂ) (s : ℝ) (C : Finset ℂ) : Prop where
  isClosed : IsClosed K
  mono : ∀ ⦃x y : ℂ⦄, x ∈ K → (∀ a ∈ C, dist x a ≤ s → dist y a ≤ s) → y ∈ K

variable {K : Set ℂ} {s : ℝ} {C : Finset ℂ} {x a : ℂ}

private theorem stable_tests {P : ℂ → Prop}
    (h : ∀ b ∈ C, P b → dist x b ≠ s) :
    ∀ᶠ y in 𝓝 x, ∀ b ∈ C, P b → (dist y b ≤ s ↔ dist x b ≤ s) := by
  rw [eventually_all_finset]
  intro b hb
  by_cases hp : P b
  · have hc : Continuous (fun y : ℂ ↦ dist y b) := continuous_id.dist continuous_const
    rcases (h b hb hp).lt_or_gt with ht | ht
    · filter_upwards [(isOpen_lt hc continuous_const).eventually_mem ht] with y hy
      exact fun _ ↦ iff_of_true (le_of_lt hy) ht.le
    · filter_upwards [(isOpen_lt continuous_const hc).eventually_mem ht] with y hy
      exact fun _ ↦ iff_of_false (not_le.mpr hy) ht.not_ge
  · exact Eventually.of_forall fun _ h' ↦ (hp h').elim

/-- Every boundary point lies on a test circle. -/
theorem DiskCut.exists_contact (h : DiskCut K s C) (hx : x ∈ frontier K) :
    ∃ a ∈ C, dist x a = s := by
  by_contra! hn
  apply hx.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [stable_tests (P := fun _ ↦ True) fun b hb _ ↦ hn b hb] with y hy
  exact h.mono (h.isClosed.frontier_subset hx) fun b hb ↦ (hy b hb trivial).mpr

/-- Near a single contact the orientation of the jump is fixed by monotonicity. -/
theorem DiskCut.locally_disk (h : DiskCut K s C) (hx : x ∈ frontier K)
    (hsolo : ∀ b ∈ C, dist x b = s → b = a) :
    ∀ᶠ y in 𝓝 x, y ∈ K ↔ dist y a ≤ s := by
  have he := stable_tests (P := fun b ↦ b ≠ a)
    (fun b hb hba he ↦ hba (hsolo b hb he))
  filter_upwards [he] with y hy
  constructor
  · intro hmem
    by_contra hn
    apply hx.2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [he] with z hz
    apply h.mono hmem
    intro b hb hby
    have hba : b ≠ a := by rintro rfl; exact hn hby
    exact (hz b hb hba).mpr ((hy b hb hba).mp hby)
  · intro hya
    apply h.mono (h.isClosed.frontier_subset hx)
    intro b hb hbx
    by_cases hba : b = a
    · exact hba.symm ▸ hya
    · exact (hy b hb hba).mpr hbx

/-- A closed planar window with interior and exterior cannot have countable boundary. -/
theorem uncountable_frontier (hc : IsClosed K) (hi : (interior K).Nonempty)
    (ho : Kᶜ.Nonempty) : ¬ (frontier K).Countable := by
  intro h
  have hd := h.dense_compl ℝ
  have hp := (h.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hcov : (frontier K)ᶜ ⊆ interior K ∪ Kᶜ := by
    rw [compl_frontier_eq_union_interior, hc.isOpen_compl.interior_eq]
  obtain ⟨x, -, hx, hn⟩ := hp _ _ isOpen_interior hc.isOpen_compl hcov
    ((hd.inter_open_nonempty _ isOpen_interior hi).mono (by rw [inter_comm]))
    ((hd.inter_open_nonempty _ hc.isOpen_compl ho).mono (by rw [inter_comm]))
  exact hn (interior_subset hx)

/-- Some nonempty mask occurs at uncountably many displacements of length `s`.
A centre belongs to the mask exactly when that displacement reaches the boundary. -/
theorem DiskCut.exists_mask (h : DiskCut K s C) (hi : (interior K).Nonempty)
    (ho : Kᶜ.Nonempty) :
    ∃ A : Finset ℂ, A.Nonempty ∧ A ⊆ C ∧
      ¬ {v : ℂ | ‖v‖ = s ∧ ∀ a, a ∈ A ↔ a ∈ C ∧ a + v ∈ frontier K}.Countable := by
  classical
  let V (A : Finset ℂ) :=
    {v : ℂ | ‖v‖ = s ∧ ∀ a, a ∈ A ↔ a ∈ C ∧ a + v ∈ frontier K}
  by_contra! hn
  apply uncountable_frontier h.isClosed hi ho
  let masks := C.powerset.filter Finset.Nonempty
  have hv : (⋃ A ∈ (masks : Set (Finset ℂ)), V A).Countable := by
    apply masks.finite_toSet.countable.biUnion
    intro A hA
    obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hA
    exact hn A ha (Finset.mem_powerset.mp hs)
  apply ((C.finite_toSet.countable.biUnion fun a _ ↦ hv.image (a + ·))).mono
  intro x hx
  obtain ⟨a, ha, he⟩ := h.exists_contact hx
  let A := C.filter fun b ↦ b + (x - a) ∈ frontier K
  have haA : a ∈ A := Finset.mem_filter.mpr ⟨ha, by simpa using hx⟩
  have hA : A ∈ masks := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ⟨a, haA⟩⟩
  exact mem_iUnion₂.mpr ⟨a, ha, x - a,
    mem_iUnion₂.mpr ⟨A, hA, by rwa [dist_eq_norm] at he, fun _ ↦ Finset.mem_filter⟩,
    add_sub_cancel _ _⟩

/-- One fixed finite set of centres serves all fivefold windows above a cutoff. -/
theorem exists_diskCut_above {t : ℝ} (h : R < t) :
    ∃ C, ∀ s ≥ t, DiskCut (closedSublevel s) s C := by
  obtain ⟨F, hf, -, hw, ht⟩ := exists_finite_word_test_five h
  have hfin : (⋃ W ∈ F, ⋃ w ∈ W, Sturmian.prefixTests 5 w).Finite :=
    hf.biUnion fun W hW ↦ (hw W hW).1.biUnion fun w _ ↦ Sturmian.finite_prefixTests 5 w
  refine ⟨hfin.toFinset, fun s hs ↦ ⟨isClosed_closedSublevel s, ?_⟩⟩
  have hs₀ := (zero_le_one.trans (one_le_criticalRadius five_radii)).trans (h.le.trans hs)
  intro x y hx h
  obtain ⟨W, hW, hcost⟩ := (ht s hs x).mp hx
  refine (ht s hs y).mpr ⟨W, hW, fun w h' ↦ ?_⟩
  rw [Sturmian.wordCost_le_iff_prefixTests hs₀]
  intro a ha
  have hx' := (Sturmian.wordCost_le_iff_prefixTests hs₀ w x).mp (hcost w h') ha
  rw [mem_closedBall, dist_comm] at hx' ⊢
  exact h a (hfin.mem_toFinset.mpr (mem_iUnion₂.mpr
    ⟨W, hW, mem_iUnion₂.mpr ⟨w, h', ha⟩⟩)) hx'

/-- The fivefold predicate has a finite monotone disk test at every radius above `R`. -/
theorem exists_diskCut (hs : R < s) : ∃ C, DiskCut (closedSublevel s) s C := by
  obtain ⟨C, h⟩ := exists_diskCut_above hs
  exact ⟨C, h s le_rfl⟩

end TDCSG.Walls.ArcTomography
