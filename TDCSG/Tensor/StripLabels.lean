/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.StripLabelsCost
public import TDCSG.Tiling.PatternRigidity

/-! # Matching the optimal quantum registers across the three strip menus -/

@[expose] public noncomputable section

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Physics.Code

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels

open PatternCapacity

variable {k : ℕ} {s : Word k} {V : Fin (2 * k / 2) → Word (2 * k) → ℂ}

/-- An optimal encoder on this very placement. The dimension is written as
half the width to use the interval encoder without changing indices. -/
def Optimal (z : Fin (2 * k) × Site → ℂ) (V : Fin (2 * k / 2) → Word (2 * k) → ℂ) :=
  IsCode V ∧ (∀ i w, V i w ≠ 0 → Realizable z w) ∧ ∀ t, Recoverable V {t}

theorem Optimal.encodes {z : Fin (2 * k) × Site → ℂ} (h : Optimal z V) : Encodes z k := by
  have he : Encodes z (2 * k / 2) := ⟨V, h⟩
  simpa using he

theorem paired_subset (hk : 0 < k) (s : Word k) {w : Word (2 * k)}
    (hw : Realizable (paired k) w) : Realizable (relabel s) w := by
  obtain ⟨ho, hp⟩ := (relabel_menu hk _ _).mp hw
  refine (relabel_menu hk s _).mpr ⟨ho, fun j ↦ ?_⟩
  by_cases h : s ⟨j.val / 2, by omega⟩ = true
  · simpa only [partner, h, ite_true] using hp j
  · simp [partner, h]

theorem strip_subset (hk : 0 < k) {w : Word (2 * k)}
    (hw : Realizable (OffLine.placement (2 * k)) w) : Realizable (full (2 * k)) w := by
  obtain ⟨r, _, rfl⟩ := (strip_menu (by omega) _).mp hw
  exact ((full_movable (by omega)).at_center.2 _).mpr ⟨r, rfl⟩

/-- One fixed encoder and all its known-loss decoders are shared by every
relabelled strip, the ordinary strip and the placement with one site raised. -/
theorem common_code (hk : 2 ≤ k) :
    IsCode (column (2 * k)) ∧ (∀ i w, column (2 * k) i w ≠ 0 →
      Realizable (OffLine.placement (2 * k)) w ∧ (∀ s, Realizable (relabel s) w) ∧
      Realizable (full (2 * k)) w) ∧
    ∀ e, Recoverable (column (2 * k)) e ↔ e.card ≤ 1 := by
  refine ⟨isCode _, ?_, PatternRigidity.recoverable_iff (by omega) (by omega) (isCode _)
    (supported _) (recoverable (by omega))⟩
  intro i w hw
  have hp : Realizable (paired k) w := by
    have he : ∃ b, w = word (2 * k) i b := by
      unfold column at hw
      split at hw
      · next h => exact h.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
      · contradiction
    obtain ⟨b, rfl⟩ := he
    let t : Fin (2 * k) := ⟨2 * i.val, by omega⟩
    rw [paired_menu (by omega)]
    exact ⟨_, by cases b <;> simp [t], cut_row t b⟩
  have ho := ((relabel_menu (by omega) _ _).mp hp).1
  exact ⟨ho, fun s ↦ paired_subset (by omega) s hp, strip_subset (by omega) ho⟩

theorem relabel_encodes (hk : 2 ≤ k) (s : Word k) : Encodes (relabel s) k := by
  obtain ⟨hc, hs, hr⟩ := common_code hk
  exact Optimal.encodes (V := column (2 * k))
    ⟨hc, fun i w h ↦ (hs i w h).2.1 s, fun t ↦ (hr {t}).mpr (by simp)⟩

private theorem strip_supported (hk : 2 ≤ k) (h : Optimal (OffLine.placement (2 * k)) V) :
    Supported V := by
  intro i w hw
  obtain ⟨r, _, rfl⟩ := (strip_menu (by omega) _).mp (h.2.1 i w hw)
  exact ⟨r, rfl⟩

/-- The single absent row fixes the parity of *every* optimal encoder, including
arbitrary relative phases and logical changes of basis. -/
theorem strip_support (hk : 2 ≤ k) (h : Optimal (OffLine.placement (2 * k)) V)
    (w : Word (2 * k)) : (∃ i, V i w ≠ 0) ↔ Realizable (paired k) w := by
  have : Nontrivial (Fin (2 * k / 2)) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    omega)
  have hs := strip_supported hk h
  obtain ⟨p, hp⟩ := PatternRigidity.parity (by omega) (by omega) h.1 hs h.2.2
  have occupied (r : Fin (2 * (2 * k))) :
      (∃ i, V i (PatternSynthesis.row r) ≠ 0) ↔ r.val % 2 = p.val := by
    obtain ⟨t, b, he⟩ := row_cut r
    have hv := congrArg Fin.val (PatternSynthesis.row_injective _ (he.trans (cut_row t b)))
    have hm : r.val % 2 = t.val % 2 := by
      simp only at hv
      split at hv <;> omega
    rw [he, hm, ← hp t]
    cases b
    · exact Function.ne_iff.symm
    · obtain ⟨z, hz, he⟩ := hs.antipodal (fun t ↦ (h.2.2 t).detects) t false
      have hn : z ≠ 0 := fun he ↦ by simp [he] at hz
      have hg (i) : V i (cut (2 * k) t.val true) = z * amplitudes V t i := congrFun he i
      simp only [hg, mul_ne_zero_iff, ne_eq, hn, not_false_eq_true, true_and]
      exact Function.ne_iff.symm
  have he : p.val = 0 := by
    let r : Fin (2 * (2 * k)) := ⟨4 * k - 1, by omega⟩
    by_contra hn
    obtain ⟨i, hi⟩ := (occupied r).mpr (by dsimp [r]; omega)
    obtain ⟨j, hj, hjr⟩ := (strip_menu (by omega) _).mp (h.2.1 i _ hi)
    have : 4 * k - 1 = j.val := congrArg Fin.val (PatternSynthesis.row_injective _ hjr)
    omega
  rw [paired_menu (by omega)]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨r, rfl⟩ := hs i w hi
    exact ⟨r, ((occupied r).mp ⟨i, hi⟩).trans he, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact (occupied r).mpr (hr.trans he.symm)

/-- The entire family of optimal encoders is identical for all exchanges. -/
theorem optimal_iff (hk : 2 ≤ k) :
    Optimal (relabel s) V ↔ Optimal (OffLine.placement (2 * k)) V := by
  constructor
  · exact fun h ↦ ⟨h.1, fun i w hw ↦ ((relabel_menu (by omega) s w).mp
      (h.2.1 i w hw)).1, h.2.2⟩
  · exact fun h ↦ ⟨h.1, fun i w hw ↦ paired_subset (by omega) s
      ((strip_support hk h w).mp ⟨i, hw⟩), h.2.2⟩

theorem optimal_losses (hk : 2 ≤ k) (h : Optimal (relabel s) V) (e : Finset (Fin (2 * k))) :
    Recoverable V e ↔ e.card ≤ 1 :=
  PatternRigidity.recoverable_iff (by omega) (by omega) h.1
    (strip_supported hk ((optimal_iff hk).mp h)) h.2.2 e

/-- Raising one endpoint also admits the other parity of optimal encoders. -/
theorem extra_code (hk : 2 ≤ k) :
    ∃ V, Optimal (full (2 * k)) V ∧ ¬Optimal (OffLine.placement (2 * k)) V := by
  have : NeZero (2 * k / 2) := ⟨by omega⟩
  let z := fun _ : Fin (2 * k / 2) ↦ (1 : ℂ)
  have hz : ∀ i, ‖z i‖ = 1 := fun _ ↦ norm_one
  let V := PatternRigidity.cat (m := 2 * k) 1 z
  have hc : IsCode V := PatternRigidity.cat_isCode 1 hz
  refine ⟨V, ⟨hc, ?_, fun t ↦ hc.recoverable_iff.mpr
    ((PatternRigidity.cat_detects_iff (by omega) (by omega) hz).mpr (by simp))⟩, ?_⟩
  · intro i w hw
    obtain ⟨r, rfl⟩ := PatternRigidity.cat_supported 1 z i w hw
    exact ((full_movable (by omega)).at_center.2 _).mpr ⟨r, rfl⟩
  · intro h
    let i : Fin (2 * k / 2) := ⟨0, by omega⟩
    have hi : V i (PatternRigidity.pair 1 i false) ≠ 0 := by
      have hu : uniform Bool ≠ 0 := fun he ↦ by
        have := uniform_normalized Bool
        simp [he] at this
      simp [V, PatternRigidity.cat_pair, PatternRigidity.coeff, hu]
    have hp := (strip_support hk h _).mp ⟨i, hi⟩
    obtain ⟨r, hr, he⟩ := (paired_menu (by omega) _).mp hp
    unfold PatternRigidity.pair at he
    rw [cut_row, (PatternSynthesis.row_injective _).eq_iff, Fin.ext_iff] at he
    simp [PatternRigidity.pos, i] at he
    omega

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels
