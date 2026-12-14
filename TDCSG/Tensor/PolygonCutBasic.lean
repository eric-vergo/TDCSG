/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Cut

/-!
# Four cuts of a weighted family

First allow overlapping supports. Disjoint fibres then give a decoder for a partition.
-/

@[expose] public section

namespace TDCSG.Tensor.PolygonCut

noncomputable section

variable {F I M : Type*}

open Classical in
/-- Weight paid by a single support when the cut meets but does not contain it. -/
def cost [Zero M] (s : Set F) (w : M) (A : Set F) : M :=
  if s ⊆ A then 0 else if Disjoint s A then 0 else w

/-- Four readings on the square obtained by adjoining two sites. -/
def diff [Add M] [Sub M] (H : Set F → M) (A : Set F) (i j : F) : M :=
  H (insert i A) + H (insert j A) - (H A + H (insert i (insert j A)))

open Classical in
/-- Each side with no other member pays once when both endpoints belong. -/
def payment [Zero M] [Add M] (s : Set F) (w : M) (A : Set F) (i j : F) : M :=
  if i ∈ s ∧ j ∈ s then
    (if Disjoint s A then w else 0) + (if s ⊆ insert i (insert j A) then w else 0)
  else 0

variable {A : Set F} {i j : F}

theorem cost_balance [AddCommMonoid M] (s : Set F) (w : M) (h : i ≠ j)
    (hi : i ∉ A) (hj : j ∉ A) :
    cost s w (insert i A) + cost s w (insert j A) =
      cost s w A + cost s w (insert i (insert j A)) + payment s w A i j := by
  have ha : s ⊆ A ↔ s ⊆ insert i (insert j A) ∧ i ∉ s ∧ j ∉ s := by
    simp only [Set.subset_def, Set.mem_insert_iff]
    grind
  have hb : s ⊆ insert i A ↔ s ⊆ insert i (insert j A) ∧ j ∉ s := by
    simp only [Set.subset_def, Set.mem_insert_iff]
    grind
  have hc : s ⊆ insert j A ↔ s ⊆ insert i (insert j A) ∧ i ∉ s := by
    simp only [Set.subset_def, Set.mem_insert_iff]
    grind
  simp only [cost, payment, ha, hb, hc, Set.disjoint_insert_right]
  grind [zero_add, add_zero, add_comm]

variable [Fintype I]

/-- A collection of weighted supports. The supports can overlap. -/
def total [AddCommMonoid M] (s : I → Set F) (w : I → M) (A : Set F) : M :=
  ∑ c, cost (s c) (w c) A

/-- A subtraction-free identity for arbitrary additive weights. -/
theorem total_balance [AddCommMonoid M] (s : I → Set F) (w : I → M) (h : i ≠ j)
    (hi : i ∉ A) (hj : j ∉ A) :
    total s w (insert i A) + total s w (insert j A) =
      total s w A + total s w (insert i (insert j A)) + ∑ c, payment (s c) (w c) A i j := by
  unfold total
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ cost_balance (s c) (w c) h hi hj

theorem diff_total_group [AddCommGroup M] (s : I → Set F) (w : I → M) (h : i ≠ j)
    (hi : i ∉ A) (hj : j ∉ A) :
    diff (total s w) A i j = ∑ c, payment (s c) (w c) A i j := by
  rw [diff, total_balance s w h hi hj, add_sub_cancel_left]

theorem diff_total (s : I → Set F) (w : I → ℕ) (h : i ≠ j) (hi : i ∉ A) (hj : j ∉ A) :
    diff (total s w) A i j = ∑ c, payment (s c) (w c) A i j := by
  rw [diff, total_balance s w h hi hj, Nat.add_sub_cancel_left]

variable (p : F → I) (w : I → ℕ)

/-- The weighted number of split classes. -/
def profile (A : Set F) : ℕ := total (fun c ↦ {k | p k = c}) w A

open Classical in
theorem profile_eq (A : Set F) :
    profile p w A = ∑ c : {c // Split p A c}, w c := by
  unfold profile total
  rw [← Fintype.sum_subtype_add_sum_subtype (Split p A)]
  have key (c : I) : Split p A c ↔
      ¬ {k | p k = c} ⊆ A ∧ ¬ Disjoint {k | p k = c} A := by
    simp only [Split, Set.mem_image, Set.mem_compl_iff, Set.subset_def, Set.disjoint_left,
      Set.mem_ofPred_eq]
    grind
  have yes (c : {c // Split p A c}) :
      cost {k | p k = c.val} (w c) A = w c := by
    obtain ⟨h, h'⟩ := (key c).mp c.property
    simp [cost, h, h']
  have no (c : {c // ¬ Split p A c}) :
      cost {k | p k = c.val} (w c) A = 0 := by
    have := mt (key c).mpr c.property
    unfold cost
    grind
  simp [yes, no]

/-- A pair only detects its own class, with no cancellation from other classes. -/
theorem diff_profile (h : i ≠ j) (hi : i ∉ A) (hj : j ∉ A) :
    diff (profile p w) A i j = payment {k | p k = p i} (w (p i)) A i j := by
  unfold profile
  rw [diff_total _ _ h hi hj, Finset.sum_eq_single (p i)]
  · intro c _ hc
    simp [payment, Ne.symm hc]
  · simp

open Classical in
/-- Singleton and two-site readings suffice to detect all common positive classes. -/
theorem diff_empty (h : i ≠ j) :
    diff (profile p w) ∅ i j =
      if p i = p j then w (p i) +
        (if {k | p k = p i} ⊆ {i, j} then w (p i) else 0) else 0 := by
  rw [diff_profile p w h (by simp) (by simp)]
  simp [payment, eq_comm]

theorem diff_empty_pos (h : i ≠ j) :
    0 < diff (profile p w) ∅ i j ↔ p i = p j ∧ 0 < w (p i) := by
  rw [diff_empty p w h]
  split_ifs <;> grind

/-- A singleton cut gives the weight as soon as another class member is known. -/
theorem singleton_weight (h : i ≠ j) (hc : p i = p j) :
    profile p w {i} = w (p i) := by
  unfold profile total
  rw [Finset.sum_eq_single (p i)]
  · have hs : ¬ {k | p k = p i} ⊆ ({i} : Set F) := fun hs ↦ h.symm (hs hc.symm)
    simp [cost, hs]
  · intro c _ hn
    simp [cost, Ne.symm hn]
  · simp

end

end TDCSG.Tensor.PolygonCut
