/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenCropCount

/-!
# Two-way crop matching after finite edits

Each deletion or insertion costs one. Moving retained sites a bounded distance
is allowed when the matching tolerance and crop account for that distance.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Five.GoldenPair

open Label

variable {X Y S : Set ℂ} {p t d : ℂ} {B L η κ : ℝ}

/-- The original sites in the crop with no whole-set partner. -/
def badSites (X Y : Set ℂ) (L η : ℝ) : Set ℂ :=
  {x ∈ X ∩ closedBall 0 L | ∀ y ∈ Y, η < dist x y}

/-- Two finite edits on one set. Deletion sites are counted in original coordinates.
An inserted site can be anywhere, including outside the crop. -/
structure CropEdits where
  deleted : Finset ℂ
  inserted : Finset ℂ

/-- Apply deletions, move the retained sites and add the new sites. -/
def CropEdits.apply (e : CropEdits) (f : ℂ → ℂ) (X : Set ℂ) : Set ℂ :=
  f '' (X \ ↑e.deleted) ∪ ↑e.inserted

/-- One unit for each insertion or deletion. -/
def CropEdits.cost (e : CropEdits) : ℕ := e.deleted.card + e.inserted.card

/-- Two-way matching written with metric balls and distances. -/
theorem matches_iff :
    Matches X Y L η ↔
      (∀ x ∈ X ∩ closedBall 0 L, ∃ y ∈ Y, dist x y ≤ η) ∧
      (∀ y ∈ Y ∩ closedBall 0 L, ∃ x ∈ X, dist y x ≤ η) := by
  simp only [Matches, dist_eq_norm, mem_inter_iff, mem_closedBall, sub_zero]
  constructor
  · rintro ⟨hX, hY⟩
    exact ⟨fun x hx ↦ by simpa [norm_sub_rev] using hX x hx.1 hx.2,
      fun y hy ↦ hY y hy.1 hy.2⟩
  · rintro ⟨hX, hY⟩
    exact ⟨fun x hx hL ↦ by simpa [norm_sub_rev] using hX x ⟨hx, hL⟩,
      fun y hy hL ↦ hY y ⟨hy, hL⟩⟩

private theorem no_match_iff :
    ¬ Matches X Y L η ↔ (badSites X Y L η ∪ badSites Y X L η).Nonempty := by
  rw [matches_iff, Set.union_nonempty, not_and_or]
  push Not
  rfl

/-- The nine-site test puts an original bad site near every target in the inner
crop. Translation changes the crop centre while preserving all distances. -/
theorem bad_cover (hB : 1 ≤ B)
    (hw : ∀ y ∈ closedBall (0 : ℂ) (L - 11), ∃ u : ℂ, dist y u ≤ 1 ∧
      Witnesses ((fun x ↦ x - u) '' X) p B)
    (ht : RhombTiling S) (hc : CommonWindow S) (hd : d ≠ 0) :
    ∀ y ∈ closedBall (0 : ℂ) (L - 11),
      ∃ x ∈ badSites X ((fun x ↦ t + d * x) '' S) L (1 / (1000000 * B ^ 2)) ∪
        badSites ((fun x ↦ t + d * x) '' S) X L (1 / (1000000 * B ^ 2)), dist y x ≤ 11 := by
  intro y hy
  obtain ⟨u, hu, hus⟩ := hw y hy
  let η := 1 / (1000000 * B ^ 2)
  let Y := (fun x ↦ t + d * x) '' S
  have hY : (fun x ↦ (t - u) + d * x) '' S = (fun x ↦ x - u) '' Y := by
    rw [image_image]
    congr 1
    funext x
    ring
  have hn := nine_site_test (t := t - u) hB hus ht hc hd
  rw [hY, no_match_iff, Set.union_nonempty] at hn
  have lift {P Q : Set ℂ} (h : (badSites ((fun x ↦ x - u) '' P)
        ((fun x ↦ x - u) '' Q) 10 η).Nonempty) :
      ∃ x ∈ badSites P Q L η, dist y x ≤ 11 := by
    obtain ⟨_, ⟨⟨⟨x, hx, rfl⟩, hux⟩, hbad⟩⟩ := h
    have hxu : dist x u ≤ 10 := by simpa [dist_eq_norm] using hux
    have hdist : dist y x ≤ 11 := by linarith [dist_triangle y u x, dist_comm u x]
    refine ⟨x, ⟨⟨hx, mem_closedBall.mpr (by
      linarith [dist_triangle x y 0, mem_closedBall.mp hy, dist_comm x y])⟩, ?_⟩, hdist⟩
    intro v hv
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hbad (v - u) ⟨v, hv, rfl⟩
  rcases hn with h | h
  · obtain ⟨x, hx, hxy⟩ := lift h
    exact ⟨x, Or.inl hx, hxy⟩
  · obtain ⟨x, hx, hxy⟩ := lift h
    exact ⟨x, Or.inr hx, hxy⟩

/-- The two bad-site counts sum to at least the area ratio for the covering
disks. In particular the same bound applies to a deletion-only comparison. -/
theorem bad_count (hL : 11 ≤ L)
    (hX : (X ∩ closedBall 0 L).Finite) (hY : (Y ∩ closedBall 0 L).Finite)
    (h : ∀ y ∈ closedBall (0 : ℂ) (L - 11), ∃ x ∈ badSites X Y L η ∪ badSites Y X L η,
      dist y x ≤ 11) :
    (L - 11) ^ 2 / 121 ≤ ((badSites X Y L η).ncard : ℝ) + ((badSites Y X L η).ncard : ℝ) := by
  have hfin := (hX.subset (fun _ (hx : _ ∈ badSites X Y L η) ↦ hx.1)).union
    (hY.subset (fun _ (hx : _ ∈ badSites Y X L η) ↦ hx.1))
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 121)).mpr
  apply (sq_le_ncard_mul_sq_of_cover hfin (by linarith) (by norm_num) h).trans
  norm_num
  exact_mod_cast ncard_union_le (badSites X Y L η) (badSites Y X L η)

private theorem bad_near_edit {e f : CropEdits} (hη : 0 ≤ η)
    (hm : Matches (e.apply id X) (f.apply id Y) L η) {x : ℂ}
    (hx : x ∈ badSites X Y L η) :
    ∃ v ∈ (↑e.deleted : Set ℂ) ∪ ↑f.inserted, dist x v ≤ η := by
  by_cases hdel : x ∈ e.deleted
  · exact ⟨x, Or.inl hdel, by simpa⟩
  obtain ⟨y, hy, hxy⟩ := (matches_iff.mp hm).1 x
    ⟨Or.inl ⟨x, ⟨hx.1.1, hdel⟩, rfl⟩, hx.1.2⟩
  rcases hy with ⟨v, hv, rfl⟩ | hy
  · exact ((hx.2 _ hv.1).not_ge hxy).elim
  · exact ⟨y, Or.inr hy, hxy⟩

private theorem matches_symm (h : Matches X Y L η) : Matches Y X L η :=
  matches_iff.mpr ⟨(matches_iff.mp h).2, (matches_iff.mp h).1⟩

/-- Newly inserted sites require no separation. Each original bad site must
either have been deleted or have an insertion nearby. -/
theorem edit_lower_bound {e f : CropEdits} (hL : 11 ≤ L) (hη : 0 ≤ η)
    (h : ∀ y ∈ closedBall (0 : ℂ) (L - 11),
      ∃ x ∈ badSites X Y L η ∪ badSites Y X L η, dist y x ≤ 11)
    (hm : Matches (e.apply id X) (f.apply id Y) L η) :
    (L - 11) ^ 2 / (11 + η) ^ 2 ≤ (e.cost : ℝ) + f.cost := by
  classical
  let U : Finset ℂ := (e.deleted ∪ f.inserted) ∪ (f.deleted ∪ e.inserted)
  have hcov : ∀ y ∈ closedBall (0 : ℂ) (L - 11), ∃ v ∈ (↑U : Set ℂ), dist y v ≤ 11 + η := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := h y hy
    rcases hx with hx | hx
    · obtain ⟨v, hv, hxv⟩ := bad_near_edit hη hm hx
      exact ⟨v, Finset.mem_union_left _ (by simpa using hv), by linarith [dist_triangle y x v]⟩
    · obtain ⟨v, hv, hxv⟩ := bad_near_edit hη (matches_symm hm) hx
      exact ⟨v, Finset.mem_union_right _ (by simpa using hv), by linarith [dist_triangle y x v]⟩
  have hcard : U.card ≤ e.cost + f.cost := calc
    _ ≤ (e.deleted ∪ f.inserted).card + (f.deleted ∪ e.inserted).card :=
      Finset.card_union_le _ _
    _ ≤ e.cost + f.cost := by
      unfold CropEdits.cost
      linarith [Finset.card_union_le e.deleted f.inserted,
        Finset.card_union_le f.deleted e.inserted]
  apply (div_le_iff₀ (by positivity : 0 < (11 + η) ^ 2)).mpr
  apply (sq_le_ncard_mul_sq_of_cover U.finite_toSet (by linarith) (by linarith) hcov).trans
  rw [Set.ncard_coe_finset]
  gcongr
  exact_mod_cast hcard

theorem edit_lower_bound_quadratic {e f : CropEdits} (hL : 22 ≤ L) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (h : ∀ y ∈ closedBall (0 : ℂ) (L - 11),
      ∃ x ∈ badSites X Y L η ∪ badSites Y X L η, dist y x ≤ 11)
    (hm : Matches (e.apply id X) (f.apply id Y) L η) :
    L ^ 2 / 576 ≤ (e.cost : ℝ) + f.cost := by
  refine le_trans ?_ (edit_lower_bound (by linarith) hη h hm)
  calc
    _ = (L / 2) ^ 2 / 12 ^ 2 := by ring
    _ ≤ _ := by gcongr <;> linarith

private theorem CropEdits.near_moved (e : CropEdits) {f : ℂ → ℂ}
    (hκ : 0 ≤ κ) (hf : ∀ x, dist x (f x) ≤ κ) :
    (∀ x ∈ e.apply id X, ∃ y ∈ e.apply f X, dist x y ≤ κ) ∧
    (∀ y ∈ e.apply f X, ∃ x ∈ e.apply id X, dist y x ≤ κ) := by
  constructor
  · rintro _ (⟨x, hx, rfl⟩ | hx)
    · exact ⟨f x, Or.inl ⟨x, hx, rfl⟩, hf x⟩
    · exact ⟨_, Or.inr hx, by simpa⟩
  · rintro _ (⟨x, hx, rfl⟩ | hx)
    · exact ⟨x, Or.inl ⟨x, hx, rfl⟩, by rw [dist_comm]; exact hf x⟩
    · exact ⟨_, Or.inr hx, by simpa⟩

/-- Pull a match back to the original coordinates. Coincident moved sites
still refer to their original coordinates for deletion accounting. -/
theorem matches_of_moved {e f : CropEdits} {u v : ℂ → ℂ} (hκ : 0 ≤ κ)
    (hu : ∀ x, dist x (u x) ≤ κ) (hv : ∀ y, dist y (v y) ≤ κ)
    (hm : Matches (e.apply u X) (f.apply v Y) (L + κ) (η - 2 * κ)) :
    Matches (e.apply id X) (f.apply id Y) L η := by
  obtain ⟨hX, hX'⟩ := e.near_moved (X := X) hκ hu
  obtain ⟨hY, hY'⟩ := f.near_moved (X := Y) hκ hv
  have pull {A A' C C' : Set ℂ}
      (ha : ∀ x ∈ A, ∃ y ∈ A', dist x y ≤ κ)
      (hc : ∀ x ∈ C', ∃ y ∈ C, dist x y ≤ κ)
      (hm : ∀ x ∈ A' ∩ closedBall 0 (L + κ), ∃ y ∈ C', dist x y ≤ η - 2 * κ) :
      ∀ x ∈ A ∩ closedBall 0 L, ∃ y ∈ C, dist x y ≤ η := by
    intro x hx
    obtain ⟨a, ha', hxa⟩ := ha x hx.1
    have hac : a ∈ closedBall (0 : ℂ) (L + κ) := mem_closedBall.mpr (by
      linarith [dist_triangle a x 0, dist_comm a x, mem_closedBall.mp hx.2])
    obtain ⟨b, hb, hab⟩ := hm a ⟨ha', hac⟩
    obtain ⟨y, hy, hby⟩ := hc b hb
    exact ⟨y, hy, by linarith [dist_triangle x a y, dist_triangle a b y]⟩
  exact matches_iff.mpr ⟨pull hX hY' (matches_iff.mp hm).1, pull hY hX' (matches_iff.mp hm).2⟩

end TDCSG.Five.GoldenPair

end
