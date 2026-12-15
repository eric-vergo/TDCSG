/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MidpointLensWalk
public import TDCSG.Family.RepeatWord
public import TDCSG.Family.ShiftWord

/-!
# One word for a common fivefold centre walk

Each oriented edge is implemented by two rotations about its endpoint centres.
A walk present in every window of a family gives the same word on every seed.
-/

@[expose] public section

open Complex Metric Set Relation TDCSG.CriticalRadius TDCSG.Family TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5

private noncomputable def sitePoint (a : Label) (z : ℂ) : ℂ :=
  z + 2 * (weight a : ℂ) - 2 * proj a

private theorem globalWord_replicate_turn (l : Letter) (k : ℕ) (z : ℂ) :
    globalWord 5 (List.replicate k l) z = l.center + l.factor 5 ^ k * (z - l.center) := by
  induction k generalizing z with
  | zero => simp [globalWord]
  | succ k ih =>
    rw [List.replicate_succ, globalWord, ih, Letter.glob, add_sub_cancel_left, pow_succ, mul_assoc]

private theorem wordValid_replicate_turn {r : ℝ} {l : Letter} {z : ℂ}
    (k : ℕ) (hz : z ∈ closedBall l.center r) : WordValid 5 r (List.replicate k l) z z := by
  induction k generalizing z with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ]
    have hnext : l.glob 5 z ∈ closedBall l.center r := by
      rwa [mem_closedBall, l.dist_glob 5, ← mem_closedBall]
    exact ⟨hz, hz, ih hnext⟩

private theorem common_oriented_edge {ι : Type*} {r : ι → ℝ} {z : ι → ℂ}
    {a : Label} {j : Fin 5} (ha : weight a = 0)
    (h : ∀ i, InWindow (r i) ((z i + 1) / 2) a ∧
      InWindow (r i) ((z i + 1) / 2) (a + basis j)) :
    ∃ w, (∀ p, globalWord 5 w (sitePoint a p) = sitePoint (a + basis j) p) ∧
      ∀ i, WordValid 5 (r i) w (sitePoint a (z i)) (sitePoint a (z i)) := by
  let u := List.replicate (-j).val Letter.aInv
  let v := List.replicate (-j).val Letter.bInv
  have hl (p : ℂ) : globalWord 5 u (sitePoint a p) =
      leftCenter + dir (-j) * (2 * ((p + 1) / 2 - proj a)) := by
    rw [globalWord_replicate_turn]
    change leftCenter + dir (-j) * (sitePoint a p - leftCenter) = _
    simp only [sitePoint, ha, Int.cast_zero, mul_zero, add_zero, leftCenter]
    ring
  have hr (p : ℂ) : globalWord 5 v (sitePoint (a + basis j) p) =
      rightCenter + dir (-j) * (2 * ((p + 1) / 2 - proj (a + basis j))) := by
    rw [globalWord_replicate_turn]
    change rightCenter + dir (-j) * (sitePoint (a + basis j) p - rightCenter) = _
    simp only [sitePoint, map_add weight, weight_basis, ha, zero_add, Int.cast_one, rightCenter]
    ring
  have he (p : ℂ) : globalWord 5 u (sitePoint a p) =
      globalWord 5 v (sitePoint (a + basis j) p) := by
    rw [hl, hr]
    have hj : dir (-j) * dir j = 1 := by rw [← dir_add, neg_add_cancel, dir_zero]
    simp only [leftCenter, rightCenter, map_add, proj_basis]
    linear_combination 2 * hj
  refine ⟨u ++ v.reverse.map inverseLetter, fun p ↦ by
    rw [globalWord_append, he, globalWord_reverse_inverse], fun i ↦ ?_⟩
  have fit {b : Label} (hb : InWindow (r i) ((z i + 1) / 2) b) :
      ‖2 * ((z i + 1) / 2 - proj b)‖ ≤ r i := by
    rw [InWindow, norm_sub_rev] at hb
    rw [norm_mul, Complex.norm_two]
    linarith
  have hu : WordValid 5 (r i) u (sitePoint a (z i)) (sitePoint a (z i)) := by
    apply wordValid_replicate_turn
    rw [mem_closedBall, dist_eq_norm]
    change ‖sitePoint a (z i) - leftCenter‖ ≤ r i
    have hform : sitePoint a (z i) - leftCenter = 2 * ((z i + 1) / 2 - proj a) := by
      simp only [sitePoint, ha, Int.cast_zero, mul_zero, add_zero, leftCenter]
      ring
    rw [hform]
    exact fit (h i).1
  have hv :
      WordValid 5 (r i) v (sitePoint (a + basis j) (z i)) (sitePoint (a + basis j) (z i)) := by
    apply wordValid_replicate_turn
    rw [mem_closedBall, dist_eq_norm]
    change ‖sitePoint (a + basis j) (z i) - rightCenter‖ ≤ r i
    have hform : sitePoint (a + basis j) (z i) - rightCenter =
        2 * ((z i + 1) / 2 - proj (a + basis j)) := by
      simp only [sitePoint, map_add weight, weight_basis, ha, zero_add, Int.cast_one, rightCenter]
      ring
    rw [hform]
    exact fit (h i).2
  refine (wordValid_append_iff _ _ _).mpr ⟨hu, ?_⟩
  rw [he]
  exact wordValid_reverse_inverse hv

private theorem common_edge {ι : Type*} [Nonempty ι] {r : ι → ℝ} {z : ι → ℂ}
    {a b : Label} (h : ∀ i, (centerGraph (r i) ((z i + 1) / 2)).Adj a b) :
    ∃ w, (∀ p, globalWord 5 w (sitePoint a p) = sitePoint b p) ∧
      ∀ i, WordValid 5 (r i) w (sitePoint a (z i)) (sitePoint a (z i)) := by
  have hs (i : ι) : InWindow (r i) ((z i + 1) / 2) a ∧
      InWindow (r i) ((z i + 1) / 2) b :=
    ⟨(site_of_adj (h i).symm).2, (site_of_adj (h i)).2⟩
  inhabit ι
  rcases centerGraph_adj.mp (h default) with ⟨ha, ⟨j, rfl⟩, -, -⟩ | ⟨hb, ⟨j, rfl⟩, -, -⟩
  · exact common_oriented_edge ha hs
  · obtain ⟨w, hg, hv⟩ := common_oriented_edge hb (fun i ↦ ⟨(hs i).2, (hs i).1⟩)
    refine ⟨w.reverse.map inverseLetter, fun p ↦ ?_, fun i ↦ ?_⟩
    · rw [← hg, globalWord_reverse_inverse]
    · rw [← hg]
      exact wordValid_reverse_inverse (hv i)

/-- A common centre walk to a weight-zero label is a single translation word,
valid at every indexed seed with its specified radius. -/
theorem exists_word_of_common_centerWalk {ι : Type*} [Nonempty ι] {r : ι → ℝ} {z : ι → ℂ}
    {a b : Label} (hb : b ∈ ({0, basis 0} : Set Label)) (ha : weight a = 0)
    (h : ReflTransGen (fun i j ↦ ∀ k, (centerGraph (r k) ((z k + 1) / 2)).Adj i j) b a) :
    ∃ w, (∀ p, globalWord 5 w p = p - 2 * proj a) ∧
      ∀ i, WordValid 5 (r i) w (z i) (z i) := by
  have start (p : ℂ) : sitePoint b p = p := by
    rcases hb with rfl | rfl <;> simp [sitePoint]
  suffices ∃ w, (∀ p, globalWord 5 w p = sitePoint a p) ∧
      ∀ i, WordValid 5 (r i) w (z i) (z i) by
    simpa only [sitePoint, ha, Int.cast_zero, mul_zero, add_zero] using this
  clear ha hb
  induction h with
  | refl => exact ⟨[], fun p ↦ (start p).symm, fun _ ↦ trivial⟩
  | tail _ he ih =>
    obtain ⟨w, hw, hv⟩ := ih
    obtain ⟨u, hu, hu'⟩ := common_edge he
    refine ⟨w ++ u, fun p ↦ by rw [globalWord_append, hw, hu], fun i ↦ ?_⟩
    exact (wordValid_append_iff _ _ _).mpr ⟨hv i, by rw [hw]; exact hu' i⟩

/-- A single translation word brings the nearby seed close to zero. It is valid at
every seed whose window contains the critical window and the nearby window. -/
theorem exists_midpoint_descent_word {x m : ℂ} {t δ : ℝ}
    (hx : seedThreshold 5 x = R) (hm : dist x m < 1 / 5)
    (ht : t ≤ 23 / 10) (hδ : 0 < δ) (hδt : δ < t - R) :
    ∃ w, ‖globalWord 5 w m‖ ≤ δ ∧
      ∀ (ρ : ℝ) (z : ℂ), dist z x ≤ ρ → dist z m + t ≤ ρ + R →
        WordValid 5 (ρ + R) w z z := by
  obtain ⟨a, ha, hsmall, b, hb, hab⟩ := exists_midpoint_centerWalk hx hm ht hδ hδt
  let I := {p : ℝ × ℂ // dist p.2 x ≤ p.1 ∧ dist p.2 m + t ≤ p.1 + R}
  let r (i : I) := i.val.1 + R
  let z (i : I) := i.val.2
  let : Nonempty I := ⟨⟨(dist m x + |t - R|, m), by
    constructor
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [dist_self, zero_add]
      linarith [le_abs_self (t - R), show 0 ≤ dist m x from dist_nonneg]⟩⟩
  obtain ⟨w, hg, hw⟩ := exists_word_of_common_centerWalk (r := r) (z := z) hb ha
    (ReflTransGen.mono (fun _ _ h (i : I) ↦ h i.val.1 i.val.2 i.property.1 i.property.2) _ _ hab)
  exact ⟨w, by rwa [hg], fun ρ p hpx hpm ↦ hw ⟨(ρ, p), hpx, hpm⟩⟩

end TDCSG.Walls.FiniteCut
