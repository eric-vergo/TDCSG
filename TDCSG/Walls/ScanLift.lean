/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Scan

/-!
# From a local scan to a globally returning experiment

A single fixed coarse schedule determines a route for every seed in each
record class. Repeating this schedule and running a local scan after every
possible route gives a uniform Hamming bound at linear cost.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius TDCSG.Supercritical

namespace TDCSG.Scan

variable {n : ℕ} {r δ : ℝ} {x y z : ℂ}

/-- Disagreements in chronological order. Unpaired entries also count,
though records for the same word always have equal lengths. -/
def mismatches : List Bool → List Bool → ℕ
  | [], b => b.length
  | a, [] => a.length
  | a :: u, b :: v => (if a = b then 0 else 1) + mismatches u v

theorem mismatches_eq_zero {a b : List Bool} : mismatches a b = 0 ↔ a = b := by
  induction a generalizing b with
  | nil => simp [mismatches]
  | cons a u ih =>
    cases b with
    | nil => simp [mismatches]
    | cons b v => by_cases h : a = b <;> simp [mismatches, h, ih]

private theorem mismatches_append {a b : List Bool} (c d : List Bool)
    (h : a.length = b.length) :
    mismatches (a ++ c) (b ++ d) = mismatches a b + mismatches c d := by
  induction a generalizing b with
  | nil => simp [List.eq_nil_of_length_eq_zero h.symm, mismatches]
  | cons a u ih =>
    cases b with
    | nil => simp at h
    | cons b v => simp [mismatches, ih (by simpa using h : u.length = v.length), add_assoc]

/-- Hamming distance between two records of a single experiment. -/
noncomputable def score (n : ℕ) (r : ℝ) (w : List Letter) (x y : ℂ) : ℕ :=
  mismatches (bits n r w x) (bits n r w y)

theorem score_append (n : ℕ) (r : ℝ) (u v : List Letter) (x y : ℂ) :
    score n r (u ++ v) x y = score n r u x y +
      score n r v (applyWord n r u x) (applyWord n r u y) := by
  simp only [score, bits_append]
  exact mismatches_append _ _ (by simp)

/-- One route works for the whole coarse-record class of a given seed.
Distances from that seed are preserved on the route. -/
theorem coarse_routes (hr : necklaceRadius 5 ≤ r) (hz : z ∈ openUnion r) (hd : 0 < δ) :
    ∃ (c : List Letter) (F : List (List Letter)), (∀ x, applyWord 5 r c x = x) ∧
      ∀ x ∈ closedUnion r, ∃ u ∈ F, ∀ y ∈ closedUnion r, bits 5 r c x = bits 5 r c y →
        applyWord 5 r u y ∈ ball z δ ∧ bits 5 r u x = bits 5 r u y := by
  classical
  obtain ⟨c, hc, hs⟩ := finite_scan hr (half_pos hd)
  obtain ⟨F, hf⟩ := finite_routes hr isOpen_ball ⟨z, mem_ball_self (half_pos hd), hz⟩
  refine ⟨c ++ schedule F.toList, F.toList, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [applyWord_append, apply_schedule, hc]
  obtain ⟨u, hu, hm⟩ := hf x hx
  refine ⟨u, Finset.mem_toList.mpr hu, fun y hy he ↦ ?_⟩
  obtain ⟨he', ht⟩ := bits_append_eq he
  rw [hc, hc] at ht
  have hb := bits_of_schedule ht (Finset.mem_toList.mpr hu)
  refine ⟨mem_ball.mpr ?_, hb⟩
  apply lt_of_le_of_lt (dist_triangle _ (applyWord 5 r u x) _)
  rw [dist_comm, dist_eq hb]
  linarith [hs _ hx _ hy he', mem_ball.mp hm]

private theorem score_cons (n : ℕ) (r : ℝ) (u : List Letter) (F : List (List Letter)) (x y : ℂ) :
    score n r (schedule (u :: F)) x y =
      score n r (u ++ undo u) x y + score n r (schedule F) x y := by
  rw [show schedule (u :: F) = (u ++ undo u) ++ schedule F from rfl, score_append,
    applyWord_append, apply_undo, applyWord_append, apply_undo]

private theorem route_score (n : ℕ) (r : ℝ) (x y : ℂ) {u : List Letter}
    {F : List (List Letter)} (hu : u ∈ F) (v : List Letter) :
    score n r v (applyWord n r u x) (applyWord n r u y) ≤
      score n r (schedule (F.map (· ++ v))) x y := by
  induction F with
  | nil => contradiction
  | cons a F ih =>
    rw [List.map_cons, score_cons]
    rcases List.mem_cons.mp hu with rfl | hm
    · rw [score_append, score_append]
      omega
    exact (ih hm).trans (Nat.le_add_left ..)

private theorem repeat_score (n : ℕ) (r : ℝ) (x y : ℂ) (c : List Letter)
    (F : List (List Letter)) (N : ℕ) :
    N * score n r c x y + score n r (schedule F) x y ≤
      score n r (schedule (List.replicate N c ++ F)) x y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.replicate_succ, List.cons_append, score_cons, score_append, Nat.succ_mul]
    omega

private theorem length_schedule (F : List (List Letter)) :
    (schedule F).length = 2 * (F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons u F ih =>
    rw [show schedule (u :: F) = (u ++ undo u) ++ schedule F from rfl,
      List.length_append, List.length_append, length_undo, ih, List.map_cons, List.sum_cons]
    ring

/-- A local experiment of any length extends to a predetermined returning word.
Either there are already `N` disagreements, or at least the local Hamming distance
is retained on a pair at the original separation. The overhead is uniform in
both `N` and the choice of local word, which need not itself return. -/
theorem lift_scan (hr : necklaceRadius 5 ≤ r) (hz : z ∈ openUnion r) (hd : 0 < δ) :
    ∃ C : ℕ, ∀ (N : ℕ) (v : List Letter), ∃ w : List Letter, (∀ x, applyWord 5 r w x = x) ∧
      w.length ≤ C * (N + v.length + 1) ∧ ∀ x ∈ closedUnion r, ∀ y ∈ closedUnion r,
        N ≤ score 5 r w x y ∨ ∃ p ∈ ball z δ, ∃ q ∈ ball z δ, dist p q = dist x y ∧
          score 5 r v p q ≤ score 5 r w x y := by
  obtain ⟨c, F, -, hf⟩ := coarse_routes hr hz hd
  refine ⟨2 * (c.length + (F.map List.length).sum + F.length), fun N v ↦ ?_⟩
  let G := F.map (· ++ v)
  refine ⟨schedule (List.replicate N c ++ G), apply_schedule 5 r _, ?_, fun x hx y hy ↦ ?_⟩
  · rw [length_schedule, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul]
    have hg : (G.map List.length).sum = (F.map List.length).sum + F.length * v.length := by
      simp [G, Function.comp_def, List.sum_map_add]
    rw [hg, mul_assoc, add_mul, add_mul, ← add_assoc, mul_comm N]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega)))
      (Nat.mul_le_mul_left _ (by omega)))
  have hb := repeat_score 5 r x y c G N
  by_cases he : bits 5 r c x = bits 5 r c y
  · obtain ⟨u, hu, hm⟩ := hf x hx
    obtain ⟨hy', hu'⟩ := hm y hy he
    exact .inr ⟨_, (hm x hx rfl).1, _, hy', dist_eq hu',
      (route_score 5 r x y hu v).trans ((Nat.le_add_left ..).trans hb)⟩
  have hp : 0 < score 5 r c x y := Nat.pos_of_ne_zero (mt mismatches_eq_zero.mp he)
  exact .inl ((Nat.le_mul_of_pos_right N hp).trans ((Nat.le_add_right ..).trans hb))

end TDCSG.Scan

end
