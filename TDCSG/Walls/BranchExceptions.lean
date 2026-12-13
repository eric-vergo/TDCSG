/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Branch

/-!
# Finite exceptional sets for the branch calculus

Two distinct test circles meet in at most two points. Two different branch
motions agree at most one point, since the motions are complex affine.
-/

@[expose] public section

open Set Metric TDCSG.Family
open scoped ComplexConjugate

namespace TDCSG.Exterior.Branch

noncomputable section

variable {n : ℕ} {r : ℝ} {a b x y : ℂ} {u v w : List Letter}

private theorem chord (hx : x ∈ sphere a r) (hy : y ∈ sphere a r) :
    conj (x - y) * ((x - a) * (y - a)) = (r : ℂ) ^ 2 * (y - x) := by
  rw [mem_sphere, dist_eq_norm] at hx hy
  have hx' := Complex.mul_conj' (x - a)
  have hy' := Complex.mul_conj' (y - a)
  rw [hx] at hx'
  rw [hy] at hy'
  simp only [map_sub] at hx' hy' ⊢
  linear_combination (y - a) * hx' - (x - a) * hy'

theorem finite_crossing (hab : a ≠ b) (r : ℝ) :
    (sphere a r ∩ sphere b r).Finite := by
  rcases (sphere a r ∩ sphere b r).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  apply ((finite_singleton (a + b - x)).insert x).subset
  intro y hy
  by_cases he : y = x
  · exact .inl he
  have hd : conj (x - y) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm he))
  have ht := mul_left_cancel₀ hd
    ((chord hx.1 hy.1).trans (chord hx.2 hy.2).symm)
  right
  change y = a + b - x
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  linear_combination -ht

/-- Distinct centres only. Repeated tests of one circle are a single wall. -/
def crossings (n : ℕ) (r : ℝ) (w : List Letter) : Set ℂ :=
  ⋃ a ∈ centres n w, ⋃ b ∈ centres n w \ {a}, sphere a r ∩ sphere b r

theorem finite_crossings (n : ℕ) (r : ℝ) (w : List Letter) :
    (crossings n r w).Finite :=
  (finite_centres n w).biUnion fun _ _ ↦
    ((finite_centres n w).sdiff).biUnion fun _ hb ↦
      finite_crossing (Ne.symm hb.2) r

theorem affine (n : ℕ) (w : List Letter) (x y t : ℂ) :
    globalWord n w (x + t * (y - x)) =
      globalWord n w x + t * (globalWord n w y - globalWord n w x) := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih => simp only [globalWord, l.glob_affine, ih]

/-- Unequal branch motions can agree at a single point, never along a nontrivial arc. -/
theorem coincidence_subsingleton (n : ℕ) (u v : List Letter) :
    {x | globalWord n u ≠ globalWord n v ∧
      globalWord n u x = globalWord n v x}.Subsingleton := by
  intro x hx y hy
  by_contra he
  apply hx.1
  funext z
  have hz : x + ((z - x) / (y - x)) * (y - x) = z := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he)), add_sub_cancel]
  rw [← hz, affine, affine, hx.2, hy.2]

/-- Potential isolated coincidences, independent of the radius. -/
def coincidences (n : ℕ) (w : List Letter) : Set ℂ :=
  ⋃ m ∈ masks w, ⋃ k ∈ masks w,
    {x | globalWord n (kept [] w m) ≠ globalWord n (kept [] w k) ∧
      globalWord n (kept [] w m) x = globalWord n (kept [] w k) x}

theorem finite_coincidences (n : ℕ) (w : List Letter) : (coincidences n w).Finite :=
  (finite_masks w).biUnion fun _ _ ↦
    (finite_masks w).biUnion fun _ _ ↦ (coincidence_subsingleton n _ _).finite

theorem eq_of_not_coincidence {m k : List Bool} (hm : m ∈ masks w) (hk : k ∈ masks w)
    (hx : x ∉ coincidences n w)
    (he : globalWord n (kept [] w m) x = globalWord n (kept [] w k) x) :
    globalWord n (kept [] w m) = globalWord n (kept [] w k) := by
  by_contra h
  exact hx (mem_biUnion hm (mem_biUnion hk ⟨h, he⟩))

end

end TDCSG.Exterior.Branch

end
