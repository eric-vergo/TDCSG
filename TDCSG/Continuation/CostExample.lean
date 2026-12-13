/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RadiusEndpoint

/-!
# A missed continuation radius by escape to infinity

Each horizontal unit step costs one. A vertical unit step at abscissa (x) costs
(1 + 1/(1+|x|)). Conjugating a vertical step by longer and longer horizontal
translations gives the same global motion at costs decreasing to one.
-/

@[expose] public section

open scoped ENNReal

namespace TDCSG.Continuation.Escape

/-- The four directions of the integer lattice. -/
inductive Step
  | east
  | west
  | north
  | south

def back : Step → Step
  | .east => .west
  | .west => .east
  | .north => .south
  | .south => .north

noncomputable def shift : Step → ℝ × ℝ
  | .east => (1, 0)
  | .west => (-1, 0)
  | .north => (0, 1)
  | .south => (0, -1)

noncomputable def cost (i : Step) (x : ℝ × ℝ) : ℝ :=
  match i with
  | .east | .west => 1
  | .north | .south => 1 + 1 / (1 + |x.1|)

/-- A finite alphabet of reversible translations with continuous positive activation costs. -/
noncomputable def grid : System Step (ℝ × ℝ) where
  act i x := x + shift i
  cost := cost
  back := back
  cost_nonneg i x := by cases i <;> simp only [cost] <;> positivity
  isometry i := isometry_add_right _
  continuous_cost i := by
    cases i <;> unfold cost <;> fun_prop (disch := intro x; positivity)
  undo i x := by cases i <;> ext <;> simp [back, shift]
  reverse_cost i x := by cases i <;> simp [cost, back, shift]

/-- Unit vertical translation on the entire plane. -/
noncomputable def up (x : ℝ × ℝ) : ℝ × ℝ := (x.1, x.2 + 1)

private theorem horizontal (i : Step) (hi : i = .east ∨ i = .west) (k : ℕ) (x : ℝ × ℝ) :
    grid.run (List.replicate k i) x = (x.1 + k * (shift i).1, x.2) ∧
    grid.price (List.replicate k i) x ≤ 1 := by
  induction k generalizing x with
  | zero => simp [System.run, System.price]
  | succ k ih =>
    rw [List.replicate_succ, System.run, System.price, (ih _).1, max_le_iff]
    refine ⟨?_, ?_, (ih _).2⟩
    · rcases hi with rfl | rfl <;> ext <;> simp [grid, shift] <;> ring
    · rcases hi with rfl | rfl <;> exact le_rfl

/-- Every radius above one admits a global witness. -/
theorem exists_below {r : ℝ} (hr : 1 < r) :
    ∃ w, grid.run w = up ∧ grid.price w 0 < r := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
  let e := List.replicate k Step.east
  let w := List.replicate k Step.west
  have he := horizontal .east (Or.inl rfl) k
  have hw := horizontal .west (Or.inr rfl) k
  refine ⟨e ++ .north :: w, ?_, ?_⟩
  · funext x
    unfold e w
    rw [System.run_append, System.run, (hw _).1, (he _).1]
    ext <;> simp [grid, shift, up]
  · unfold e w
    rw [System.price_append, max_lt_iff, System.price, max_lt_iff]
    refine ⟨(he _).2.trans_lt hr, ?_, (hw _).2.trans_lt hr⟩
    rw [(he _).1]
    norm_num [grid, cost, shift, add_comm (1 : ℝ) (k : ℝ)]
    simp only [one_div] at hk
    linarith

private theorem snd_fixed (w : List Step) (x : ℝ × ℝ) (h : grid.price w x ≤ 1) :
    (grid.run w x).2 = x.2 := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [System.price, max_le_iff] at h
    rw [System.run, ih _ h.2]
    have hc := h.1
    cases i <;> simp [grid, shift, cost] at hc ⊢ <;>
      linarith [abs_nonneg x.1]

/-- Even prescribing only the endpoint, no word realizes cost one. -/
theorem missed_endpoint (w : List Step) (h : grid.run w 0 = up 0) : 1 < grid.price w 0 := by
  by_contra! hc
  have he := snd_fixed w 0 hc
  rw [h] at he
  simp [up] at he

theorem missed_motion (w : List Step) (h : grid.run w = up) : 1 < grid.price w 0 :=
  missed_endpoint w (congrFun h 0)

/-- Both infima equal one, though every word to this endpoint costs strictly more. -/
theorem radius_and_endpoint : grid.radius up 0 = 1 ∧ grid.endpoint 0 (up 0) = 1 := by
  have hu : grid.radius up 0 ≤ 1 := by
    apply le_of_forall_gt
    intro c hc
    obtain ⟨r, hr, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
    have hp : 0 < r := ENNReal.ofReal_pos.mp (zero_lt_one.trans h₁)
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hp] at h₁
    exact ((grid.radius_lt_ofReal_iff hp).mpr (exists_below h₁)).trans h₂
  have hl : 1 ≤ grid.endpoint 0 (up 0) := by
    by_contra! h
    obtain ⟨w, hw, hc⟩ := grid.endpoint_lt_iff.mp h
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at hc
    exact hc.not_ge (missed_endpoint w hw).le
  have hm := grid.endpoint_le_radius up 0
  exact ⟨hu.antisymm (hl.trans hm), (hm.trans hu).antisymm hl⟩

end TDCSG.Continuation.Escape

end
