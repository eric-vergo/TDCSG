/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PathPattern
public import TDCSG.Walls.Normal
public import TDCSG.Walls.NormalActive
public import TDCSG.Walls.PathExpose
public import TDCSG.Walls.SwitchMinimum

/-!
# Visible terminal tests at optimal switch cost

Every weight-zero label has a single shortest paired-run program whose final
left test is a jump at every positive radius. Its cost is the label's switch
length. Thus the normalized jump centres agree with all terminal test centres
at every budget and stabilize locally for rational Fibonacci budgets.
-/

@[expose] public section

open Filter TDCSG.Family TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Exterior

/-- A jump at the terminal left test, with every preceding test active. -/
def TerminalJump (r : ℝ) (w : List Letter) : Prop :=
  ∃ x, Active 5 r w x ∧ dist x (pull 5 w .a) = r ∧
    ¬ ContinuousAt (run 5 r (w ++ [.a])) x

/-- A shortest program with run lengths at most five works at all positive radii. -/
theorem exists_visible_runPairs (a : Label) (ha : weight a = 0) :
    ∃ n w, RunPairs (· ≤ 5) [] n w ∧ 2 * n = switchLength a ∧
      pull 5 w .a = -1 + 2 * proj a ∧ ∀ r : ℝ, 0 < r → TerminalJump r w := by
  by_cases hz : a = 0
  · subst a
    refine ⟨0, [], .zero, by simp, ?_, fun r hr ↦ ?_⟩
    · rw [map_zero, mul_zero, add_zero]
      rfl
    exact jump_of_exposing_normal (n := 5) (w := []) (l := .a) (ν := 1) (by decide) hr
      one_ne_zero (by simp)
  obtain ⟨ν, hp, hd⟩ := exists_terminal_normal a ha hz
  obtain ⟨w, hw, he, ht⟩ := exists_exposed_runPairs_of_lt_terminal ha ν hp hd
  have hn : ν ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨n, _, _, hlen, _⟩ := exists_runPairs_of_label [] a ha
  exact ⟨_, w, hw, by omega, he, fun _ hr ↦ jump_of_exposing_normal (by decide) hr hn ht⟩

/-- The shortest visible program is optimal even among programs allowing arbitrarily
long nonempty forward runs. -/
theorem isLeast_visible_switches {r : ℝ} (hr : 0 < r) (a : Label) (ha : weight a = 0) :
    IsLeast {s : ℕ | ∃ n w, RunPairs (fun _ ↦ True) [] n w ∧ 2 * n = s ∧
      pull 5 w .a = -1 + 2 * proj a ∧ TerminalJump r w} (switchLength a) := by
  constructor
  · obtain ⟨n, w, hw, hn, he, ht⟩ := exists_visible_runPairs a ha
    refine ⟨n, w, ?_, hn, he, ht r hr⟩
    clear hn he ht
    induction hw with
    | zero => exact .zero
    | snoc _ hu hv _ _ ih => exact .snoc ih hu hv trivial trivial
  · rintro _ ⟨n, w, hw, rfl, he, _⟩
    obtain ⟨b, hb, hlen, hp⟩ := hw.exists_label
    rw [show pull 5 [] .a = -1 from rfl, he] at hp
    have hab : a = b := eq_of_weight_proj (ha.trans hb.symm) (by linear_combination hp / 2)
    exact hab.symm ▸ hlen

/-- A terminal centre witnessed by an actual jump with at most m pairs. -/
def VisibleCenter (r : ℝ) (m : ℕ) (c : ℂ) : Prop :=
  ∃ n ≤ m, ∃ w, RunPairs (· ≤ 5) [] n w ∧ pull 5 w .a = c ∧ TerminalJump r w

/-- The jump requirement costs no extra switches. -/
theorem visibleCenter_iff {r : ℝ} (hr : 0 < r) (m : ℕ) (c : ℂ) :
    VisibleCenter r m c ↔
      ∃ a : Label, weight a = 0 ∧ switchLength a ≤ 2 * m ∧ c = -1 + 2 * proj a := by
  constructor
  · rintro ⟨n, hn, w, hw, he, _⟩
    exact (exists_runPairs_pull_iff m c).mp ⟨n, hn, w, hw, he⟩
  · rintro ⟨a, ha, hlen, rfl⟩
    obtain ⟨n, w, hw, hn, he, ht⟩ := exists_visible_runPairs a ha
    exact ⟨n, by omega, w, hw, he, ht r hr⟩

/-- Exactly the signed golden roots attain the innermost nonzero visible
displacements throughout the corresponding Fibonacci budget interval. -/
theorem visible_minimum_iff {r : ℝ} (hr : 0 < r) (k m : ℕ) (a : Label)
    (ha : weight a = 0) (hne : a ≠ 0) (hlo : Nat.fib (k + 2) ≤ m)
    (hhi : m < Nat.fib (k + 3)) :
    VisibleCenter r m (-1 + 2 * proj a) ∧ ‖proj a‖ ≤ shortChord * (φ - 1) ^ k ↔
      IsGoldenRoot k a := by
  rw [← switch_minimum_iff k m a ha hne hlo hhi, visibleCenter_iff hr]
  refine and_congr_left fun _ ↦ ⟨?_, fun hl ↦ ⟨a, ha, hl, rfl⟩⟩
  rintro ⟨b, hb, hl, he⟩
  have hab : a = b := eq_of_weight_proj (ha.trans hb.symm) (by linear_combination he / 2)
  exact hab.symm ▸ hl

/-- Observation coordinates of centres of terminal jumps at the given pair budget. -/
def visiblePattern (r : ℝ) (k m : ℕ) : Set ℂ :=
  {z | VisibleCenter r m (-1 + 2 * (((φ : ℂ) - 1) ^ k * z))}

/-- Exact agreement at every finite scale, globally in observation space. -/
theorem visiblePattern_eq {r : ℝ} (hr : 0 < r) (k m : ℕ) :
    visiblePattern r k m = runPairPattern k m := by
  ext z
  exact (visibleCenter_iff hr m _).trans (exists_runPairs_pull_iff m _).symm

/-- The stabilization threshold is uniform over all positive disk radii. -/
theorem eventually_visiblePattern_eq (p q : ℕ) (hq : 0 < q) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r →
      visiblePattern r k (p * Nat.fib (k + 2) / q) ∩ Metric.closedBall 0 R =
        rationalSwitchLimit p q ∩ Metric.closedBall 0 R := by
  filter_upwards [eventually_rationalRunPairPattern_eq p q hq R] with k hk r hr
  rw [visiblePattern_eq hr, hk]

end TDCSG.Exterior
