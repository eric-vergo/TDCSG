/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

open Set Metric TDCSG TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Five TDCSG.Five.Label TDCSG.Walls.StarModel TDCSG.Walls.AdaptiveRow
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Five.EdgeTranscript TDCSG.Walls.SwitchTable

namespace SwitchTableChecks

variable {m : ℕ} {E : Set ℂ}

/-- The edge labels are 012102, with a short pair of switches for coordinate one. -/
def order : Fin 3 × Bool ≃ Fin (2 * 3) :=
  (consecutive 3).trans ((Equiv.swap 1 4).trans (Equiv.swap 1 2))

def table (i : Fin (2 * 3)) := walk order (fun _ ↦ false) i.val

theorem distinct : Function.Injective table := by
  intro i k h
  have hd : ∀ a b, (∀ j, table a j = table b j) → a = b := by decide
  exact hd i k (congrFun h)

theorem unusual : ¬ ∃ (p : Equiv.Perm (Fin 3)) (v : Word 3),
    ∀ i j, table i j = (v j ^^ Tiling.PatternSynthesis.row i (p j)) := by
  rintro ⟨p, v, hp⟩
  have h : table 1 0 = table 4 0 := by decide
  rw [hp, hp] at h
  have hd : ∀ (b : Bool) (j : Fin 3),
      (b ^^ Tiling.PatternSynthesis.row 1 j) ≠ (b ^^ Tiling.PatternSynthesis.row 4 j) := by
    decide
  exact hd _ _ h

theorem six (hE : ¬ RelativelyDense E) :
    ∃ u, Function.Injective u ∧ Installed 4 E u (fun _ ↦ false) table := by
  obtain ⟨a, -, hi, h⟩ := install necklaceRadius_five_lt_four.le hE order (fun _ ↦ false)
  exact ⟨_, hi, h⟩

theorem delete_third {u : Fin 3 → ℂ} (h : Installed 4 E u (fun _ ↦ false) table)
    {z w : ℂ} (hz : z ∈ closedBall (seed (1 : Fin 6)) (width 4 6))
    (hw : w ∈ closedBall (seed (4 : Fin 6)) (width 4 6)) :
    ∀ j, j ≠ 2 → (u j ∈ sample z 0 4 ↔ u j ∈ sample w 0 4) := by
  apply (Installed.collision_iff (e := order) h {j | j ≠ 2}
    (show (1 : Fin 6) ≤ 4 by decide) hz hw).mpr
  intro j hj
  fin_cases j <;> first | decide | exact (hj rfl).elim

theorem wrap {u : Fin 3 → ℂ} (h : Installed 4 E u (fun _ ↦ false) table) :
    ∀ j, j ≠ 2 → (u j ∈ sample (seed (5 : Fin 6)) 0 4 ↔ u j ∈ sample (seed (0 : Fin 6)) 0 4) := by
  have hw := (width_pos necklaceRadius_five_lt_four.le 6).le
  exact (Installed.adjacent_iff (e := order) (i := 5) h 2 (mem_closedBall_self hw)
    (mem_closedBall_self hw)).mpr ⟨true, by decide⟩

theorem repeated (hE : ¬ RelativelyDense E) (v : Word 2) :
    ∃ u, Function.Injective u ∧ Installed 4 E u v (fun i ↦ walk (consecutive 2) v i.val) ∧
      walk (consecutive 2) v 0 = walk (consecutive 2) v 2 := by
  obtain ⟨a, -, hi, h⟩ := install necklaceRadius_five_lt_four.le hE (consecutive 2) v
  refine ⟨_, hi, h, (collision_iff _ _ (by decide)).mpr ?_⟩
  decide

theorem missing {T : Fin (2 * m) → Word m} {v : Word m} {u : Fin m → ℂ}
    (h : Installed 4 E u v T) (j : Fin m) (hj : ∀ i, T i j = v j) :
    ¬ Function.Injective T := by
  intro hi
  have hr := necklaceRadius_five_lt_four.le
  obtain ⟨e, he, -⟩ := center_switches hr u v
    (fun i ↦ h.2 i _ (mem_closedBall_self (width_pos hr _).le)) hi
  exact ((he _ j false).mp rfl).2 ((hj _).trans (hj _).symm)

theorem constant (hE : ¬ RelativelyDense E) :
    ∃ u, Installed 4 E u (fun _ ↦ false) (fun _ ↦ fun _ : Fin 1 ↦ false) ∧
      ¬ ∃ (e : Fin 1 × Bool ≃ Fin (2 * 1)) (v : Word 1),
        ∀ i : Fin 2, (fun _ ↦ false) = walk e v i.val := by
  obtain ⟨a, -, ha, ht⟩ := interval_test necklaceRadius_five_lt_four.le 2 hE 0 0 le_rfl
  refine ⟨fun _ ↦ internal a, ⟨fun _ ↦ ha, fun i z hz j ↦ ?_⟩, ?_⟩
  · simp [ht i z hz]
  · rintro ⟨e, v, he⟩
    let i := e (0, false)
    have hn := (walk_change_iff e v i 0).mpr ⟨false, rfl⟩
    exact hn (congrFun ((he i).symm.trans (he (Walls.SwitchTable.next i))) 0)

end SwitchTableChecks
