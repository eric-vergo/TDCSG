/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ScanBasic
import Mathlib.Data.Set.Finite.List

/-!
# Stability of finite disk transcripts

The observations are the closed-disk membership bits of actual signed turns,
including the bits of turns that idle.
-/

@[expose] public section

open Filter Metric Set TDCSG.CriticalRadius
open scoped Topology

namespace TDCSG.Scan

/-- Matching records on every signed word of the indicated length or shorter. -/
def Same (n : ℕ) (r : ℝ) (N : ℕ) (x y : ℂ) : Prop :=
  ∀ w : List Letter, w.length ≤ N → bits n r w x = bits n r w y

/-- No rim contact can occur at a pre-letter site of the indicated depth. -/
def OffRims (n : ℕ) (r : ℝ) (N : ℕ) (x : ℂ) : Prop :=
  ∀ (w : List Letter) (_ : w.length < N) (l : Letter), dist (applyWord n r w x) l.center ≠ r

private theorem finite_letter : Finite Letter :=
  Finite.of_surjective (fun i : Fin 4 ↦ ![Letter.a, .aInv, .b, .bInv] i) (by
    intro l
    cases l
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])

/-- Away from the queried rims the entire bounded record is locally constant. -/
theorem OffRims.eventually_same {n N : ℕ} {r : ℝ} {x : ℂ} (h : OffRims n r N x) :
    ∀ᶠ y in 𝓝 x, Same n r N x y := by
  let : Finite Letter := finite_letter
  apply (List.finite_length_le Letter N).eventually_all.mpr
  intro w hw
  induction w using List.reverseRecOn with
  | nil => exact Eventually.of_forall fun _ ↦ rfl
  | append_singleton w l ih =>
    have hw' : w.length < N := by
      have : (w ++ [l]).length ≤ N := hw
      simpa only [List.length_append, List.length_singleton, Nat.succ_le_iff] using this
    let d := dist (applyWord n r w x) l.center
    have hne : d ≠ r := h w hw' l
    have hd : 0 < |d - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
    filter_upwards [ih hw'.le, ball_mem_nhds x hd] with y hy he
    have hdist : |d - dist (applyWord n r w y) l.center| < |d - r| := by
      calc
        _ ≤ dist (applyWord n r w x) (applyWord n r w y) := abs_dist_sub_le _ _ _
        _ = dist y x := (dist_eq hy).trans (dist_comm x y)
        _ < _ := mem_ball.mp he
    rw [bits_append, bits_append, hy]
    apply congrArg (bits n r w y ++ ·)
    refine bits_cons_eq.mpr ⟨?_, rfl⟩
    rw [mem_closedBall, mem_closedBall]
    change d ≤ r ↔ _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hdist
      simp [hlt.le, show dist (applyWord n r w y) l.center ≤ r by
        linarith [(abs_lt.mp hdist).1]]
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
      simp [hgt.not_ge, show ¬dist (applyWord n r w y) l.center ≤ r by
        linarith [(abs_lt.mp hdist).2]]

/-- Matching the records of each endpoint preserves validity on the segment
joining them, including the singleton segment for one endpoint. -/
theorem wordValid_iff_of_bits_eq {n : ℕ} {r : ℝ} {w : List Letter} {x y a b : ℂ}
    (hx : bits n r w x = bits n r w a) (hy : bits n r w y = bits n r w b) :
    WordValid n r w x y ↔ WordValid n r w a b := by
  induction w generalizing x y a b with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨hx, hxt⟩ := bits_cons_eq.mp hx
    obtain ⟨hy, hyt⟩ := bits_cons_eq.mp hy
    rw [WordValid, WordValid]
    refine ⟨fun ⟨h₁, h₂, ht⟩ ↦ ⟨hx.mp h₁, hy.mp h₂, ?_⟩,
      fun ⟨h₁, h₂, ht⟩ ↦ ⟨hx.mpr h₁, hy.mpr h₂, ?_⟩⟩
    · rw [Letter.perm_apply_of_mem h₁, Letter.perm_apply_of_mem (hx.mp h₁)] at hxt
      rw [Letter.perm_apply_of_mem h₂, Letter.perm_apply_of_mem (hy.mp h₂)] at hyt
      exact (ih hxt hyt).mp ht
    · rw [Letter.perm_apply_of_mem (hx.mpr h₁), Letter.perm_apply_of_mem h₁] at hxt
      rw [Letter.perm_apply_of_mem (hy.mpr h₂), Letter.perm_apply_of_mem h₂] at hyt
      exact (ih hxt hyt).mpr ht

end TDCSG.Scan

end
