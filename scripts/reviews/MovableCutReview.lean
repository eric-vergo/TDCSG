/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream checks for movable cuts -/

open Set TDCSG.Five
open scoped goldenRatio
open TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.MovableCutReview

local notation "O" => orbit 5 5 radius radius 0

/-- The 32-row menu at the switch cannot use only centered witnesses. -/
theorem offset_needed :
    ∃ z : Fin 16 × Site → ℂ, (∀ x, z x ∈ O) ∧
      MovableTable z (@Tiling.PatternSynthesis.row 16) ∧
      ∃ i : Fin 32, ¬ ∃ θ b, StrictCut z θ 0 (Tiling.PatternSynthesis.row i) b := by
  classical
  obtain ⟨hz, hm⟩ := movable_menu (m := 16) (by decide) (by decide) (twice 16) (fun _ ↦ false)
  simp only [twice_walk] at hm
  refine ⟨_, hz, hm, ?_⟩
  by_contra! hc
  have h := centered_bound hz (Tiling.PatternSynthesis.row_injective 16) hc
  omega

/-- The obstruction at seventeen applies even when a placement may have extra words. -/
theorem no_containment_at_seventeen {z : Fin 17 × Site → ℂ}
    (hz : Function.Injective z) (ho : ∀ x, z x ∈ O) :
    ∃ i : Fin 34, ¬ Realizable z (Tiling.PatternSynthesis.row i) := by
  by_contra! hw
  have := movable_bound (by decide : 0 < 17) hz ho (Tiling.PatternSynthesis.row_injective 17) hw
  omega

/-- The retrace repeats a row on opposite legs but forbids changing the second bit alone. -/
theorem retrace_missing_word (v : Word 17) :
    Retrace.table v 26 = Retrace.table v 24 ∧
      ¬ Realizable (Retrace.placement v) (fun j ↦ v j ^^ decide (j = 1)) := by
  constructor
  · funext j
    have h : ∀ (k : Fin 17) (b : Bool),
        (b ^^ decide ((Retrace.position (k, false)).val < 26) ^^
          decide ((Retrace.position (k, true)).val < 26)) =
        (b ^^ decide ((Retrace.position (k, false)).val < 24) ^^
          decide ((Retrace.position (k, true)).val < 24)) := by decide
    exact h j (v j)
  · intro hw
    obtain ⟨i, hi⟩ := ((Retrace.seventeen v).2.at_center.2 _).mp hw
    have hp : ∀ (k : Fin 34) (a b : Bool),
        (a ^^ decide ((Retrace.position (2, false)).val < k.val) ^^
          decide ((Retrace.position (2, true)).val < k.val)) ≠ a ∨
        (b ^^ decide ((Retrace.position (1, false)).val < k.val) ^^
          decide ((Retrace.position (1, true)).val < k.val)) ≠ !b := by decide
    have h₀ := congrFun hi (2 : Fin 17)
    have h₁ := congrFun hi 1
    change (v 2 ^^ false) = _ at h₀
    change (v 1 ^^ true) = _ at h₁
    rw [Bool.xor_false] at h₀
    rw [Bool.xor_true] at h₁
    exact (hp i (v 2) (v 1)).elim (fun h ↦ h h₀.symm) (fun h ↦ h h₁.symm)

private def rimModel : Cyc.Model := { Cyc.pentagon with α := 1, β := 0 }

private def rimWords : Fin 2 → List Letter := ![[.bInv], [.b]]

private def rimPoint (i : Fin 2) : Cyc := rimModel.run (rimWords i) zero

/-- The radius statement with a lower bound on width cannot extend to width one. -/
theorem width_one_below_switch :
    ∃ r < radius, ∃ z : Fin 1 × Site → ℂ, (∀ x, z x ∈ orbit 5 5 r r 0) ∧
      MovableTable z (@Tiling.PatternSynthesis.row 1) := by
  have hr : (1 : ℝ) < radius := by
    rw [radius]
    have hs : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    exact (Real.lt_sqrt (by norm_num)).2 (by linarith)
  let p := Cyc.embed ∘ rimPoint
  have hright (i : Fin 2) : 0 < (p i).re := by
    apply right_of_check (x := rimPoint i)
    fin_cases i <;> decide
  have hslope : StrictMono (fun i ↦ (p i).im / (p i).re) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    apply slope_lt (hright 0) (hright 1)
    decide
  have hmem (i : Fin 2) : p i ∈ orbit 5 5 1 1 0 := by
    have hs : rimModel.IsSound 5 :=
      ⟨Cyc.pentagon_isSound.embed_rot, Cyc.pentagon_isSound.embed_rotInv⟩
    have hv : rimModel.valid (rimWords i) zero zero = true := by fin_cases i <;> decide
    have hv' := hs.wordValid_of_valid hv (r := 1) (by norm_num [rimModel])
    rw [embed_zero] at hv'
    change (rimModel.run (rimWords i) zero).embed ∈ _
    have he : applyWord 5 1 (rimWords i) 0 = globalWord 5 (rimWords i) 0 := by
      simpa using applyWord_segment hv' (s := 0) (by simp)
    rw [hs.embed_run, embed_zero, ← he]
    exact applyWord_mem_orbit (rimWords i) (mem_orbit_self 5 5 1 1 (0 : ℂ))
  let v : Word 1 := fun _ ↦ false
  let z := antipodal (twice 1) v p
  refine ⟨1, hr, z, ?_, ?_⟩
  · intro x
    simp only [z, antipodal]
    split
    · exact hmem _
    · exact FiniteSwitch.neg_mem (hmem _)
  · simpa only [v, twice_walk] using (stable_antipodal (by decide) (twice 1) v hright hslope).movable

private def evenWord (i : Fin 8) : Word 4 := ![i.val.testBit 0, i.val.testBit 1,
  i.val.testBit 2, i.val.testBit 0 ^^ i.val.testBit 1 ^^ i.val.testBit 2]

/-- Enough sites and eight distinct rows do not suffice without a switch order. -/
theorem eight_disconnected_rows :
    ∃ T : Fin 8 → Word 4, Function.Injective T ∧
      ¬ ∃ z : Fin 4 × Site → ℂ, (∀ x, z x ∈ O) ∧ MovableTable z T := by
  have hi : Function.Injective evenWord := by
    intro i j
    revert i j
    decide
  refine ⟨evenWord, hi, fun h ↦ ?_⟩
  obtain ⟨_, σ, e, v, he⟩ := (movable_distinct_iff (by decide) hi).mp h
  have hb := e.apply_symm_apply 0
  generalize e.symm 0 = x at hb
  obtain ⟨j, b⟩ := x
  have hd (x : Fin 4 × Bool) : (e x).val < 1 ↔ x = (j, b) := by
    constructor
    · intro hlt
      exact e.injective ((Fin.ext (Nat.lt_one_iff.mp hlt) : e x = 0).trans hb.symm)
    · rintro rfl
      rw [hb]
      decide
  have hw : walk e v 1 = fun k ↦ v k ^^ decide (k = j) := by
    funext k
    simp only [walk, hd, Prod.mk.injEq]
    by_cases hk : k = j <;> cases b <;> simp [hk]
  have hp : ∀ i k : Fin 8, ∀ j : Fin 4,
      evenWord k ≠ fun b ↦ evenWord i b ^^ decide (b = j) := by decide
  have h₀ : evenWord (σ 0) = v := by
    funext k
    have h := congrFun (he 0) k
    change evenWord (σ 0) k = walk e v 0 k at h
    simpa [walk] using h
  exact hp (σ 0) (σ 1) j ((he 1).trans (hw.trans (by rw [h₀])))

#print axioms offset_needed
#print axioms no_containment_at_seventeen
#print axioms retrace_missing_word
#print axioms width_one_below_switch
#print axioms eight_disconnected_rows

end TDCSG.Tensor.CrossingPower.CutSynthesis.MovableCutReview
