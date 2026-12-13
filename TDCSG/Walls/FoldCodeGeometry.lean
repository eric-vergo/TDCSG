/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FoldCode
public import TDCSG.Walls.Folding
public import TDCSG.Walls.DeepCoverSharp
import all TDCSG.Walls.PenroseSlice

/-!
# A folded realization of the three-register code

The address selects a deep vertex, and two surviving registers select a point
in the left disk by direction and radius.
-/

@[expose] public section

open TDCSG.Physics.Code TDCSG.Five.Label Complex
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.FoldCode

def addressLabel (a : Symbol) : Label := shallowCenter + basis a

noncomputable section

open scoped Classical

def radialLevel (c : Symbol) : ℝ := ((c.val : ℝ) + 1) / 10

def offset (s : Pair) : ℂ := radialLevel s.2 * dir s.1

def point (t : Triple) : ℂ := 2 * proj (addressLabel t.1) + offset t.2

def folded (s : Pair) : ℂ := -1 + offset s

/-- Extend the amplitude table by zero off the finite set of physical points. -/
def physicalState (x : Symbol → ℂ) : ℂ → ℂ := Function.extend point (state x) 0

/-- Trace out the address, summing diagonal address blocks in the translated charts. -/
def foldedDensity (x y : Symbol → ℂ) (z w : ℂ) : ℂ :=
  if z ∈ Set.range folded ∧ w ∈ Set.range folded then
    ∑ a : Symbol, physicalState x (unfoldChart (addressLabel a) z) *
      conj (physicalState y (unfoldChart (addressLabel a) w))
  else 0

@[simp] theorem weight_addressLabel (a : Symbol) : weight (addressLabel a) = 2 := by
  simp [addressLabel, weight_shallowCenter]

@[simp] theorem proj_addressLabel (a : Symbol) :
    proj (addressLabel a) = proj shallowCenter + dir a := by simp [addressLabel]

theorem radial_bounds (c : Symbol) : 0 < radialLevel c ∧ radialLevel c ≤ 1 / 2 := by
  have h : (c.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ c.isLt
  unfold radialLevel
  exact ⟨by positivity, by linarith⟩

@[simp] theorem norm_offset (s : Pair) : ‖offset s‖ = radialLevel s.2 := by
  simp [offset, abs_of_pos (radial_bounds s.2).1]

theorem point_valid (k : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r) (t : Triple) :
    FoldValid k r (addressLabel t.1) (point t) := by
  refine ⟨Or.inl (weight_addressLabel _), ?_, ?_⟩
  · rw [proj_addressLabel]
    exact (shallow_neighbor k t.1).1
  · rw [point, add_sub_cancel_left, norm_offset]
    exact (radial_bounds _).2.trans hr

theorem fold_point (t : Triple) : foldChart (addressLabel t.1) (point t) = folded t.2 := by
  rw [foldChart, point, add_sub_cancel_left, weight_addressLabel, folded]
  push_cast
  ring

theorem folded_mem {r : ℝ} (hr : 1 / 2 ≤ r) (s : Pair) : folded s ∈ leftDisk r := by
  rw [leftDisk, Metric.mem_closedBall, dist_eq_norm, folded, leftCenter,
    add_sub_cancel_left, norm_offset]
  exact (radial_bounds _).2.trans hr

theorem dir_separation {a b : Symbol} (h : a ≠ b) : 1 < ‖dir a - dir b‖ := by
  apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, norm_dir, norm_dir]
  linarith [upper_vertex h, Real.goldenRatio_lt_two]

theorem offset_injective : Function.Injective offset := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  have he := congrArg norm h
  simp only [norm_offset, radialLevel] at he
  have hc : c = d := Fin.ext (by exact_mod_cast (show (c.val : ℝ) = d.val by linarith))
  subst d
  have hne : (radialLevel c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (radial_bounds c).1.ne'
  have hdir : dir i = dir j := mul_left_cancel₀ hne h
  by_cases hij : i = j
  · rw [hij]
  · have := dir_separation hij
    norm_num [hdir] at this

theorem folded_injective : Function.Injective folded :=
  fun _ _ h ↦ offset_injective (add_left_cancel h)

theorem point_injective : Function.Injective point := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  by_cases hab : a = b
  · subst b
    exact Prod.ext rfl (offset_injective (add_left_cancel h))
  simp only [point, proj_addressLabel] at h
  have he : 2 * (dir a - dir b) = offset t - offset s := by linear_combination h
  have hn := norm_sub_le (offset t) (offset s)
  rw [← he, norm_mul, Complex.norm_ofNat, norm_offset, norm_offset] at hn
  linarith [dir_separation hab, (radial_bounds s.2).2, (radial_bounds t.2).2]

theorem point_counts : (Set.range point).ncard = 125 ∧ (Set.range folded).ncard = 25 := by
  rw [Set.ncard_range_of_injective point_injective, Set.ncard_range_of_injective folded_injective]
  simp [Nat.card_eq_fintype_card, Triple, Pair, Symbol]

theorem raw_collision {a b : Symbol} (h : a ≠ b) (s : Pair) :
    point (a,s) ≠ point (b,s) ∧
      foldChart (addressLabel a) (point (a,s)) = foldChart (addressLabel b) (point (b,s)) :=
  ⟨fun he ↦ h (congrArg Prod.fst (point_injective he)),
    (fold_point (a,s)).trans (fold_point (b,s)).symm⟩

theorem physicalState_point (x : Symbol → ℂ) (t : Triple) :
    physicalState x (point t) = state x t :=
  point_injective.extend_apply _ _ _

theorem unfold_folded (a : Symbol) (s : Pair) :
    unfoldChart (addressLabel a) (folded s) = point (a,s) := by
  rw [show folded s = foldChart (addressLabel a) (point (a,s)) from (fold_point (a,s)).symm,
    unfoldChart_foldChart]

theorem foldedDensity_eq (x y : Symbol → ℂ) (s t : Pair) :
    foldedDensity x y (folded s) (folded t) =
      Patch.Correctable.erase (placed .address x) (placed .address y) s t := by
  rw [foldedDensity, ite_eq_left ⟨Set.mem_range_self s, Set.mem_range_self t⟩]
  simp only [unfold_folded, physicalState_point]
  rfl

theorem recover_folded (x y : Symbol → ℂ) (b c : Symbol) :
    (correctable .address).decode 0 (fun s t ↦ foldedDensity x y (folded s) (folded t)) b c =
      x b * conj (y c) := by
  simp only [foldedDensity_eq]
  exact recover .address x y b c

end

end TDCSG.Five.FoldCode

end
