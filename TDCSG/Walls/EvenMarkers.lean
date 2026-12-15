/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Walls.GoldenAdditions

/-! # Added ports for the frozen stage-17 observer -/

@[expose] public section

namespace TDCSG.Five.EvenMarkers

open GoldenTransfer GoldenAdditions
open TDCSG.Physics.HiddenLocation.Crop (origin)

/-- An added port in the even residue class two or minus two. -/
def Eligible (p : Cyc) : Prop :=
  classOne (Cyc.right + p) ∧ ((weight p / 2) % 5 = 2 ∨ (weight p / 2) % 5 = 3)

instance (p : Cyc) : Decidable (Eligible p) := by
  unfold Eligible
  infer_instance

/-- An even offset adds its half-weight to the Penrose residue. -/
theorem phase_add_even (x p : Cyc) (hp : classOne (Cyc.right + p)) :
    phase (x + p) = (phase x + weight p / 2) % 5 := by
  simp only [classOne, Cyc.right, Cyc.add_def, Bool.and_eq_true, beq_iff_eq] at hp
  simp only [phase, weight, Cyc.add_def]
  omega

/-- The two eligible residues send a residue-two centre to the two
classes where a stage congruent to one modulo four can mark it. -/
theorem phase_add_eligible (x p : Cyc) (hx : phase x = 2) (hp : Eligible p) :
    phase (x + p) = if (weight p / 2) % 5 = 2 then 4 else 0 := by
  rw [phase_add_even x p hp.1, hx]
  rcases hp.2 with h | h <;> omega

/-- An even offset outside the proposed bank cannot mark a residue-two
centre at any of the relevant stages. -/
theorem eligible_of_mark (n : ℕ) (x p : Cyc) (hx : classOne x) (hs : phase x = 2)
    (hm : finiteMark (4 * n + 1) (x + p) = true) : Eligible p := by
  have hc : classOne (x + p) := by
    by_contra! h
    simp [finiteMark, Bool.eq_false_iff.mpr h] at hm
  have hp : classOne (Cyc.right + p) := by
    simp only [classOne, Cyc.right, Cyc.add_def, Bool.and_eq_true, beq_iff_eq] at hx hc ⊢
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  refine ⟨hp, ?_⟩
  by_contra hn
  have ha : Allowed p := by
    intro _
    omega
  simp [blind_at n x p hx hs ha] at hm

/-- First positive-residue member of a reflected pair separating the
known blind centres in the frozen depth-67 training crop. -/
def offset : Cyc := ⟨0, -2, -2, -2⟩

/-- The two new addresses have the required residues and are within the
radius-five loss bank, beyond the radius-one classification bank. -/
theorem offset_checks :
    Eligible offset ∧ Eligible (origin - offset) ∧
      inDisk 5 origin offset = true ∧ inDisk 1 origin offset = false := by
  decide +kernel

/-- The two centres are in the radius-eight training disk, and both
read sites are in its radius-five observation collar. -/
theorem witness_crop :
    inDisk 8 origin inside = true ∧ inDisk 8 origin outside = true ∧
      inDisk 13 origin (inside + offset) = true ∧
      inDisk 13 origin (outside + offset) = true := by
  decide +kernel

/-- The new port has opposite colours at the two blind centres. -/
theorem offset_colours :
    finiteMark 17 (inside + offset) = true ∧ finiteMark 17 (outside + offset) = false := by
  simp only [finiteMark, Std.Legacy.Range.forIn_eq_forIn_range']
  decide +kernel

/-- The opposite colours prevent the positive training key from matching
the negative observation under any budget, whenever this port is occupied
in both. -/
theorem offset_blocks_match (ports : Finset Cyc) (s t : Snapshot)
    (hp : offset ∈ ports) (hs : s.sites.contains (inside + offset))
    (ht : t.sites.contains (outside + offset)) (k : ℕ) :
    ¬ Adds k (key ports s inside) (key ports t outside) := by
  have mem (u : Snapshot) (x : Cyc) (hu : u.sites.contains (x + offset)) :
      (offset, finiteMark 17 (x + offset)) ∈ key ports u x :=
    Finset.mem_image.mpr ⟨offset, Finset.mem_filter.mpr ⟨hp, hu⟩, rfl⟩
  have hi := mem s inside hs
  have ho := mem t outside ht
  rw [offset_colours.1] at hi
  rw [offset_colours.2] at ho
  intro h
  exact Bool.noConfusion (key_valid ports t outside offset true false (h.1 hi) ho)

end TDCSG.Five.EvenMarkers
