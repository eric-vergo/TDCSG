/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CollectivePhaseBound

/-!
# Balanced complement pairs

Each logical label specifies the weight-`t` tail of a word starting with zero.
After normalizing the erased bit to zero, the survivors have exactly `t` ones
and `t - 1` zeros. The counts determine the order of the two physical labels.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace TDCSG.Five.CollectivePhase

variable {n t : ℕ}

/-- All balanced representatives with initial bit zero. -/
noncomputable def representative (k : Fin (n.choose t)) : Fin (n + 1) → Bool :=
  Fin.cons false ((Fintype.equivFinOfCardEq (card_layer n t)).symm k).val

@[simp] theorem representative_zero (k : Fin (n.choose t)) : representative k 0 = false := rfl

theorem weight_representative (k : Fin (n.choose t)) : binaryWeight (representative k) = t := by
  rw [binaryWeight, Fin.sum_univ_succ, representative_zero, Bool.toNat_false, zero_add]
  exact ((Fintype.equivFinOfCardEq (card_layer n t)).symm k).property

theorem representative_injective : Function.Injective (@representative n t) := by
  intro k l h
  apply (Fintype.equivFinOfCardEq (card_layer n t)).symm.injective
  exact Subtype.ext (funext fun j ↦ congrFun h j.succ)

private theorem ne_complement (k l : Fin (n.choose t)) :
    representative k ≠ binaryComplement (representative l) := by
  intro h
  have := congrFun h 0
  simp [binaryComplement] at this

/-- Equal amplitudes on a balanced word and its complement. -/
noncomputable def code (n t : ℕ) (k : Fin (n.choose t)) (x : Fin (n + 1) → Bool) : ℂ :=
  (if x = representative k then erasureCoefficient else 0) +
  (if x = binaryComplement (representative k) then erasureCoefficient else 0)

theorem code_isometry (n t : ℕ) : ErasureIsometry (code n t) := by
  intro k l
  have hcmp : binaryComplement (representative k) = binaryComplement (representative l) ↔
      k = l := by
    refine ⟨fun h ↦ representative_injective ?_, by rintro rfl; rfl⟩
    simpa using congrArg binaryComplement h
  calc
    _ = conj erasureCoefficient * code n t l (representative k) +
        conj erasureCoefficient * code n t l (binaryComplement (representative k)) := by
      simp only [code, map_add, apply_ite (conj : ℂ →+* ℂ), map_zero, add_mul, ite_mul,
        zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    _ = _ := by
      simp only [code, hcmp, representative_injective.eq_iff, ne_complement,
        Ne.symm (ne_complement _ _), ite_false, add_zero, zero_add]
      split <;> simp only [conj_erasureCoefficient_mul, mul_zero] <;> norm_num

/-- Choose the full word whose erased bit is `b`. -/
noncomputable def oriented (i : Fin (n + 1)) (b : Bool) (k : Fin (n.choose t)) :
    Fin (n + 1) → Bool :=
  if representative k i = b then representative k else binaryComplement (representative k)

@[simp] theorem oriented_at (i : Fin (n + 1)) (b : Bool) (k : Fin (n.choose t)) :
    oriented i b k i = b := by
  cases b <;> cases h : representative k i <;> simp [oriented, binaryComplement, h]

theorem weight_oriented (hn : n + 1 = 2 * t) (i : Fin (n + 1)) (b : Bool)
    (k : Fin (n.choose t)) : binaryWeight (oriented i b k) = t := by
  unfold oriented
  split
  · exact weight_representative k
  · have he := binaryWeight_add_complement (representative k)
    rw [weight_representative] at he
    omega

/-- The word remaining on the ordered registers for a fixed lost bit. -/
noncomputable def survivor (i : Fin (n + 1)) (b : Bool) (k : Fin (n.choose t)) : Fin n → Bool :=
  i.removeNth (oriented i b k)

theorem weight_survivor (hn : n + 1 = 2 * t) (i : Fin (n + 1)) (b : Bool)
    (k : Fin (n.choose t)) : binaryWeight (survivor i b k) = t - b.toNat := by
  have he := weight_oriented hn i b k
  rw [binaryWeight_removeNth i, oriented_at] at he
  unfold survivor
  omega

theorem survivor_injective (i : Fin (n + 1)) (b : Bool) :
    Function.Injective (@survivor n t i b) := by
  intro k l h
  have hrec (a : Fin (n.choose t)) : i.insertNth b (survivor i b a) = oriented i b a := by
    simpa only [oriented_at, survivor] using Fin.insertNth_self_removeNth i (oriented i b a)
  have he : oriented i b k = oriented i b l := by rw [← hrec, ← hrec, h]
  unfold oriented at he
  split_ifs at he
  · exact representative_injective he
  · exact (ne_complement k l he).elim
  · exact (ne_complement l k he.symm).elim
  · apply representative_injective
    simpa using congrArg binaryComplement he

theorem code_slice (i : Fin (n + 1)) (b : Bool) (k : Fin (n.choose t)) (x : Fin n → Bool) :
    erasureSlice (code n t) i b k x = if x = survivor i b k then erasureCoefficient else 0 := by
  have he (u : Fin (n + 1) → Bool) :
      i.insertNth b x = u ↔ u i = b ∧ x = i.removeNth u := by
    refine ⟨by rintro rfl; simp, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact Fin.insertNth_self_removeNth i u
  cases b <;> cases h : representative k i <;>
    simp [erasureSlice, code, he, survivor, oriented, h,
      show binaryComplement (representative k) i = !(representative k i) from rfl]

theorem output_survivor (A B : ℂ) (g : Error) (i : Fin (n + 1)) (b : Bool)
    (k : Fin (n.choose t)) :
    g.output A B (survivor i b k) =
      erasureRead (erasureSyndrome A B g.perm b) (survivor i false k) := by
  have hc : oriented i true k = binaryComplement (oriented i false k) := by
    cases h : representative k i <;> simp [oriented, h]
  funext j
  cases b
  · cases h : survivor i false k j <;> simp [Error.output, erasureRead, erasureSyndrome, h]
  · have he : survivor i true k j = !(survivor i false k j) := by
      rw [survivor, hc]
      rfl
    cases h : survivor i false k j <;> simp [Error.output, erasureRead, erasureSyndrome, he, h]

private theorem read_eq (hn : n + 1 = 2 * t) (ht : 2 ≤ t)
    {s u : ℂ × ℂ} (hs : s.1 ≠ s.2) (hu : u.1 ≠ u.2)
    {x y : Fin n → Bool} (hx : binaryWeight x = t) (hy : binaryWeight y = t)
    (he : erasureRead s x = erasureRead u y) : x = y ∧ s = u := by
  have hex (b : Bool) : ∃ j, x j = b := by
    by_contra! h
    have hc : x = fun _ ↦ !b := by
      funext j
      have hj := h j
      cases b <;> cases hj' : x j <;> simp [hj'] at hj ⊢
    rw [hc] at hx
    cases b <;> simp [binaryWeight] at hx <;> omega
  obtain ⟨a, ha⟩ := hex false
  obtain ⟨b, hb⟩ := hex true
  have h₁ := congrFun he a
  have h₂ := congrFun he b
  simp only [erasureRead, ha, hb, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
  split_ifs at h₁ h₂
  · exact (hs (h₁.trans h₂.symm)).elim
  · have hc : binaryComplement x = y := by
      funext j
      have hj := congrFun he j
      cases hx' : x j <;> cases hy' : y j <;>
        simp [erasureRead, binaryComplement, hx', hy', h₁, h₂, hu, hu.symm] at hj ⊢
    have hw := binaryWeight_add_complement x
    rw [hc] at hw
    omega
  · refine ⟨funext fun j ↦ ?_, Prod.ext h₁ h₂⟩
    have hj := congrFun he j
    cases hx' : x j <;> cases hy' : y j <;>
      simp [erasureRead, hx', hy', h₁, h₂, hu, hu.symm] at hj ⊢
  · exact (hs (h₁.trans h₂.symm)).elim

/-- Both ordered physical labels and the logical symbol can be separated coherently. -/
theorem read_survivor_iff (hn : n + 1 = 2 * t) (ht : 2 ≤ t)
    (i : Fin (n + 1)) {s u : ℂ × ℂ} (hs : s.1 ≠ s.2) (hu : u.1 ≠ u.2)
    (k l : Fin (n.choose t)) :
    erasureRead s (survivor i false k) = erasureRead u (survivor i false l) ↔
      k = l ∧ s = u := by
  refine ⟨fun he ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨hkl, hsu⟩ := read_eq hn ht hs hu
    (weight_survivor hn i false k) (weight_survivor hn i false l) he
  exact ⟨survivor_injective i false hkl, hsu⟩

end TDCSG.Five.CollectivePhase
