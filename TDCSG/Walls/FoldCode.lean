/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CodePatch
public import Mathlib.Data.ZMod.Basic

/-!
# A three-register erasure code on five symbols

The same amplitude table supports recovery from any two registers. The
erasure location is known. The lost register is maximally mixed for a
normalized logical input, independently of the input.

For the quantum threshold-sharing construction see Cleve, Gottesman and Lo,
[How to share a quantum secret](https://arxiv.org/abs/quant-ph/9901025).
-/

@[expose] public section

open TDCSG.Physics.Code
open scoped ComplexConjugate

namespace TDCSG.Five.FoldCode

abbrev Symbol := Fin 5
abbrev Pair := Symbol × Symbol
abbrev Triple := Symbol × Pair

/-- The three possible known erasure locations. -/
inductive Register where
  | address
  | direction
  | radial
  deriving DecidableEq

/-- Logical symbol j and uniform sample i give i, i+j and i+2j modulo five. -/
def row (p : Pair) : Triple := (p.2, p.2 + p.1, p.2 + 2 * p.1)

/-- List the lost register first, followed by the surviving registers in their original order. -/
def place : Register → Triple ≃ Triple
  | .address => Equiv.refl _
  | .direction =>
    ⟨fun p ↦ (p.2.1, p.1, p.2.2), fun p ↦ (p.2.1, p.1, p.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  | .radial =>
    ⟨fun p ↦ (p.2.2, p.1, p.2.1), fun p ↦ (p.2.1, p.2.2, p.1), fun _ ↦ rfl, fun _ ↦ rfl⟩

def patch (r : Register) : Patch Symbol Symbol Symbol Pair where
  lost p := (place r (row p)).1
  kept p := (place r (row p)).2

noncomputable section

/-- A single physical encoding, independent of which register will be lost. -/
def state (x : Symbol → ℂ) (t : Triple) : ℂ :=
  ∑ p : Pair, if row p = t then x p.1 * uniform Symbol else 0

/-- View the same encoded state with a specified lost register first. -/
def placed (r : Register) (x : Symbol → ℂ) (e : Symbol) (s : Pair) : ℂ :=
  state x ((place r).symm (e, s))

/-- Each surviving pair identifies both the logical symbol and the sample. -/
theorem kept_bijective (r : Register) : Function.Bijective (patch r).kept := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  rintro ⟨j, i⟩ ⟨k, l⟩ h
  cases r with
  | address =>
    change (i + j, i + 2 * j) = (l + k, l + 2 * k) at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hd : ∀ j : Fin 5, 2 * j = j + j := by decide
    rw [hd, hd, ← add_assoc, ← add_assoc, h₁] at h₂
    obtain rfl := add_left_cancel h₂
    rw [add_right_cancel h₁]
  | direction =>
    change (i, i + 2 * j) = (l, l + 2 * k) at h
    obtain ⟨rfl, h₂⟩ := Prod.mk.inj h
    have hd : ∀ j k : Fin 5, 2 * j = 2 * k → j = k := by decide
    rw [hd _ _ (add_left_cancel h₂)]
  | radial =>
    change (i, i + j) = (l, l + k) at h
    obtain ⟨rfl, h₂⟩ := Prod.mk.inj h
    rw [add_left_cancel h₂]

/-- For every logical input symbol, each lost symbol occurs exactly once. -/
theorem lost_count (r : Register) (j e : Symbol) :
    Fintype.card {i // (patch r).lost (j, i) = e} = 1 := by
  let f := fun i ↦ (patch r).lost (j, i)
  have hinj : Function.Injective f := by
    intro i k h
    cases r with
    | address => exact h
    | direction => exact add_right_cancel (show i + j = k + j from h)
    | radial => exact add_right_cancel (show i + 2 * j = k + 2 * j from h)
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩).2 e
  exact Fintype.card_eq_one_iff.mpr ⟨⟨i, hi⟩, fun k ↦ Subtype.ext (hinj (k.2.trans hi.symm))⟩

theorem correctable (r : Register) : (patch r).Correctable :=
  ⟨(kept_bijective r).1, fun a b e ↦ (lost_count r a e).trans (lost_count r b e).symm⟩

theorem row_injective : Function.Injective row := by
  intro p q h
  exact (kept_bijective .address).1 (congrArg Prod.snd h)

/-- Every code row carries exactly the corresponding logical amplitude divided by √5. -/
theorem state_row (x : Symbol → ℂ) (j i : Symbol) :
    state x (row (j, i)) = x j / Real.sqrt 5 := by
  unfold state
  rw [Finset.sum_eq_single (j, i)]
  · simp [uniform, Symbol, div_eq_mul_inv]
  · intro p _ hp
    exact ite_eq_right (fun h ↦ hp (row_injective h))
  · simp

theorem state_off_rows (x : Symbol → ℂ) {t : Triple} (ht : t ∉ Set.range row) :
    state x t = 0 :=
  Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h ↦ ht ⟨p, h⟩

/-- All three erasure tests concern the same physical codewords. -/
theorem placed_eq_encode (r : Register) (x : Symbol → ℂ) :
    placed r x = (patch r).encode x := by
  funext e s
  unfold placed state Patch.encode
  apply Finset.sum_congr rfl
  intro p _
  simp only [Equiv.eq_symm_apply]
  simp [patch, Prod.ext_iff, and_comm]

private theorem ancilla_overlap (r : Register) (e d : Symbol) :
    overlap (Patch.Correctable.ancilla (patch r) 0 e)
      (Patch.Correctable.ancilla (patch r) 0 d) = if e = d then (1 : ℂ) / 5 else 0 := by
  have hz (i : Symbol) : (patch r).lost (0, i) = i := by
    cases r <;> simp [patch, row, place]
  have h := uniform_normalized Symbol
  simp only [Symbol, Fintype.card_fin, Nat.cast_ofNat] at h
  unfold overlap Patch.Correctable.ancilla
  simp only [hz]
  rw [Finset.sum_eq_single e]
  · by_cases he : e = d
    · simp only [he, ite_true]
      rw [eq_div_iff (by norm_num : (5 : ℂ) ≠ 0), mul_comm]
      exact h
    · simp [he]
  · intro i _ hi
    simp [hi]
  · simp

/-- The Knill–Laflamme scalar is the maximally mixed single-register matrix. -/
theorem knill_laflamme (r : Register) (x y : Symbol → ℂ) (e d : Symbol) :
    overlap (placed r x e) (placed r y d) = if e = d then overlap x y / 5 else 0 := by
  rw [placed_eq_encode, placed_eq_encode, (correctable r).knill_laflamme 0, ancilla_overlap]
  split <;> ring

theorem state_isometry (x y : Symbol → ℂ) : overlap (state x) (state y) = overlap x y := by
  have h := (correctable .address).encode_isometry 0 x y
  rw [← placed_eq_encode, ← placed_eq_encode] at h
  unfold overlap
  rw [Fintype.sum_prod_type]
  exact h

/-- Decode every outer product, including coherences between distinct inputs. -/
theorem recover (r : Register) (x y : Symbol → ℂ) (b c : Symbol) :
    (correctable r).decode 0 (Patch.Correctable.erase (placed r x) (placed r y)) b c =
      x b * conj (y c) := by
  rw [placed_eq_encode, placed_eq_encode]
  exact (correctable r).recover 0 x y b c

end

end TDCSG.Five.FoldCode

end
