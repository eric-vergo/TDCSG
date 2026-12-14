/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenPairBasic
import all TDCSG.Walls.StarCode
import Mathlib.Data.ZMod.Basic

/-!
# Binary residues of the five endpoint classes

The cyclotomic relation removes the constant binary vector. The four remaining
coordinates describe both the difference multiplicities and the finite Fourier factor.
-/

@[expose] public section

open Set

namespace TDCSG.Five.GoldenCorrelation

open Label GoldenPair Cyc

/-- Reduction modulo two after subtracting the fifth coordinate. -/
def residue (a : Label) : Fin 4 → ZMod 2 :=
  fun i ↦ ((a i.castSucc - a 4 : ℤ) : ZMod 2)

/-- The residue of the fifth root indexed by `i`. -/
def rootResidue (i : Fin 5) : Fin 4 → ZMod 2 := residue (basis i)

/-- The number of ordered endpoint class pairs with a given binary difference. -/
def multiplicity (b : Fin 4 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ rootResidue p.2 - rootResidue p.1 = b).card

theorem residue_sub (a b : Label) : residue (a - b) = residue a - residue b := by
  ext i
  simp only [residue, Pi.sub_apply, Int.cast_sub]
  abel

theorem residue_add (a b : Label) : residue (a + b) = residue a + residue b := by
  ext i
  simp only [residue, Pi.add_apply, Int.cast_sub, Int.cast_add]
  abel

/-- On weight-zero labels, the zero residue is exactly the even translation lattice. -/
theorem residue_eq_zero_iff {a : Label} (ha : weight a = 0) :
    residue a = 0 ↔ ∃ m : Label, weight m = 0 ∧ proj a = 2 * proj m := by
  constructor
  · intro h
    have hd (i : Fin 5) : 2 ∣ a i - a 4 := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun h j)
    choose c hc using hd
    have hlabel : a = (c + c) + (fun _ ↦ a 4 : Label) := by
      ext i
      simpa only [Pi.add_apply] using (show a i = (c i + c i) + a 4 by linarith [hc i])
    have hw := congrArg weight hlabel
    simp only [ha, map_add, weight_apply (fun _ ↦ a 4 : Label), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hw
    have he (i : Fin 5) : 2 ∣ a i := by
      refine ⟨a i / 2, ?_⟩
      have hi := hc i
      omega
    choose m hm using he
    have hm' : a = m + m := by
      ext i
      simpa only [Pi.add_apply, two_mul] using hm i
    refine ⟨m, ?_, ?_⟩
    · rw [hm', map_add] at ha
      omega
    · rw [hm', map_add, two_mul]
  · rintro ⟨m, -, hm⟩
    have hp : proj (a - (m + m)) = 0 := by simp [hm, two_mul]
    obtain ⟨k, hk⟩ := (proj_zero_iff_const _).mp hp
    have he (i : Fin 5) : a i = m i + m i + k := by
      specialize hk i
      simp only [Pi.add_apply, Pi.sub_apply] at hk
      omega
    ext i
    simp only [residue, Pi.zero_apply, he, Int.cast_add, Int.cast_sub]
    have hz (k : ZMod 2) : k + k = 0 := by revert k; decide
    simp only [hz, zero_add, sub_self]

/-- These binary differences identify the actual endpoint-class pairs modulo the
translation lattice, with weight zero retained before projecting. -/
theorem class_pair_iff {a : Label} (ha : weight a = 0) (i j : Fin 5) :
    rootResidue j - rootResidue i = residue a ↔
      ∃ m : Label, weight m = 0 ∧ dir j - dir i - proj a = 2 * proj m := by
  have h : weight (basis j - basis i - a) = 0 := by simp [ha]
  rw [← sub_eq_zero, ← show residue (basis j - basis i - a) =
      rootResidue j - rootResidue i - residue a by simp only [residue_sub, rootResidue]]
  simpa only [map_sub, proj_basis] using (residue_eq_zero_iff h)

/-- The possible multiplicities are five at zero, zero at a root and two elsewhere. -/
theorem multiplicity_eq (b : Fin 4 → ZMod 2) :
    multiplicity b = if b = 0 then 5 else if ∃ i, rootResidue i = b then 0 else 2 := by
  revert b
  decide

/-- The pair residues are exactly the nonzero nonsingleton residues. -/
theorem exists_pairResidue_iff (b : Fin 4 → ZMod 2) :
    (∃ i j : Fin 5, i ≠ j ∧ rootResidue i + rootResidue j = b) ↔
      b ≠ 0 ∧ ∀ i, rootResidue i ≠ b := by
  revert b
  decide

/-- The real sign of the character with coefficients `c` on the residue `b`. -/
def characterSign (c b : Fin 4 → ZMod 2) : ℤ :=
  if ∑ i, c i * b i = 0 then 1 else -1

/-- The unweighted sum of the five signs, using the offsets from the zeroth root. -/
def characterSum (c : Fin 4 → ZMod 2) : ℤ :=
  ∑ i, characterSign c (rootResidue i - rootResidue 0)

/-- The possible squared moduli of the endpoint class sum. -/
theorem characterSum_sq (c : Fin 4 → ZMod 2) :
    characterSum c ^ 2 =
      if c = 0 then 25 else if (Finset.univ.filter fun i : Fin 5 ↦
        characterSign c (rootResidue i) = -1).card = 4 then 9 else 1 := by
  revert c
  decide

/-- The finite Fourier transform of the pair counts is the squared class sum. -/
theorem transform_multiplicity (c : Fin 4 → ZMod 2) :
    (∑ b : Fin 4 → ZMod 2, (multiplicity b : ℤ) * characterSign c b) = characterSum c ^ 2 := by
  revert c
  decide

/-- Each squared modulus occurs on the actual binary quotient. -/
theorem characterSum_sq_range :
    ∀ n : Fin 26, (∃ c : Fin 4 → ZMod 2, characterSum c ^ 2 = (n.val : ℤ)) ↔
      n = 25 ∨ n = 9 ∨ n = 1 := by
  decide

end TDCSG.Five.GoldenCorrelation
