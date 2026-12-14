/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusCounts

/-!
# All characters of the signed square diagonals

Opposite quarter turns detect every relative residue. A common residue
shift disappears since the counters sum to zero. The scalar at four
ticks fixes the parity for every erased subgroup in the readout model.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift
open scoped Fin.CommRing

namespace TDCSG.Physics.ActionReadout.Square.Census

variable {k : ℕ}

/-- Diagonal action for arbitrary site multiplicities. -/
def phase (n : Counts) : AddChar diagonal ℂ where
  toFun d := root (∑ s, n s • d.val s)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [smul_add, Finset.sum_add_distrib, root_add]

theorem phase_occ (y : Slots k) (d : diagonal) : phase (occ y) d = character y d.val := by
  let f : Fin 8 →+ Additive ℂ :=
    { toFun := fun a ↦ Additive.ofMul (root a)
      map_zero' := root_zero
      map_add' := root_add }
  have he : root (∑ i, d.val (y i)) = character y d.val :=
    congrArg Additive.toMul (map_sum f (fun i ↦ d.val (y i)) Finset.univ)
  rw [← he, ← Finset.sum_fiberwise Finset.univ y]
  apply congrArg root
  exact Finset.sum_congr rfl fun s _ ↦
    (Finset.sum_eq_card_nsmul (fun i hi ↦ congrArg d.val (Finset.mem_filter.mp hi).2)).symm

private theorem pair_test {n m : Counts} (h : phase n = phase m) (s : Site) :
    (n s + m 0) % 4 = (m s + n 0) % 4 := by
  let d : Exponents := fun j ↦ (if j = s then 2 else 0) + (if j = 0 then 6 else 0)
  have hd : d ∈ diagonal := by
    rw [diagonal_iff]
    exact ⟨fun i ↦ by simp [d, mul_add],
      by simp [d, Finset.sum_add_distrib]⟩
  have he : root (∑ j, n j • d j) = root (∑ j, m j • d j) :=
    DFunLike.congr_fun h ⟨_, hd⟩
  have hr := congrArg Fin.val (root_injective he)
  simp only [d, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, nsmul_eq_mul, Fin.val_add, Fin.val_mul, Fin.val_natCast,
    show (2 : Fin 8).val = 2 by rfl, show (6 : Fin 8).val = 6 by rfl] at hr
  omega

/-- A shift by a single residue, on all six named sites. -/
def Shift (n m : Counts) (a : Fin 4) : Prop :=
  ∀ s, n s % 4 = (m s + a.val) % 4

theorem shift_unique {n m : Counts} {a b : Fin 4} (h : Shift n m a) (g : Shift n m b) :
    a = b := by
  have := (h 0).symm.trans (g 0)
  omega

private theorem nsmul_mod (a : Fin 8) (ha : 4 * a = 0) (j : ℕ) :
    (j % 4) • a = j • a := by
  conv_rhs => rw [← Nat.mod_add_div j 4, add_smul, mul_comm 4, mul_smul]
  rw [show (4 : ℕ) • a = 0 by simpa [nsmul_eq_mul] using ha, smul_zero, add_zero]

theorem phase_eq_iff (n m : Counts) : phase n = phase m ↔ ∃ a, Shift n m a := by
  constructor
  · intro h
    refine ⟨⟨(n 0 + 4 - m 0 % 4) % 4, by omega⟩, fun s ↦ ?_⟩
    have := pair_test h s
    dsimp
    omega
  · rintro ⟨a, ha⟩
    refine AddChar.ext _ _ fun d ↦ ?_
    obtain ⟨he, hz⟩ := diagonal_conditions d.property
    have hn (s : Site) : n s • d.val s = m s • d.val s + a.val • d.val s := by
      rw [← nsmul_mod _ (he s) (n s), ha s, nsmul_mod _ (he s), add_smul]
    change root (∑ s, n s • d.val s) = root (∑ s, m s • d.val s)
    simp only [hn, Finset.sum_add_distrib, ← Finset.smul_sum, hz, smul_zero, add_zero]

/-- A unique representative with residue zero at site zero. -/
def normalized (r : Fin 5 → Fin 4) : Counts := Fin.cons 0 (fun i ↦ (r i).val)

theorem phase_bijective : Function.Bijective (phase ∘ normalized) := by
  classical
  let := Fintype.ofFinite diagonal
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, card_diagonal]
  refine ⟨fun r t h ↦ ?_, rfl⟩
  obtain ⟨a, ha⟩ := (phase_eq_iff _ _).mp h
  have h0 := ha 0
  simp [normalized] at h0
  funext i
  have hi := ha i.succ
  simp [normalized] at hi
  omega

/-- The extension in the joint readout inequalities, as a character. -/
def extended (B : Erasure) (x : Slots k) (ψ : Frequency B) : AddChar diagonal ℂ where
  toFun := extension B x ψ
  map_zero_eq_one' := by simp [extension, character]
  map_add_eq_mul' a b := by
    simp only [extension, AddSubgroup.coe_add, character_add,
      show (↑(a + b) : Residual B) = ↑a + ↑b by rfl, AddChar.map_add_eq_mul]
    ac_rfl

/-- The central scalar at four ticks detects parity. -/
theorem parity {B : Erasure} {x : Slots k} {ψ : Frequency B} {n : Counts}
    (h : phase n = extended B x ψ) : (∑ s, n s) % 2 = k % 2 := by
  let d : diagonal := ⟨_, erased_le B B.scalar⟩
  have hd : (d : Residual B) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr B.scalar
  have he : phase n d = phase (occ x) d := by
    rw [h, phase_occ]
    change extension B x ψ d = _
    simp only [extension, hd, AddChar.map_zero_eq_one, mul_one]
  change root (∑ s, n s • (4 : Fin 8)) = root (∑ s, occ x s • (4 : Fin 8)) at he
  rw [← Finset.sum_smul, ← Finset.sum_smul, sum_occ] at he
  have hv := congrArg Fin.val (root_injective he)
  simp only [nsmul_eq_mul, Fin.val_mul, Fin.val_natCast, show (4 : Fin 8).val = 4 by rfl] at hv
  omega

end TDCSG.Physics.ActionReadout.Square.Census
