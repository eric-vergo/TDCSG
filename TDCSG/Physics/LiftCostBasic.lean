/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SharedClockSpin

/-!
# Coordinates on the shared square's spin lifts

Use the first three positional images and the first five spin signs. At fixed
positions the missing sign is forced by parity.
-/

@[expose] public section

open Equiv TDCSG.Family TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock.LiftCost

abbrev Site := Fin 6

/-- Five bits in increasing order of input site, low bit first. -/
abbrev Code := Fin 32

def pack (v : Site → Bool) : Code := Fin.ofNat 32
  ((v 0).toNat + 2 * (v 1).toNat + 4 * (v 2).toNat + 8 * (v 3).toNat + 16 * (v 4).toNat)

/-- Add two binary vectors. -/
def shift (m n : Code) : Code := Fin.ofNat 32 (m.val ^^^ n.val)

theorem shift_cancel (m n : Code) : shift (shift m n) n = m := by
  revert m n
  decide +kernel

private theorem shift_comm (m n : Code) : shift m n = shift n m := by
  simp only [shift, Nat.xor_comm m.val n.val]

theorem pack_add (f g : Site → Bool) :
    pack (fun i ↦ f i ^^ g i) = shift (pack f) (pack g) := by
  revert f g
  decide +kernel

/-- Sign with respect to the physical frame at each site. -/
def sign (w : Word) (i : Site) : Bool := (spinRun w (i, false)).2

def code (w : Word) : Code := pack (sign w)

/-- A physical target specified by three positional images and five spin signs. -/
def Target (x y z : Site) (m : Code) (w : Word) : Prop :=
  run w 0 = x ∧ run w 1 = y ∧ run w 2 = z ∧ code w = m

theorem spin_apply (w : Word) (i : Site) (e : Bool) :
    spinRun w (i, e) = (run w i, sign w i ^^ e) := by
  refine Prod.ext ((spinRun_fst_baseRun w (i, e)).trans (baseRun_apply w i)) ?_
  cases e with
  | false => simp [sign]
  | true =>
    have he := congrArg (fun p : Perm SpinLabel ↦ p (i, false)) (commute_spinRun w).eq
    simp only [Perm.mul_apply, flipSpin_apply, Finset.mem_univ, ite_true, Bool.not_false] at he
    rw [he]
    unfold sign
    generalize spinRun w (i, false) = t
    obtain ⟨j, e⟩ := t
    simp [flipSpin_apply]

/-- A single lifted step adds its signs after pulling back through the suffix. -/
theorem sign_cons (b : Block) (w : Word) (i : Site) :
    sign (b :: w) i = (sign [b] (run w i) ^^ sign w i) := by
  obtain ⟨b, k⟩ := b
  change (spinRun [(b, k)] (spinRun w (i, false))).2 = _
  rw [spin_apply w, spin_apply [(b, k)]]
  simp

def difference (u w : Word) : Finset Site :=
  Finset.univ.filter fun i ↦ sign u i ≠ sign w i

theorem relative_difference {u w : Word} (h : run u = run w) :
    RelativeSpin u w (difference u w) := by
  intro i v
  obtain ⟨t, ht⟩ := spinChart_surjective_fiber i v
  have hneg : spinChart (i, false) (-t) = (position i, -v) := by
    have hv := congrArg (fun x : SpinBundle ↦ (x.1, -x.2)) ht
    simpa [spinChart, Matrix.mulVec_neg] using hv
  have hm : spinChart (flipSpin (difference u w) (i, false)) t =
      (position i, if i ∈ difference u w then -v else v) := by
    by_cases hi : i ∈ difference u w <;>
      simp only [spinChart_flip, hi, ite_true, ite_false, ht, hneg]
  rw [← ht, ← hm, eval_spinChart, eval_spinChart, flipSpin_apply, spin_apply, spin_apply, h]
  cases hu : sign u i <;> cases hw : sign w i <;> simp [difference, hu, hw]

theorem relative_iff_difference {u w : Word} {S : Finset Site} :
    RelativeSpin u w S ↔ run u = run w ∧ S = difference u w := by
  constructor
  · intro h
    have hd := relative_difference (funext h.run_eq)
    exact ⟨funext h.run_eq, (relativeSpin_existsUnique h.run_eq).unique
      ⟨h.even, h⟩ ⟨hd.even, hd⟩⟩
  rintro ⟨h, rfl⟩
  exact relative_difference h

/-- Project a relative sign mask to the first five sites. -/
def mask (S : Finset Site) := pack (fun i ↦ decide (i ∈ S))

private theorem mask_injective {S T : Finset Site} (hs : Even S.card) (ht : Even T.card)
    (h : mask S = mask T) : S = T := by
  rw [Nat.even_iff] at hs ht
  revert S T
  decide +kernel

theorem mask_difference (u w : Word) : mask (difference u w) = shift (code u) (code w) := by
  unfold mask code
  rw [← pack_add]
  congr 1
  funext i
  cases hu : sign u i <;> cases hw : sign w i <;> simp [difference, hu, hw]

/-- The three images and five signs characterize agreement on the full spin fibres. -/
theorem relative_iff {u w : Word} {S : Finset Site} :
    RelativeSpin u w S ↔ Even S.card ∧
      Target (run w 0) (run w 1) (run w 2) (shift (code w) (mask S)) u := by
  constructor
  · intro h
    refine ⟨h.even, h.run_eq 0, h.run_eq 1, h.run_eq 2, ?_⟩
    rw [(relative_iff_difference.mp h).2, mask_difference, shift_comm (code w), shift_cancel]
  rintro ⟨hs, h₀, h₁, h₂, hm⟩
  have hr : run u = run w := (run_complete u).trans
    (by rw [h₀, h₁, h₂]; exact (run_complete w).symm)
  refine relative_iff_difference.mpr ⟨hr, mask_injective hs (relative_difference hr).even ?_⟩
  rw [mask_difference, hm, shift_comm (code w), shift_cancel]

end TDCSG.Physics.SharedClock.LiftCost
