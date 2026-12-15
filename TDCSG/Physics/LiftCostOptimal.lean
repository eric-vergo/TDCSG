/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftCostTable

/-!
# Optimal words on both spin coordinates

Arbitrary integer exponents reduce at the lifted generator orders. Restricting
exponents to ±1 gives a separate distance measured in individual turns.
-/

@[expose] public section

open Equiv TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock.LiftCost

/-- With `t = true` each block must be a single forward or backward turn. -/
def Allowed (t : Bool) (b : Block) : Prop := t = false ∨ b.2 = 1 ∨ b.2 = -1

def Admissible (t : Bool) (w : Word) : Prop := ∀ b ∈ w, Allowed t b

private theorem normalize (t : Bool) (b : Block) (h : Allowed t b) :
    ∃ j, (t = false ∨ single j = true) ∧ spinRun [b] = spinRun [block j] := by
  obtain ⟨b, k⟩ := b
  rcases h with rfl | h | h
  · have hp : spinTurn b ^ (8 : ℤ) = 1 := by
      apply Perm.ext
      revert b
      decide +kernel
    have hm : spinTurn b ^ k = spinTurn b ^ (k % 8) := by
      calc
        _ = spinTurn b ^ (k % 8 + 8 * (k / 8)) := by rw [Int.emod_add_mul_ediv]
        _ = _ := by rw [zpow_add, zpow_mul, hp, one_zpow, mul_one]
    have hc : ∀ (b : Bool) (r : Fin 8), ∃ j, ∀ s : SpinLabel,
        (spinTurn b ^ (r.val : ℤ)) s = spinRun [block j] s := by decide +kernel
    let r : Fin 8 := ⟨(k % 8).toNat, by omega⟩
    obtain ⟨j, hj⟩ := hc b r
    refine ⟨j, Or.inl rfl, ?_⟩
    rw [spinRun, spinRun, mul_one, hm, show k % 8 = (r.val : ℤ) by simp [r]; omega]
    exact Perm.ext hj
  · change k = 1 at h
    subst k
    cases b
    · exact ⟨1, Or.inr rfl, rfl⟩
    · exact ⟨9, Or.inr rfl, rfl⟩
  · change k = -1 at h
    subst k
    cases b
    · exact ⟨7, Or.inr rfl, rfl⟩
    · exact ⟨11, Or.inr rfl, rfl⟩

private theorem advance {x y z : Site} {m : Code} {w : Word} (h : Target x y z m w)
    (j : Fin 12) (b : Block) (hb : spinRun [b] = spinRun [block j]) :
    Target (forward j x) (forward j y) (forward j z) (shift m (increment x y z j)) (b :: w) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have hs (i : Site) : step (reduce b) i = forward j i := by
    change run [b] i = run [block j] i
    rw [← baseRun_apply, ← baseRun_apply, ← spinRun_fst_baseRun _ (i, false), hb,
      spinRun_fst_baseRun]
  refine ⟨hs _, hs _, hs _, ?_⟩
  rw [code, code, increment, ← run_complete, ← pack_add]
  congr 1
  funext i
  rw [sign_cons, Bool.xor_comm]
  simp only [sign, hb]

/-- Lower bound for any word meeting the target, including negative powers. -/
theorem distance_le {t : Bool} {x y z : Site} {m : Code} {w : Word}
    (ha : Admissible t w) (h : Target x y z m w) : distance t x y z m ≤ w.length := by
  induction w generalizing x y z m with
  | nil =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    cases t <;> decide +kernel
  | cons b w ih =>
    have hi := ih (fun a ha' ↦ ha a (List.mem_cons_of_mem _ ha'))
      (show Target (run w 0) (run w 1) (run w 2) (code w) w from ⟨rfl, rfl, rfl, rfl⟩)
    have hr := run_injective w
    obtain ⟨j, hj, hb⟩ := normalize t b (ha b (by simp))
    have hu := (certificate t (run w 0) (run w 1) (run w 2)
      ⟨hr.ne (by decide), hr.ne (by decide), hr.ne (by decide)⟩ (code w)).2.1 j hj
    obtain ⟨hx, hy, hz, hm⟩ := advance (w := w) ⟨rfl, rfl, rfl, rfl⟩ j b hb
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [hx, hy, hz, hm]
    exact hu.trans (Nat.succ_le_succ hi)

private def back : Fin 12 → Fin 12 := ![0, 7, 6, 5, 4, 3, 2, 1, 8, 11, 10, 9]

private theorem lower_step (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) (j : Fin 12) :
    increment (forward j x) (forward j y) (forward j z) (back j) = increment x y z j := by
  revert x y z h j
  decide +kernel

/-- The table gives the exact optimum for every distinct triple and all 32 sign codes.
The flag is false for signed blocks and true for individual signed turns. -/
theorem optimal (t : Bool) (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) (m : Code) :
    Optimal (distance t x y z m) (fun w ↦ Admissible t w ∧ Target x y z m w) := by
  refine ⟨?_, fun _ hw ↦ distance_le hw.1 hw.2⟩
  generalize hn : distance t x y z m = n
  induction n using Nat.strong_induction_on generalizing x y z m with
  | ind n ih =>
    rcases (certificate t x y z h m).2.2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨j, hj, hd⟩
    · have he : distance t 0 1 2 0 = 0 := by cases t <;> decide +kernel
      exact ⟨[], he.symm.trans hn, by simp [Admissible], rfl, rfl, rfl, rfl⟩
    have hi : ∀ (j : Fin 12) (i : Site), forward (back j) (forward j i) = i := by
      decide +kernel
    have hinj := Function.LeftInverse.injective (hi j)
    obtain ⟨w, hw, ha, hp⟩ := ih _ ((Nat.lt_succ_self _).trans_eq (hd.trans hn))
      (forward j x) (forward j y) (forward j z)
      ⟨hinj.ne h.1, hinj.ne h.2.1, hinj.ne h.2.2⟩ (shift m (increment x y z j)) rfl
    have hb : Allowed t (block (back j)) := by
      rcases hj with rfl | hj
      · exact Or.inl rfl
      apply Or.inr
      exact (by decide +kernel : ∀ i, single i = true →
        (block (back i)).2 = 1 ∨ (block (back i)).2 = -1) j hj
    refine ⟨block (back j) :: w, by rw [List.length_cons, hw, hd, hn], ?_, ?_⟩
    · intro b hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hb
      exact ha _ hmem
    simpa only [hi, lower_step x y z h j, shift_cancel] using advance hp (back j) _ rfl

/-- Exact costs for a mask relative to an arbitrary reference word, on both
coordinates of each of the six physical spin fibres. -/
theorem relative_optimal (t : Bool) (w : Word) (S : Finset Site) :
    Optimal (distance t (run w 0) (run w 1) (run w 2) (shift (code w) (mask S)))
      (fun u ↦ Admissible t u ∧ RelativeSpin u w S) ↔ Even S.card := by
  constructor
  · rintro ⟨⟨u, _, _, h⟩, _⟩
    exact h.even
  intro hs
  have hr := run_injective w
  simp only [relative_iff, hs, true_and]
  exact optimal _ _ _ _ ⟨hr.ne (by decide), hr.ne (by decide), hr.ne (by decide)⟩ _

end TDCSG.Physics.SharedClock.LiftCost
