/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ThickClockPhase
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Signed block distances on the six labels of the thick square

Index each permutation by the images of the first three sites. A distance label
can increase by at most one per block, and each positive label has a predecessor.
-/

@[expose] public section

open TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock

/-- Left powers 0 through 3 and the right half-turn, in that order. -/
def step : Fin 5 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![3, 0, 1, 2, 4, 5], ![2, 3, 0, 1, 4, 5],
    ![1, 2, 3, 0, 4, 5], ![4, 5, 2, 3, 0, 1]]

/-- Reduce a signed block, retaining the identity as a possible single block. -/
def reduce : Block → Fin 5
  | (true, k) => if k % 2 = 0 then 0 else 4
  | (false, k) => ⟨(k : ZMod 4).val, (k : ZMod 4).val_lt.trans (by decide)⟩

/-- The six-site action, in the same multiplication order as the disk word. -/
def run : Word → Fin 6 → Fin 6
  | [] => id
  | b :: w => step (reduce b) ∘ run w

theorem run_injective (w : Word) : Function.Injective (run w) := by
  have hs : ∀ k, Function.Injective (step k) := by unfold Function.Injective; decide +kernel
  induction w with
  | nil => exact Function.injective_id
  | cons b _ ih => exact (hs (reduce b)).comp ih

-- The last three decimal digits are the images of 3, 4 and 5.
-- The prefix is the distance. Zero marks a repeated index.
def entry : Fin 6 → Fin 6 → Fin 6 → ℕ :=
  ![![![0, 0, 0, 0, 0, 0],
      ![0, 0, 345, 3452, 3523, 3234],
      ![0, 7435, 0, 5514, 5351, 7143],
      ![0, 7542, 9154, 0, 6215, 8421],
      ![0, 5253, 6531, 6125, 0, 3312],
      ![0, 5324, 6413, 7241, 8132, 0]],
    ![![0, 0, 7543, 10254, 7325, 9432],
      ![0, 0, 0, 0, 0, 0],
      ![4453, 0, 0, 1045, 3530, 4304],
      ![5524, 0, 7405, 0, 4052, 6240],
      ![6235, 0, 5350, 6502, 0, 3023],
      ![7342, 0, 4034, 6420, 7203, 0]],
    ![![0, 4534, 0, 6415, 5153, 7341],
      ![9354, 0, 0, 6540, 7035, 8403],
      ![0, 0, 0, 0, 0, 0],
      ![1145, 4450, 0, 0, 2501, 4014],
      ![6513, 6305, 0, 5051, 0, 3130],
      ![7431, 7043, 0, 5104, 8310, 0]],
    ![![0, 1245, 4451, 0, 3512, 4124],
      ![7425, 0, 5504, 0, 5250, 7042],
      ![7541, 10054, 0, 0, 7105, 9410],
      ![0, 0, 0, 0, 0, 0],
      ![4152, 5520, 5015, 0, 0, 2201],
      ![5214, 7402, 6140, 0, 8021, 0]],
    ![![0, 4352, 7135, 7521, 0, 6213],
      ![8532, 0, 5053, 7205, 0, 6320],
      ![6315, 8503, 0, 5150, 0, 7031],
      ![5251, 7025, 8510, 0, 0, 7102],
      ![0, 0, 0, 0, 0, 0],
      ![2123, 2230, 1301, 2012, 0, 0]],
    ![![0, 3423, 5314, 6142, 6231, 0],
      ![6243, 0, 3430, 5024, 6302, 0],
      ![4134, 5340, 0, 2401, 5013, 0],
      ![3412, 5204, 6041, 0, 6120, 0],
      ![8321, 9032, 8103, 9210, 0, 0],
      ![0, 0, 0, 0, 0, 0]]]

/-- Length certificate for the ordered images of 0, 1 and 2. -/
def cost (x y z : Fin 6) : ℕ := entry x y z / 1000

/-- Complete the ordered images of 0, 1 and 2 to all six labels. -/
def complete (x y z : Fin 6) : Fin 6 → Fin 6 :=
  let n := entry x y z
  ![x, y, z, Fin.ofNat 6 (n / 100 % 10), Fin.ofNat 6 (n / 10 % 10), Fin.ofNat 6 (n % 10)]

private theorem adjacent (x y z : Fin 6) (k : Fin 5) :
    cost (step k x) (step k y) (step k z) ≤ cost x y z + 1 := by
  revert x y z k
  decide +kernel

private theorem closed (x y z : Fin 6) (k : Fin 5) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (i : Fin 6) :
    step k (complete x y z i) = complete (step k x) (step k y) (step k z) i := by
  revert x y z k h i
  decide +kernel


private theorem predecessor (x y z : Fin 6) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    (x = 0 ∧ y = 1 ∧ z = 2) ∨ ∃ k, cost (step k x) (step k y) (step k z) + 1 = cost x y z := by
  revert x y z h
  decide +kernel

/-- Every word acts on the remaining three labels exactly as the table prescribes. -/
theorem run_complete (w : Word) : run w = complete (run w 0) (run w 1) (run w 2) := by
  induction w with
  | nil => funext i; revert i; decide +kernel
  | cons b w ih =>
    have h := run_injective w
    funext i
    simp only [run, Function.comp_apply]
    rw [congrFun ih i]
    exact closed _ _ _ _ ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩ i

theorem cost_le (w : Word) : cost (run w 0) (run w 1) (run w 2) ≤ w.length := by
  induction w with
  | nil => decide +kernel
  | cons b w ih =>
    exact (adjacent _ _ _ (reduce b)).trans (Nat.succ_le_succ ih)

private def back : Fin 5 → Block :=
  ![(false, 0), (false, 3), (false, 2), (false, 1), (true, 1)]

/-- The table gives an attainable block count for every ordered triple. -/
theorem attain (x y z : Fin 6) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    ∃ w : Word, w.length = cost x y z ∧ run w 0 = x ∧ run w 1 = y ∧ run w 2 = z := by
  suffices ∀ n, ∀ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c → cost a b c = n →
      ∃ w : Word, w.length = n ∧ run w 0 = a ∧ run w 1 = b ∧ run w 2 = c from
    this _ _ _ _ h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c hd hn
    rcases predecessor a b c hd with ⟨rfl, rfl, rfl⟩ | ⟨k, hk⟩
    · exact ⟨[], hn, rfl, rfl, rfl⟩
    have he : ∀ k i, step (reduce (back k)) (step k i) = i := by decide +kernel
    have hi : Function.Injective (step k) := Function.LeftInverse.injective (he k)
    obtain ⟨w, hw, ha, hb, hc⟩ := ih _ (Nat.lt_succ_self _ |>.trans_eq (hk.trans hn)) _ _ _
      ⟨hi.ne hd.1, hi.ne hd.2.1, hi.ne hd.2.2⟩ rfl
    refine ⟨back k :: w, by rw [List.length_cons, hw, hk, hn], ?_⟩
    simp only [run, Function.comp_apply, ha, hb, hc, he, and_self]

/-- The actual range consists of exactly 120 six-label permutations. -/
theorem card_range : Nat.card (Set.range run) = 120 := by
  let f : Set.range run → (Fin 3 ↪ Fin 6) := fun p ↦
    ⟨fun i ↦ p.val (Fin.castLE (by decide : 3 ≤ 6) i), by
      obtain ⟨_, w, rfl⟩ := p
      exact (run_injective w).comp (Fin.castLE_injective (by decide : 3 ≤ 6))⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ he
      have h₀ : run u 0 = run v 0 := DFunLike.congr_fun he 0
      have h₁ : run u 1 = run v 1 := DFunLike.congr_fun he 1
      have h₂ : run u 2 = run v 2 := DFunLike.congr_fun he 2
      exact Subtype.ext ((run_complete u).trans
        (by rw [h₀, h₁, h₂]; exact (run_complete v).symm))
    intro p
    obtain ⟨w, _, h₀, h₁, h₂⟩ := attain (p 0) (p 1) (p 2)
      ⟨p.injective.ne (by decide), p.injective.ne (by decide), p.injective.ne (by decide)⟩
    refine ⟨⟨_, w, rfl⟩, Function.Embedding.ext fun i ↦ ?_⟩
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rfl

end TDCSG.Physics.SharedClock
