/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureBound

/-!
# Support of a code above the necklace threshold

Both monochromatic survivor tuples are absent at each erased position,
so each physical word carrying any amplitude uses both bits at least twice.
-/

@[expose] public section

open Finset TDCSG.Supercritical

namespace TDCSG.Five

variable {n K : ℕ} {V : Fin K → (Fin (n + 1) → Bool) → ℂ}
    {r : ℝ} {A B : ℂ}

/-- Fixing one site and moving the other forces the constant survivor
tuple at the fixed site to have zero amplitude. -/
theorem ErasureKL.zero_of_fix_move (h : ErasureKL r A B V) (hK : 2 ≤ K)
    (hAB : A ≠ B) (a : Bool) {g : GG 5 5 r r}
    (hf : g.val (if a then B else A) = (if a then B else A))
    (hm : g.val (if a then A else B) ≠ (if a then A else B))
    (i : Fin (n + 1)) (b : Bool) (k : Fin K) : erasureSlice V i b k (fun _ ↦ a) = 0 := by
  have he (p q : Bool) :
      g.val (if p then B else A) = (1 : GG 5 5 r r).val (if q then B else A) ↔
        p = a ∧ q = a := by
    change g.val (if p then B else A) = (if q then B else A) ↔ _
    cases a
    · change g.val A = A at hf
      change g.val B ≠ B at hm
      have hne : g.val B ≠ A := fun e ↦ hAB (g.val.injective (hf.trans e.symm))
      cases p <;> cases q <;> simp [hf, hm, hne, hAB]
    · change g.val B = B at hf
      change g.val A ≠ A at hm
      have hne : g.val A ≠ B := fun e ↦ hAB (g.val.injective (e.trans hf.symm))
      cases p <;> cases q <;> simp [hf, hm, hne, hAB.symm]
  have hz := h.missing_constant_of_match hK i (g := g) (g' := 1) he
  exact (hz.elim id id) b k

private theorem two_occurrences {k : Fin K} {x : Fin (n + 1) → Bool} (hx : V k x ≠ 0)
    (a : Bool) (hz : ∀ i b, erasureSlice V i b k (fun _ ↦ a) = 0) :
    2 ≤ #{j | x j ≠ a} := by
  by_contra! hlt
  obtain ⟨i, hi⟩ := card_le_one_iff_subset_singleton.mp (Nat.le_of_lt_succ hlt)
  have he : i.removeNth x = fun _ ↦ a := by
    funext j
    change x (i.succAbove j) = a
    by_contra hne
    exact i.succAbove_ne j (mem_singleton.mp (hi (mem_filter.mpr ⟨mem_univ _, hne⟩)))
  apply hx
  have hv := hz i (x i)
  rwa [erasureSlice, ← he, Fin.insertNth_self_removeNth] at hv

/-- Neither bit can occur alone on all surviving positions. -/
theorem ErasureKL.zero_of_constant (h : ErasureKL r A B V) (hK : 2 ≤ K)
    (hr : necklaceRadius 5 ≤ r) (hA : A ∈ closedUnion r) (hB : B ∈ closedUnion r)
    (hAB : A ≠ B) (a : Bool) (i : Fin (n + 1)) (b : Bool) (k : Fin K) :
    erasureSlice V i b k (fun _ ↦ a) = 0 := by
  cases a
  · obtain ⟨g, hf, hm⟩ := exists_fix_move hr hA hB hAB
    exact h.zero_of_fix_move hK hAB false (g := g) hf hm i b k
  · obtain ⟨g, hf, hm⟩ := exists_fix_move hr hB hA hAB.symm
    exact h.zero_of_fix_move hK hAB true (g := g) hf hm i b k

/-- Every binary tuple with nonzero amplitude contains at least two ones
and at least two zeroes. For four registers this forces weight two. -/
theorem ErasureKL.weight_bounds (h : ErasureKL r A B V) (hK : 2 ≤ K)
    (hr : necklaceRadius 5 ≤ r) (hA : A ∈ closedUnion r) (hB : B ∈ closedUnion r)
    (hAB : A ≠ B) {k : Fin K} {x : Fin (n + 1) → Bool} (hx : V k x ≠ 0) :
    2 ≤ #{j | x j = true} ∧ #{j | x j = true} + 2 ≤ n + 1 := by
  have hm (a : Bool) := two_occurrences hx a
    (fun i b ↦ h.zero_of_constant hK hr hA hB hAB a i b k)
  refine ⟨by simpa using hm false, ?_⟩
  have he := card_filter_add_card_filter_not (s := univ) (fun j ↦ x j = true)
  rw [card_univ, Fintype.card_fin] at he
  exact (Nat.add_le_add_left (hm true) _).trans_eq he

end TDCSG.Five
