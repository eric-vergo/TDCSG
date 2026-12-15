/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DoublingMinorLift

/-!
# The cost of a nonlifting relation on three partitions

For each block of the third partition choose a representative. The two
other coordinates are compared to the representative in their own blocks
of columns. Representative rows in this difference matrix are zero.
-/

@[expose] public section

namespace TDCSG.Physics.DoublingMinor

open Matrix Finset

variable {ι α β γ : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  (a : ι → α) (b : ι → β) (c : ι → γ) {p : ℕ}

/-- The sum of the integer weights on a block labelled `x`. -/
def block (y : ι → ℤ) (x : α) : ℤ := ∑ i, if x = a i then y i else 0

/-- All block sums vanish modulo `p`, but no congruent vector makes them zero over ℤ. -/
structure Obstruction (p : ℕ) (y : ι → ℤ) : Prop where
  first (x) : (p : ℤ) ∣ block a y x
  second (x) : (p : ℤ) ∣ block b y x
  third (x) : (p : ℤ) ∣ block c y x
  noLift : ¬∃ z, (∀ i, (p : ℤ) ∣ z i - y i) ∧ block a z = 0 ∧ block b z = 0 ∧ block c z = 0

private theorem block_comp [Fintype α] (f : α → β) (y : ι → ℤ) :
    block (f ∘ a) y = block f (block a y) := by
  funext j
  unfold block
  have he (t : α) :
      (if j = f t then ∑ i, if t = a i then y i else 0 else 0) =
        ∑ i, if t = a i then (if j = f t then y i else 0) else 0 := by
    by_cases ht : j = f t <;> simp [ht]
  simp_rw [he]
  rw [sum_comm (s := (univ : Finset α))]
  simp

private theorem transfer [Finite γ] (f : γ → α) {y : ι → ℤ}
    (h : ∀ t, (p : ℤ) ∣ block c y t) (x : α) :
    (p : ℤ) ∣ block (f ∘ c) y x := by
  let := Fintype.ofFinite γ
  rw [block_comp]
  apply dvd_sum
  intro i _
  split
  · exact h i
  · exact dvd_zero _

private theorem congruent {y z : ι → ℤ} (h : ∀ i, (p : ℤ) ∣ z i - y i) (x : α) :
    (p : ℤ) ∣ block a z x - block a y x := by
  unfold block
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  split
  · exact h i
  · simp

private theorem paired_left (f : ι → ι) (y : ι → ℤ) (x : α) :
    (∑ i, y i * paired a (a ∘ f) b (b ∘ f) i (.inl x)) =
      block a y x - block (a ∘ f) y x := by
  simp [paired, inc, block, mul_sub, mul_ite, sum_sub_distrib]

private theorem paired_right (f : ι → ι) (y : ι → ℤ) (x : β) :
    (∑ i, y i * paired a (a ∘ f) b (b ∘ f) i (.inr x)) =
      block b y x - block (b ∘ f) y x := by
  simp [paired, inc, block, mul_sub, mul_ite, sum_sub_distrib]

private theorem subtract [DecidableEq ι] (f : ι → ι) (z : ι → ℤ) :
    block a (fun i => z i - block f z i) = block a z - block (a ∘ f) z := by
  rw [block_comp]
  funext x
  simp only [Pi.sub_apply, block, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

variable {y : ι → ℤ}

private theorem reduce [Finite γ] (h : Obstruction a b c p y) (hp : p.Prime) (g : γ → ι)
    (hg : Function.RightInverse g c) :
    ∃ (r : ℕ) (u : Fin r ↪ ι) (x : Fin r ↪ α ⊕ β),
      let D := ((paired a (a ∘ g ∘ c) b (b ∘ g ∘ c)).submatrix u x).det
      D ≠ 0 ∧ (p : ℤ) ∣ D := by
  classical
  let f := g ∘ c
  apply bad_minor _ hp y
  · rintro (x | x)
    · rw [paired_left]
      exact dvd_sub (h.first _) (transfer c (a ∘ g) h.third _)
    · rw [paired_right]
      exact dvd_sub (h.second _) (transfer c (b ∘ g) h.third _)
  · rintro ⟨z, hz, he⟩
    apply h.noLift
    refine ⟨fun i => z i - block f z i, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [sub_right_comm]
      have hc (t) := (dvd_sub_left (h.third t)).mp (congruent c he t)
      exact dvd_sub (he i) (transfer c g hc i)
    · rw [subtract]
      funext x
      exact (paired_left a b f z x).symm.trans (hz _)
    · rw [subtract]
      funext x
      exact (paired_right a b f z x).symm.trans (hz _)
    · have hc : c ∘ f = c := funext fun i => hg (c i)
      rw [subtract, hc, sub_self]

variable [Fintype γ]

omit [DecidableEq γ] in
private theorem row_count {r : ℕ} (g : γ ↪ ι) (hg : Function.RightInverse g c)
    (u : Fin r ↪ ι) (x : Fin r ↪ α ⊕ β)
    (hn : ((paired a (a ∘ g ∘ c) b (b ∘ g ∘ c)).submatrix u x).det ≠ 0) :
    r + Fintype.card γ ≤ Fintype.card ι := by
  classical
  have hd : Disjoint (univ.map u) (univ.map g) := by
    rw [disjoint_left]
    intro i hu hg'
    obtain ⟨k, _, rfl⟩ := mem_map.mp hu
    obtain ⟨t, _, ht⟩ := mem_map.mp hg'
    apply hn
    apply det_eq_zero_of_row_eq_zero k
    intro j
    simp [paired, inc, ← ht, hg t]
  have hc := card_le_univ (univ.map u ∪ univ.map g)
  rw [card_union_of_disjoint hd, card_map, card_map, card_univ, card_univ,
    Fintype.card_fin] at hc
  exact hc

variable [Fintype α] [Fintype β] [Nonempty ι]

/-- Eliminate any surjectively labelled partition. Neither of the other
two blocks of columns can occur in full in the resulting nonzero minor. -/
theorem rank_witness (h : Obstruction a b c p y) (hp : p.Prime)
    (hc : Function.Surjective c) :
    ∃ r : ℕ, p ≤ Nat.choose r (r / 2) ∧ r + Fintype.card γ ≤ Fintype.card ι ∧
      r + 2 ≤ Fintype.card α + Fintype.card β := by
  let g : γ ↪ ι := ⟨Function.surjInv hc, (Function.rightInverse_surjInv hc).injective⟩
  have hg : Function.RightInverse g c := Function.rightInverse_surjInv hc
  obtain ⟨r, u, x, hn, hd⟩ := reduce a b c h hp g hg
  have : Nonempty α := Nonempty.map a inferInstance
  have : Nonempty β := Nonempty.map b inferInstance
  exact ⟨r, (divisor_bound _ _ _ _ _ _ hn hd).1, row_count a b c g hg u x hn,
    two_missing _ _ _ _ _ _ hn⟩

/-- Use a partition with the most blocks as the last partition. A forest
realizing the three partitions has `3k - (a + b + c)` edges. -/
theorem cost (h : Obstruction a b c p y) (hp : p.Prime)
    (hc : Function.Surjective c) (ha : Fintype.card α ≤ Fintype.card γ)
    (hb : Fintype.card β ≤ Fintype.card γ) :
    ∃ r : ℕ, p ≤ Nat.choose r (r / 2) ∧
      3 * r + (Fintype.card α + Fintype.card β + Fintype.card γ) ≤ 3 * Fintype.card ι ∧
      3 * r + 2 ≤ 2 * Fintype.card ι := by
  obtain ⟨r, h₁, h₂, h₃⟩ := rank_witness a b c h hp hc
  exact ⟨r, h₁, by omega, by omega⟩

/-- Any upper bound on the forest size must accommodate a logarithmic cost. -/
theorem cost_pow (h : Obstruction a b c p y) (hp : p.Prime)
    (hc : Function.Surjective c) (ha : Fintype.card α ≤ Fintype.card γ)
    (hb : Fintype.card β ≤ Fintype.card γ) {e : ℕ}
    (he : 3 * Fintype.card ι ≤ e + Fintype.card α + Fintype.card β + Fintype.card γ) :
    p ≤ 2 ^ (e / 3) := by
  obtain ⟨r, hr, h₁, _⟩ := cost a b c h hp hc ha hb
  exact hr.trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- A nonlifting relation at seven requires at least nine vertices and
fifteen forest edges. -/
theorem seven_cost (h : Obstruction a b c 7 y) (hc : Function.Surjective c)
    (ha : Fintype.card α ≤ Fintype.card γ) (hb : Fintype.card β ≤ Fintype.card γ) :
    9 ≤ Fintype.card ι ∧
    15 + (Fintype.card α + Fintype.card β + Fintype.card γ) ≤ 3 * Fintype.card ι := by
  obtain ⟨r, hr, h₁, h₂⟩ := cost a b c h (by decide) hc ha hb
  have hsmall : ∀ i : Fin 5, Nat.choose i.val (i.val / 2) ≤ 6 := by decide
  have hlarge : 5 ≤ r := by
    by_contra! hlt
    exact (by decide : ¬7 ≤ 6) (hr.trans (hsmall ⟨r, hlt⟩))
  omega

end TDCSG.Physics.DoublingMinor
