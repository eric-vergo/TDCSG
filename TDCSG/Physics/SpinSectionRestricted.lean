/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinSectionLoops

/-! # Transfer without complete fibres fails on a subgroup of path words -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

namespace Uniform

/-- Keep just the path words with equal phases at the four inputs. -/
def group : Subgroup (Perm (Fin 4)) where
  carrier := {p | ∃ z, Reach path p (fun _ ↦ z)}
  one_mem' := ⟨1, .one⟩
  mul_mem' := by rintro p q ⟨z, hz⟩ ⟨v, hv⟩; exact ⟨z * v, hz.mul hv⟩
  inv_mem' := by rintro p ⟨z, hz⟩; exact ⟨z⁻¹, hz.inv⟩

/-- The restricted fibres still carry exactly the phases of their realizing words. -/
def fibre (p : group) (s : Fin 4 → ℂˣ) : Prop :=
  Reach path p.val s ∧ ∀ i j, s i = s j

private def d (i : Fin 4) : ℂˣ := if i = 0 ∨ i = 2 then 1 else quarter

private theorem frame : Frame path d := by
  have aux (x y : Fin 4) (hne : x ≠ y) (hd : -d x ^ 2 = d y ^ 2) (i : Fin 4) :
      ((edge x y hne).phase i * d i) ^ 2 = d (swap x y i) ^ 2 := by
    simp only [Turn.phase, edge, Perm.support_swap hne, Finset.mem_insert, Finset.mem_singleton]
    by_cases hx : i = x
    · rw [hx, ite_eq_left (.inl rfl), mul_pow, quarter_sq, neg_one_mul, swap_apply_left, hd]
    by_cases hy : i = y
    · rw [hy, ite_eq_left (.inr rfl), mul_pow, quarter_sq, neg_one_mul, swap_apply_right,
        ← hd, neg_neg]
    rw [ite_eq_right (not_or.mpr ⟨hx, hy⟩), one_mul, swap_apply_of_ne_of_ne hx hy]
  rintro a ha
  rcases ha with rfl | rfl | ha
  · exact aux _ _ _ (by simp [d, quarter_sq])
  · exact aux _ _ _ (by simp [d, quarter_sq])
  · obtain rfl : a = edge (0 : Fin 4) 1 (by decide) := ha
    exact aux _ _ _ (by simp [d, quarter_sq])

private theorem fourth (i : Fin 4) : (d i ^ 2) ^ 2 = 1 := by
  unfold d
  split <;> simp [quarter_sq]

theorem available (p : group) : ∃ s, fibre p s := by
  obtain ⟨z, hz⟩ := p.property
  exact ⟨_, hz, fun _ _ ↦ rfl⟩

/-- Every allowed row has total one. -/
theorem product (p : group) (s : Fin 4 → ℂˣ) (h : fibre p s) : ∏ i, s i = 1 := by
  have hs := congrArg (fun z : ℂˣ ↦ z ^ 2) (h.1.frame frame 0)
  simp only [mul_pow, fourth, mul_one] at hs
  rw [Finset.prod_congr rfl (fun i _ ↦ h.2 i 0), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← pow_mul] at hs
  exact hs

private def a : Perm (Fin 4) := swap 0 1 * swap 2 3
private def b : Perm (Fin 4) := swap 0 3 * swap 1 2

private theorem mem {p : Perm (Fin 4)} (hs : Perm.sign p = 1)
    (hd : ∀ i, -d i ^ 2 = d (p i) ^ 2) : p ∈ group := by
  refine ⟨quarter, (path_tree.fibre path_nontrivial frame _ _).mpr ⟨?_, ?_, .inr ?_⟩⟩
  · exact (path_tree.positions path_nontrivial p).mpr (.inl hs)
  · intro i
    rw [mul_pow, quarter_sq, neg_one_mul, hd]
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change quarter ^ (2 * 2) = _
    rw [pow_mul, quarter_sq]
    simp [signature, hs]

private theorem ha : a ∈ group := by
  apply mem
  · rw [a, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
    simp
  intro i
  fin_cases i <;> simp [a, d, swap_apply_def, quarter_sq]

private theorem hb : b ∈ group := by
  apply mem
  · rw [b, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
    simp
  intro i
  fin_cases i <;> simp [b, d, swap_apply_def, quarter_sq]

/-- The two pair exchanges still connect all four positions. -/
theorem transitive (i j : Fin 4) : ∃ p : group, p • i = j := by
  have aux (k : Fin 4) : ∃ p : group, p • (0 : Fin 4) = k := by
    fin_cases k
    · exact ⟨1, rfl⟩
    · exact ⟨⟨a, ha⟩, rfl⟩
    · exact ⟨⟨a * b, group.mul_mem ha hb⟩, rfl⟩
    · exact ⟨⟨b, hb⟩, rfl⟩
  obtain ⟨p, rfl⟩ := aux i
  obtain ⟨q, rfl⟩ := aux j
  exact ⟨q * p⁻¹, by rw [mul_smul, inv_smul_smul]⟩

private theorem forced (s : Fin 4 → ℂˣ) (h : fibre ⟨a, ha⟩ s) : s 0 ^ 2 = -1 := by
  have he : (s 0 * d 0) ^ 2 = d 1 ^ 2 := h.1.frame frame 0
  simpa [d, quarter_sq] using he

/-- The trivial character transfers to the required total. Nevertheless the lift of
the exchange of two pairs must square to minus one, ruling out a section. -/
theorem obstruction :
    (∃ χ : MulAction.stabilizer group (0 : Fin 4) →* ℂˣ, χ.transfer = 1) ∧
      ¬ Compatible fibre := by
  constructor
  · choose t ht using transitive 0
    exact ⟨1, MonoidHom.ext fun p ↦ by rw [transfer_apply _ t ht]; simp⟩
  rintro ⟨f, hf, hm⟩
  let x : group := ⟨a, ha⟩
  have hx : x * x = 1 := Subtype.ext (by change a * a = 1; decide)
  have hone : f 1 0 = 1 := by
    have h := hm 1 1 0
    rw [one_mul, one_smul] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)
  have h := hm x x 0
  rw [hx, hone, (hf x).2 _ 0, ← sq, forced _ (hf x)] at h
  exact (show (1 : ℂ) ≠ -1 by norm_num) (congrArg Units.val h)

end Uniform

end TDCSG.Physics.SpinSection
