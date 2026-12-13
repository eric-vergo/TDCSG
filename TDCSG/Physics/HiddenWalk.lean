/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Hidden

/-!
# The simple walk to the common vertex

The eight perimeter points followed by the common vertex are distinct. All nine vertices and
all eight intermediate right centres are pairwise distinct.
-/

@[expose] public section

namespace TDCSG.Five.Hidden

open scoped goldenRatio

/-- Perimeter in traversal order. The final step goes from the last point to zero. -/
noncomputable def rim : List ℂ :=
  [ray 0 + ray 1, ray 1, ray 1 + ray 2, ray 2, ray 2 + ray 3, ray 3, ray 3 + ray 0, ray 0]

/-- Right centres before the last edge. The last edge uses a new right centre at `2`. -/
noncomputable def bridges : List ℂ :=
  [ray 1 + 2, 2 * zeta, ray 2 + 2 * zeta, 2 * zeta ^ 2, ray 3 + 2 * zeta ^ 2,
    ray 3 + 2, ray 0 + 2 * zeta ^ 3]

/-- These rays give a direct similarity of fan A. -/
theorem fan_similarity (j : ℕ) :
    Rhomb.side 1 (2 * j) = ((φ : ℂ) - 1) * zeta * ray j := by
  have ht : Rhomb.turn ^ 2 = zeta := by
    rw [Rhomb.turn, neg_sq, ← pow_mul, show 3 * 2 = 5 + 1 by decide,
      pow_succ, zeta_pow_five, one_mul]
  rw [Rhomb.side, pow_mul, ht, ray, pointE, Cyc.embed]
  push_cast
  ring

private theorem real_kernel (v : Cyc) (h : Cyc.embed v = 0) :
    2 * v.c0 - v.c1 = 0 ∧ v.c1 - v.c2 - v.c3 = 0 := by
  have e := congrArg Complex.re h
  simp only [Cyc.embed, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero, Complex.zero_re, re_zeta, re_zeta_sq, re_zeta_pow_three] at e
  apply eq_zero_of_add_mul_phi_eq_zero
  push_cast
  linarith

private theorem faithful : Function.Injective Cyc.embed := by
  intro u v h
  have e : Cyc.embed (u - v) = 0 := by simp [h]
  have a := real_kernel _ e
  have b := real_kernel (Cyc.mulZeta (u - v)) (by simp [e])
  simp only [Cyc.mulZeta, Cyc.sub_def] at a b
  ext <;> omega

/-- Coordinates of `2 ζ^j`. -/
def unitStep : ℕ → Cyc
  | 0 => ⟨2, 0, 0, 0⟩
  | j + 1 => Cyc.mulZeta (unitStep j)

theorem embed_unitStep (j : ℕ) : Cyc.embed (unitStep j) = 2 * zeta ^ j := by
  induction j with
  | zero => simp [unitStep, Cyc.embed]
  | succ j ih => rw [unitStep, Cyc.embed_mulZeta, ih, pow_succ]; ring

/-- Coordinates of a radial tip. -/
def tip (j : ℕ) := unitStep j - unitStep (j + 1)

theorem embed_tip (j : ℕ) : Cyc.embed (tip j) = ray j := by
  rw [tip, Cyc.embed_sub, embed_unitStep, embed_unitStep, pow_succ, ray]
  ring

/-- Even including the intervening right centres, no test centre is repeated. -/
theorem simple : (rim ++ bridges ++ [2, 0]).Nodup := by
  let l : List Cyc := [tip 0 + tip 1, tip 1, tip 1 + tip 2, tip 2, tip 2 + tip 3,
    tip 3, tip 3 + tip 0, tip 0, tip 1 + unitStep 0, unitStep 1, tip 2 + unitStep 1,
    unitStep 2, tip 3 + unitStep 2, tip 3 + unitStep 0, tip 0 + unitStep 3,
    unitStep 0, ⟨0, 0, 0, 0⟩]
  have hl : l.Nodup := by decide +revert
  have he : Cyc.embed ⟨0, 0, 0, 0⟩ = 0 := by simp [Cyc.embed]
  simpa only [l, List.map_cons, List.map_nil, Cyc.embed_add, embed_tip, embed_unitStep,
    pow_zero, pow_one, mul_one, he, rim, bridges, List.cons_append, List.nil_append]
    using hl.map faithful

end TDCSG.Five.Hidden
