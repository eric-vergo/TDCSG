/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeepCover
public import TDCSG.Walls.DeepShort
import all TDCSG.Walls.DeepShort

/-!
# An empty open unit disk between middle-level vertices

An explicit weight-one label has all five positive neighbours on the middle
levels, but no closer middle-level point in either one-sided limit.
-/

@[expose] public section

open Complex Filter Topology
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

/-- A shallow vertex whose internal projection is near zero. -/
def shallowCenter : Label := ![3, 1, -2, -2, 1]

theorem weight_shallowCenter : weight shallowCenter = 1 := by decide

theorem proj_shallowCenter : proj shallowCenter = (φ : ℂ) ^ 4 := by
  have h : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  rw [proj_apply, Fin.sum_univ_five]
  norm_num [shallowCenter, dir, Fin.val_ofNat]
  linear_combination (norm := skip) zeta_add_zeta_pow_four - 2 * zeta_sq_add_zeta_cube -
    ((φ : ℂ) ^ 2 + φ + 2) * h
  rw [Real.goldenRatio]; push_cast; ring

theorem internal_shallowCenter : internal shallowCenter = ((5 - 3 * φ : ℝ) : ℂ) := by
  change (∑ j, (shallowCenter j : ℂ) * dir j ^ 2) = _
  simp_rw [sq (dir _), ← dir_add]
  rw [Fin.sum_univ_five]
  norm_num [shallowCenter, dir, Fin.val_ofNat,
    show (1 + 1 : Fin 5) = 2 by rfl, show (2 + 2 : Fin 5) = 4 by rfl,
    show (3 + 3 : Fin 5) = 1 by rfl, show (4 + 4 : Fin 5) = 3 by rfl]
  linear_combination (norm := skip) -2 * zeta_add_zeta_pow_four + zeta_sq_add_zeta_cube
  rw [Real.goldenRatio]; push_cast; ring

private theorem bounds_phi : 1617 / 1000 < φ ∧ φ < 81 / 50 := by
  have h := Real.one_lt_goldenRatio
  constructor <;> by_contra! hn
  · nlinarith [Real.goldenRatio_sq, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ φ + 1617 / 1000 - 1 by linarith)]
  · nlinarith [Real.goldenRatio_sq, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ φ + 81 / 50 - 1 by linarith)]

private theorem shallow_bound {u : ℂ} (hu : ‖u‖ ≤ 1 / 100) :
    ‖internal shallowCenter + u‖ ≤ 4 / 25 := by
  refine (norm_add_le _ _).trans ?_
  rw [internal_shallowCenter, norm_real, Real.norm_eq_abs]
  obtain ⟨hl, hh⟩ := bounds_phi
  rw [abs_of_pos (by linarith : 0 < 5 - 3 * φ)]
  linarith

private theorem shallow_component {u : ℂ} (hu : ‖u‖ ≤ 1 / 100) (i : Fin 5) :
    |((internal shallowCenter + u) * conj (dir i)).re| ≤ 4 / 25 := by
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_conj, norm_dir, mul_one]
  exact shallow_bound hu

private theorem eventually_shift_norm (k : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖(-1 : ℂ) ^ k * ε‖ ≤ 1 / 100 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε he
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos he.1]
  exact he.2.le

theorem shallow_neighbor (k : ℕ) (i : Fin 5) :
    proj shallowCenter + dir i ∈ deepVertices (penroseSide k) := by
  let a := shallowCenter + basis i
  have hw : weight a = 2 := by simp [a, weight_shallowCenter]
  have hp : proj a = proj shallowCenter + dir i := by simp [a]
  refine ⟨?_, a, Or.inl hw, hp⟩
  change ∀ᶠ ε : ℝ in 𝓝[>] 0, _ ∈ penroseWindow ((-1 : ℂ) ^ k * ε)
  filter_upwards [eventually_shift_norm k] with ε he
  have hs : internal shallowCenter + (-1 : ℂ) ^ k * ε ∈ cubeSlice 1 := by
    rw [cubeSlice_one, mem_pentagon_iff]
    intro j
    linarith [(abs_le.mp (shallow_component he j)).1, bounds_phi.1]
  have ht := cubeSlice_two_of_middle hs i
    (by linarith [(abs_le.mp (shallow_component he (i + i))).2, bounds_phi.1])
  rw [cubeSlice_two, add_right_comm] at ht
  refine ⟨a, hp, Or.inr (Or.inl ⟨hw, ?_⟩)⟩
  rwa [show a = shallowCenter + basis i from rfl, internal_add, internal_basis]

private theorem adjacent_norm (i : Fin 5) : ‖dir i + dir (i + 1)‖ = φ := by
  have h : dir i + dir (i + 1) = dir (i + 3) * (-(φ : ℂ)) := by
    rw [← zeta_sq_add_zeta_cube, mul_add, ← show dir 2 = zeta ^ 2 by rfl,
      ← show dir 3 = zeta ^ 3 by rfl, ← dir_add, ← dir_add]
    fin_cases i <;> rfl
  rw [h, norm_mul, norm_dir, one_mul, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.goldenRatio_pos]

private theorem short_from_shallow {d : Label} (hw : weight d = 1 ∨ weight d = 2)
    (hp : ‖proj d‖ < 1) (hi : ‖internal d‖ ≤ φ + 4 / 25) :
    ∃ i, d = basis i + basis (i + 2) := by
  have hs : ∑ j, (-d) j ^ 2 < 3 := by
    have hp' := parseval_five d
    have he : (weight d : ℝ) ^ 2 ≤ 4 := by rcases hw with h | h <;> rw [h] <;> norm_num
    have hh : ‖internal d‖ < 9 / 5 := by linarith [bounds_phi.2]
    have hl : ∑ j, (d j : ℝ) ^ 2 < 3 := by
      nlinarith [norm_nonneg (proj d), norm_nonneg (internal d)]
    simp only [Pi.neg_apply, neg_sq]
    exact_mod_cast hl
  rcases hw with h | h
  · obtain ⟨i, hi⟩ := peel (show weight (-d) < 0 by rw [map_neg, h]; norm_num)
    let b := -d + basis i
    have hb : weight b = 0 := by simp [b, h]
    have heven : Even (∑ j, (b j ^ 2 - b j)) := by
      apply Finset.even_sum
      intro j _
      rcases Int.even_or_odd (b j) with h | h
      · exact (h.pow_of_ne_zero (by decide : 2 ≠ 0)).sub h
      · exact h.pow.sub_odd h
    rw [Finset.sum_sub_distrib, ← weight_apply b, hb, sub_zero, Int.even_iff] at heven
    have he : b = 0 := by
      funext k
      have h := Finset.single_le_sum (f := fun l ↦ b l ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ k)
      have hb' : ∑ l, b l ^ 2 < 2 := by unfold b; omega
      exact sq_eq_zero_iff.mp (le_antisymm (by omega) (sq_nonneg _))
    have hd : d = basis i := by
      unfold b at he
      exact (neg_add_eq_zero.mp he)
    rw [hd, proj_basis, norm_dir] at hp
    exact hp.false.elim
  · obtain ⟨i, j, hne, he⟩ := neg_pair (a := -d) (by rw [map_neg, h]) (by omega)
    have hd := neg_injective he
    rw [hd, map_add, proj_basis, proj_basis] at hp
    rcases five_cases i j hne with rfl | rfl | rfl | rfl
    · rw [adjacent_norm] at hp
      exact (Real.one_lt_goldenRatio.not_ge hp.le).elim
    · rw [add_comm, adjacent_norm] at hp
      exact (Real.one_lt_goldenRatio.not_ge hp.le).elim
    · exact ⟨_, hd⟩
    · exact ⟨_, hd.trans (add_comm _ _)⟩

theorem GenericShift.shallow_distance {u : ℂ} (hu : GenericShift u) (hn : ‖u‖ ≤ 1 / 100)
    {z : ℂ} (hz : z ∈ deepVertices (penroseWindow u)) : 1 ≤ ‖z - proj shallowCenter‖ := by
  obtain ⟨a, hd, rfl, x, hx⟩ := (hu.deepVertices_iff z).mp hz
  by_contra! hp
  obtain ⟨hi, hh⟩ := middle_bounds hu hx hd
  let d := a - shallowCenter
  have hw : weight d = 1 ∨ weight d = 2 := by
    unfold d
    rw [map_sub, weight_shallowCenter]
    unfold Deep at hd
    omega
  have he : internal d = (internal a + u) - (internal shallowCenter + u) := by
    rw [add_sub_add_right_eq_sub, internal_sub]
  have hi' : ‖internal d‖ ≤ φ + 4 / 25 := by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hi (shallow_bound hn))
  obtain ⟨i, h⟩ := short_from_shallow hw (by unfold d; rwa [map_sub]) hi'
  have hw' : weight a = 3 := by
    have h' := congrArg weight h
    unfold d at h'
    rw [map_sub, weight_shallowCenter, map_add, weight_basis, weight_basis] at h'
    omega
  let j := (i + 1) + (i + 1)
  have hl := (hh j).2 hw'
  rw [h, internal_add, internal_basis, internal_basis, internal_step_two] at he
  rw [eq_add_of_sub_eq he.symm, add_mul, add_re, mul_assoc, mul_conj', norm_dir,
    ofReal_one, one_pow, mul_one, neg_re, ofReal_re] at hl
  linarith [(abs_le.mp (shallow_component hn j)).2, Real.goldenRatio_sq, bounds_phi.1]

theorem shallow_distance (k : ℕ) {z : ℂ} (hz : z ∈ deepVertices (penroseSide k)) :
    1 ≤ ‖z - proj shallowCenter‖ := by
  obtain ⟨hz, hd⟩ := hz
  change ∀ᶠ ε : ℝ in 𝓝[>] 0, z ∈ penroseWindow ((-1 : ℂ) ^ k * ε) at hz
  obtain ⟨ε, hg, hn, he⟩ :=
    (frequently_genericShift.and_eventually ((eventually_shift_norm k).and hz)).exists
  have hu : GenericShift ((-1 : ℂ) ^ k * ε) := by
    rcases Nat.even_or_odd k with h | h
    · simpa [h.neg_one_pow] using hg
    · simpa [h.neg_one_pow] using hg.neg
  exact hu.shallow_distance hn ⟨he, hd⟩

end TDCSG.Five.Label

end
