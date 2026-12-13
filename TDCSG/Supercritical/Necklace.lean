/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Stability
public import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.StrictOrbit
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The necklace obstruction

The two regular polygons through the lens corners share exactly those corners.
Their other vertices are out of reach of the opposite disk until the radius reaches
the distance of the next vertex. In the fivefold family this happens strictly after
the first infinite orbit appears.
-/

@[expose] public section

open Complex Metric Set
open scoped Real goldenRatio

namespace TDCSG.Supercritical

/-- The upper lens corner at the radius where the two polygons first meet. -/
noncomputable def necklacePoint (n : ℕ) : ℂ := Real.tan (π / n) * I

/-- The distance of the first vertex beyond a lens corner to the opposite centre. -/
noncomputable def necklaceRadius (n : ℕ) : ℝ :=
  √((Real.cos (π / n))⁻¹ ^ 2 + 16 * Real.sin (π / n) ^ 2)

/-- The polygon of turns of the upper corner about the left centre. -/
noncomputable def necklaceLeft (n : ℕ) : Set ℂ :=
  range fun k : Fin n ↦ (rotation n leftCenter)^[k.val] (necklacePoint n)

variable {n : ℕ} {r : ℝ}

namespace Necklace

private theorem cos_pos (hn : 5 ≤ n) : 0 < Real.cos (π / n) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [Real.pi_pos, show 0 ≤ π / (n : ℝ) by positivity]
  · rw [div_lt_iff₀ (by linarith : (0 : ℝ) < n)]
    nlinarith [Real.pi_pos]

private theorem corner (hn : 5 ≤ n) :
    necklacePoint n - leftCenter =
      ((Real.cos (π / n))⁻¹ : ℝ) * exp ((π / n : ℝ) * I) := by
  have h : (Real.cos (π / n) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (cos_pos hn).ne'
  rw [necklacePoint, leftCenter, Real.tan_eq_sin_div_cos, exp_ofReal_mul_I]
  simp only [ofReal_div, ofReal_inv]
  field_simp
  ring

private theorem vertex (hn : 5 ≤ n) (k : ℕ) :
    (rotation n leftCenter)^[k] (necklacePoint n) - leftCenter =
      ((Real.cos (π / n))⁻¹ : ℝ) * exp (((1 - 2 * k) * (π / n) : ℝ) * I) := by
  rw [iterate_rotation, add_sub_cancel_left, corner hn, mul_left_comm, ← exp_nat_mul,
    ← exp_add]
  congr 2
  push_cast
  ring

/-- The first clockwise turn sends the upper corner to the lower corner. -/
theorem necklacePoint_first (hn : 5 ≤ n) :
    (rotation n leftCenter)^[1] (necklacePoint n) = -necklacePoint n := by
  have h := vertex hn 1
  norm_num only [Nat.cast_one, show (1 : ℝ) - 2 * 1 = -1 by norm_num, neg_one_mul,
    exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, leftCenter, necklacePoint, Real.tan_eq_sin_div_cos]
  have hc : (Real.cos (π / n) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (cos_pos hn).ne'
  simp only [ofReal_div, ofReal_inv, ofReal_neg]
  field_simp
  ring

private theorem left_dist (hn : 5 ≤ n) (k : ℕ) :
    dist ((rotation n leftCenter)^[k] (necklacePoint n)) leftCenter =
      (Real.cos (π / n))⁻¹ := by
  rw [dist_eq_norm, vertex hn, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr (cos_pos hn)).le]

private theorem cos_bound (hn : 5 ≤ n) {k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    Real.cos ((1 - 2 * k) * (π / n)) ≤ Real.cos (3 * (π / n)) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  let a := π / n
  have ha : 0 < a := by unfold a; positivity
  have hna : n * a = π := by unfold a; field_simp
  let x := (2 * k - 1) * a
  have hlo : 3 * a ≤ x := by unfold x; nlinarith
  have hhi : 3 * a ≤ 2 * π - x := by unfold x; nlinarith
  rw [show (1 - 2 * k) * (π / n) = -x by unfold x a; ring, Real.cos_neg]
  rcases le_total x π with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h hlo
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hhi

private theorem right_dist (hn : 5 ≤ n) {k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    necklaceRadius n ≤ dist ((rotation n leftCenter)^[k] (necklacePoint n)) rightCenter := by
  let a := π / n
  let z := (rotation n leftCenter)^[k] (necklacePoint n)
  have hcos : Real.cos (3 * a) = Real.cos a * (1 - 4 * Real.sin a ^ 2) := by
    rw [Real.cos_three_mul]
    linear_combination 4 * Real.cos a * Real.sin_sq_add_cos_sq a
  have hre : (z - leftCenter).re ≤ 1 - 4 * Real.sin a ^ 2 := by
    unfold z
    rw [vertex hn, re_ofReal_mul, exp_ofReal_mul_I_re, inv_mul_le_iff₀ (cos_pos hn)]
    exact (cos_bound hn hk hkn).trans_eq hcos
  have hdist : dist z rightCenter ^ 2 =
      dist z leftCenter ^ 2 + 4 - 4 * (z - leftCenter).re := by
    simp only [dist_eq_norm, Complex.sq_norm, normSq_apply, leftCenter, rightCenter,
      sub_re, sub_im, neg_re, neg_im, one_re, one_im]
    ring
  change necklaceRadius n ≤ dist z rightCenter
  apply Real.sqrt_le_iff.mpr
  refine ⟨dist_nonneg, ?_⟩
  rw [hdist, show dist z leftCenter = _ from left_dist hn k]
  unfold a at hre
  linarith

private theorem upper_mem (hn : 5 ≤ n) : necklacePoint n ∈ necklaceLeft n :=
  ⟨⟨0, by omega⟩, rfl⟩

/-- The lower corner belongs to the left polygon. -/
theorem necklacePoint_neg_mem_left (hn : 5 ≤ n) : -necklacePoint n ∈ necklaceLeft n :=
  ⟨⟨1, by omega⟩, necklacePoint_first hn⟩

/-- The left polygon has constant distance from its centre. -/
theorem necklaceLeft_dist {x : ℂ} (hn : 5 ≤ n) (hx : x ∈ necklaceLeft n) :
    dist x leftCenter = (Real.cos (π / n))⁻¹ := by
  obtain ⟨k, rfl⟩ := hx
  exact left_dist hn _

/-- A left vertex outside the shared corners has at least the contact distance to the right. -/
theorem necklaceLeft_opposite {x : ℂ} (hn : 5 ≤ n) (hx : x ∈ necklaceLeft n) :
    x = necklacePoint n ∨ x = -necklacePoint n ∨ necklaceRadius n ≤ dist x rightCenter := by
  obtain ⟨k, rfl⟩ := hx
  change (rotation n leftCenter)^[k.val] _ = _ ∨ _
  rcases k.val.eq_zero_or_pos with h | h
  · left; rw [h]; rfl
  right
  by_cases hk : k.val = 1
  · left
    simpa only [hk] using (necklacePoint_first hn)
  · exact .inr (right_dist hn (by omega) k.isLt)

private theorem reflect (x : ℂ) : dist (-x) rightCenter = dist x leftCenter := by
  rw [rightCenter, leftCenter, dist_eq_norm, dist_eq_norm, ← norm_neg (x - -1)]
  congr 1
  ring

private theorem reflect' (x : ℂ) : dist (-x) leftCenter = dist x rightCenter := by
  simpa using (reflect (-x)).symm

private theorem vertex_inj (hn : 5 ≤ n) :
    Function.Injective (fun k : Fin n ↦ (rotation n leftCenter)^[k.val] (necklacePoint n)) := by
  have hq : necklacePoint n - leftCenter ≠ 0 := by
    rw [← norm_ne_zero_iff, ← dist_eq_norm, necklaceLeft_dist hn (upper_mem hn)]
    exact (inv_pos.mpr (cos_pos hn)).ne'
  have hu : IsPrimitiveRoot (exp (-(2 * π * I / n))) n := by
    rw [exp_neg]
    exact (Complex.isPrimitiveRoot_exp n (by omega)).inv
  intro i j hij
  simp only [iterate_rotation, add_right_inj] at hij
  exact Fin.ext (hu.pow_inj i.isLt j.isLt (mul_right_cancel₀ hq hij))

private theorem count (hn : 5 ≤ n) (hs : (Real.cos (π / n))⁻¹ < necklaceRadius n) :
    (necklaceLeft n ∪ Neg.neg '' necklaceLeft n).ncard = 2 * n - 2 := by
  have hf : (necklaceLeft n).Finite := finite_range _
  have hi : necklaceLeft n ∩ Neg.neg '' necklaceLeft n =
      {necklacePoint n, -necklacePoint n} := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      rcases necklaceLeft_opposite hn hx with h | h | h
      · exact .inl h
      · exact .inr h
      · rw [reflect, necklaceLeft_dist hn hy] at h
        exact absurd h hs.not_ge
    · rintro (rfl | h)
      · exact ⟨upper_mem hn, _, necklacePoint_neg_mem_left hn, neg_neg _⟩
      · rw [mem_singleton_iff] at h
        exact h ▸ (show -necklacePoint n ∈ necklaceLeft n ∩ Neg.neg '' necklaceLeft n from
          ⟨necklacePoint_neg_mem_left hn, _, upper_mem hn, rfl⟩)
  have hnq : necklacePoint n ≠ -necklacePoint n := by
    intro he
    have h : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
      vertex_inj hn (he.trans (necklacePoint_first hn).symm)
    exact Nat.zero_ne_one (congrArg Fin.val h)
  have hc : (necklaceLeft n).ncard = n := by
    unfold necklaceLeft
    rw [ncard_range_of_injective (vertex_inj hn), Nat.card_fin]
  have h := ncard_union_add_ncard_inter _ _ hf (hf.image Neg.neg)
  rw [hi, ncard_pair hnq, ncard_image_of_injective _ neg_injective, hc] at h
  omega

private theorem turn_left (hn : 5 ≤ n) {x : ℂ} (hx : x ∈ necklaceLeft n) :
    rotation n leftCenter x ∈ necklaceLeft n := by
  obtain ⟨k, rfl⟩ := hx
  dsimp only
  rw [← Function.iterate_succ_apply' (rotation n leftCenter)]
  by_cases hk : k.val + 1 < n
  · exact ⟨⟨_, hk⟩, rfl⟩
  · rw [show k.val.succ = n by omega, iterate_rotation_self (by omega)]
    exact upper_mem hn

private theorem turn_right (n : ℕ) (x : ℂ) :
    rotation n rightCenter (-x) = -rotation n leftCenter x := by
  unfold rotation leftCenter rightCenter
  ring

private theorem rotation_closed (hn : 5 ≤ n) (hr : r < necklaceRadius n) {x : ℂ}
    (hx : x ∈ necklaceLeft n ∪ Neg.neg '' necklaceLeft n) (hd : x ∈ leftDisk r) :
    rotation n leftCenter x ∈ necklaceLeft n := by
  apply turn_left hn
  rcases hx with h | ⟨y, hy, rfl⟩
  · exact h
  rcases necklaceLeft_opposite hn hy with rfl | rfl | he
  · exact necklacePoint_neg_mem_left hn
  · simpa using upper_mem hn
  · rw [leftDisk, mem_closedBall, reflect'] at hd
    exact absurd (he.trans hd) hr.not_ge

private theorem necklace_sub (hn : 5 ≤ n) (hr : r < necklaceRadius n) :
    orbit n n r r (necklacePoint n) ⊆ necklaceLeft n ∪ Neg.neg '' necklaceLeft n := by
  have hn₀ : n ≠ 0 := by omega
  refine orbit_subset (.inl (upper_mem hn)) ?_ ?_
  · apply mem_preserving_of_mapsTo hn₀ (iterate_genA_self hn₀ r)
    intro x hx
    change diskRotation n leftCenter r x ∈ _
    by_cases h : x ∈ leftDisk r
    · rw [diskRotation_of_mem h]
      exact .inl (rotation_closed hn hr hx h)
    · rwa [diskRotation_of_notMem h]
  · apply mem_preserving_of_mapsTo hn₀ (iterate_genB_self hn₀ r)
    intro x hx
    change diskRotation n rightCenter r x ∈ _
    by_cases h : x ∈ rightDisk r
    · rw [diskRotation_of_mem h]
      have hn' : -x ∈ necklaceLeft n ∪ Neg.neg '' necklaceLeft n := by
        rcases hx with hx | ⟨y, hy, rfl⟩
        · exact .inr ⟨_, hx, rfl⟩
        · exact .inl (by simpa using hy)
      have hneg : -x ∈ leftDisk r := by rwa [leftDisk, mem_closedBall, reflect']
      refine .inr ⟨_, rotation_closed hn hr hn' hneg, ?_⟩
      simpa using (turn_right n (-x)).symm
    · rwa [diskRotation_of_notMem h]

private theorem necklace_sup (hn : 5 ≤ n) (hs : (Real.cos (π / n))⁻¹ ≤ r) :
    necklaceLeft n ∪ Neg.neg '' necklaceLeft n ⊆ orbit n n r r (necklacePoint n) := by
  have hA : necklacePoint n ∈ leftDisk r := by
    rw [leftDisk, mem_closedBall, necklaceLeft_dist hn (upper_mem hn)]
    exact hs
  have hB : -necklacePoint n ∈ rightDisk r := by
    rw [rightDisk, mem_closedBall, reflect, necklaceLeft_dist hn (upper_mem hn)]
    exact hs
  have hleft : necklaceLeft n ⊆ orbit n n r r (necklacePoint n) := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← iterate_diskRotation_of_mem hA]
    exact (show MapsTo (genA n r) (orbit n n r r (necklacePoint n)) _ from
      fun _ h ↦ apply_mem_orbit (permA_mem_GG n n r r) h).iterate k.val
        (mem_orbit_self _ _ _ _ _)
  refine union_subset hleft ?_
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  have he (l : ℕ) : (rotation n rightCenter)^[l] (-necklacePoint n) =
      -(rotation n leftCenter)^[l] (necklacePoint n) := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ih, turn_right,
        Function.iterate_succ_apply']
  rw [← he, ← iterate_diskRotation_of_mem hB]
  exact (show MapsTo (genB n r) (orbit n n r r (necklacePoint n)) _ from
    fun _ h ↦ apply_mem_orbit (permB_mem_GG n n r r) h).iterate k.val
      (hleft (necklacePoint_neg_mem_left hn))

end Necklace

open Necklace

/-- The closed-disk necklace orbit is exactly the two reflected polygons, with two
corners shared. The lower endpoint is included. -/
theorem necklace_orbit (hn : 5 ≤ n) (hs : (Real.cos (π / n))⁻¹ ≤ r)
    (hr : r < necklaceRadius n) :
    orbit n n r r (necklacePoint n) = necklaceLeft n ∪ Neg.neg '' necklaceLeft n ∧
    (orbit n n r r (necklacePoint n)).ncard = 2 * n - 2 ∧
    (orbit n n r r (necklacePoint n)).Finite := by
  have he := Subset.antisymm (necklace_sub hn hr) (necklace_sup hn hs)
  have hf : (necklaceLeft n).Finite := finite_range _
  exact ⟨he, he.symm ▸ count hn (hs.trans_lt hr), he.symm ▸ hf.union (hf.image _)⟩

/-- In the strict interval, every vertex avoids both boundary circles. -/
theorem necklace_avoids_boundary (hn : 5 ≤ n) (hs : (Real.cos (π / n))⁻¹ < r)
    (hr : r < necklaceRadius n) {x : ℂ} (hx : x ∈ orbit n n r r (necklacePoint n)) :
    dist x leftCenter ≠ r ∧ dist x rightCenter ≠ r := by
  have ha {y : ℂ} (hy : y ∈ necklaceLeft n) :
      dist y leftCenter ≠ r ∧ dist y rightCenter ≠ r := by
    refine ⟨((necklaceLeft_dist hn hy).trans_lt hs).ne, ?_⟩
    rcases necklaceLeft_opposite hn hy with rfl | rfl | h
    · rw [← reflect', necklaceLeft_dist hn (necklacePoint_neg_mem_left hn)]
      exact hs.ne
    · rw [reflect, necklaceLeft_dist hn (upper_mem hn)]
      exact hs.ne
    · exact (hr.trans_le h).ne'
  rcases necklace_sub hn hr hx with h | ⟨y, hy, rfl⟩
  · exact ha h
  · rw [reflect', reflect]
    exact (ha hy).symm

/-- The common circumradius of the pentagons. -/
theorem necklace_inner_five : (Real.cos (π / (5 : ℕ)))⁻¹ = √5 - 1 := by
  rw [Nat.cast_ofNat, Real.cos_pi_div_five]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The exact fivefold outer radius of the necklace. -/
theorem necklaceRadius_five : necklaceRadius 5 = 2 * √(4 - √5) := by
  rw [necklaceRadius, necklace_inner_five, Nat.cast_ofNat, Real.sin_sq_eq_half_sub,
    Real.cos_two_mul, Real.cos_pi_div_five,
    show (√5 - 1) ^ 2 + 16 * (1 / 2 - (2 * ((1 + √5) / 4) ^ 2 - 1) / 2) =
        2 ^ 2 * (4 - √5) by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)],
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private theorem inner_five_lt_critical : (Real.cos (π / (5 : ℕ)))⁻¹ < criticalRadius 5 := by
  rw [necklace_inner_five, CriticalRadius.criticalRadius_five, Real.goldenRatio]
  apply Real.lt_sqrt_of_sq_lt
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

/-- The fivefold first-infinite threshold lies strictly inside the necklace interval. -/
theorem criticalRadius_five_lt_necklaceRadius : criticalRadius 5 < necklaceRadius 5 := by
  rw [CriticalRadius.criticalRadius_five, necklaceRadius_five, Real.goldenRatio]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hb : √5 < 5 / 2 := by nlinarith
  have hp : 0 < 4 - √5 := by linarith
  apply Real.sqrt_lt' (by positivity : 0 < 2 * √(4 - √5)) |>.mpr
  nlinarith [Real.sq_sqrt hp.le]

/-- In the fivefold family the infinite orbit of zero coexists with a whole open ball
of finite-orbit points in the overlap, from the first infinite radius onward until the
next necklace contact. -/
theorem five_coexistence (h : criticalRadius 5 ≤ r) (hr : r < necklaceRadius 5) :
    (orbit 5 5 r r 0).Infinite ∧ ∃ ε > 0,
      ball (necklacePoint 5) ε ⊆ {p ∈ overlap r | (orbit 5 5 r r p).Finite} ∧
      ¬ (ball (necklacePoint 5) ε).Countable := by
  have hs := inner_five_lt_critical.trans_le h
  refine ⟨CriticalRadius.infinite_orbit_zero_five (CriticalRadius.criticalRadius_five ▸ h), ?_⟩
  have hf := (necklace_orbit (n := 5) le_rfl hs.le hr).2.2
  obtain ⟨δ, hδ, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hf
  have hl := necklaceLeft_dist (n := 5) le_rfl (upper_mem le_rfl)
  have hb : dist (necklacePoint 5) rightCenter = (Real.cos (π / (5 : ℕ)))⁻¹ :=
    (reflect' _).symm.trans (necklaceLeft_dist le_rfl (necklacePoint_neg_mem_left le_rfl))
  let ε := min δ (r - (Real.cos (π / (5 : ℕ)))⁻¹)
  have he : 0 < ε := lt_min hδ (sub_pos.mpr hs)
  refine ⟨ε, he, ?_, ?_⟩
  · intro p hp
    obtain ⟨hd, hg⟩ := lt_min_iff.mp (mem_ball.mp hp)
    refine ⟨⟨mem_closedBall.mpr ?_, mem_closedBall.mpr ?_⟩,
      finite_of_encard_le_coe (hN p (mem_ball.mpr hd) r (by linarith))⟩
    · linarith [dist_triangle p (necklacePoint 5) leftCenter]
    · linarith [dist_triangle p (necklacePoint 5) rightCenter]
  · intro hc
    obtain ⟨p, hp, hnp⟩ := (hc.dense_compl ℝ).inter_open_nonempty _ isOpen_ball
      (nonempty_ball.mpr he)
    exact hnp hp

/-- At the critical radius itself, the open ball consists of uncountably many
finite-orbit seeds despite the infinite orbit through zero. -/
theorem five_critical_coexistence :
    (orbit 5 5 (criticalRadius 5) (criticalRadius 5) 0).Infinite ∧ ∃ ε > 0,
      ball (necklacePoint 5) ε ⊆ {p ∈ overlap (criticalRadius 5) |
        (orbit 5 5 (criticalRadius 5) (criticalRadius 5) p).Finite} ∧
      ¬ (ball (necklacePoint 5) ε).Countable :=
  five_coexistence le_rfl criticalRadius_five_lt_necklaceRadius

/-- Throughout the strict necklace interval the upper corner obstructs universal
infinitude in each seed domain. -/
theorem necklace_not_allInfinite (hn : 5 ≤ n) (hs : (Real.cos (π / n))⁻¹ < r)
    (hr : r < necklaceRadius n) (D : Set ℂ)
    (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    ¬ AllInfinite n n r D := by
  have hl := (necklaceLeft_dist hn (upper_mem hn)).trans_lt hs
  have hb := (reflect' (necklacePoint n)).symm.trans_lt
    ((necklaceLeft_dist hn (necklacePoint_neg_mem_left hn)).trans_lt hs)
  have hq : necklacePoint n ∈ D := by
    rcases hD with rfl | rfl | rfl
    · exact .inl (mem_closedBall.mpr hl.le)
    · exact .inl (mem_ball.mpr hl)
    · exact ⟨mem_closedBall.mpr hl.le, mem_closedBall.mpr hb.le⟩
  exact fun h ↦ h.2 _ hq (necklace_orbit hn hs.le hr).2.2

/-- The fivefold necklace radius is a lower bound for universal infinitude and
both density properties, independently of the seed domain. -/
theorem five_obstructions (hr : 0 < r) (hlt : r < necklaceRadius 5) (D : Set ℂ)
    (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    ¬ AllInfinite 5 5 r D ∧ ¬ HasDense 5 5 r D ∧ ¬ AllDense 5 5 r D := by
  have hno (S : Set ℂ) (hS : S = closedUnion r ∨ S = openUnion r ∨ S = overlap r) :
      ¬ AllInfinite 5 5 r S := by
    by_cases h : criticalRadius 5 ≤ r
    · exact necklace_not_allInfinite le_rfl (inner_five_lt_critical.trans_le h) hlt S hS
    rintro ⟨⟨p, hp⟩, hi⟩
    exact h (criticalRadius_le (infinite_GG_of_infinite_orbit (hi p hp)))
  exact ⟨hno D hD, fun h ↦ hno _ (.inl rfl) (h.allInfinite hr),
    fun h ↦ hno D hD (h.allInfinite hr)⟩

end TDCSG.Supercritical
