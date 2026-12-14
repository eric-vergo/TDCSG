/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.EqualGap
import TDCSG.CriticalRadius.RadiusLens

/-!
# Three polygons in each disk

Target statements in the equal-order family:

* `necklaceRadius 10 < √(34 - 14 * √5) ∧ √(34 - 14 * √5) ≤ overlapSuperRadius 10 10`.
* `necklaceRadius 12 < √(44 - 24 * √3) ∧ √(44 - 24 * √3) ≤ overlapSuperRadius 12 12`.

Use coordinates `u = z + 1` in the left disk and `u = 1 - z` in the right.
Changing coordinates sends `u` to `2 - u`. Three polygons suffice in either chart.
-/

public section

open Complex Metric Set
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical

namespace PolygonTrap

noncomputable section

variable {n : ℕ} {a b c r t D : ℝ} {u : ℂ}

private def vertex (a x : ℝ) : ℂ := a * exp ((x : ℂ) * I)

/-- The parity of the index selects one of two orientations. -/
private def polygon (n : ℕ) (a : ℝ) (d : ℤ) : Set ℂ :=
  (vertex a ∘ (fun k : ℤ ↦ k * (π / (n : ℝ)))) ''
    {k : ℤ | -(n : ℤ) ≤ k ∧ k ≤ n ∧ k % 2 = d}

private theorem polygon_finite (n : ℕ) (a : ℝ) (d : ℤ) : (polygon n a d).Finite := by
  apply Set.Finite.image
  exact (finite_Icc (-(n : ℤ)) n).subset fun _ h ↦ ⟨h.1, h.2.1⟩

private theorem polygon_conj {d : ℤ} (hu : u ∈ polygon n a d) :
    conj u ∈ polygon n a d := by
  obtain ⟨k, ⟨hl, hh, hd⟩, rfl⟩ := hu
  refine ⟨-k, ⟨by omega, by omega, by omega⟩, ?_⟩
  simp [vertex, ← Complex.exp_conj]

private theorem polygon_turn (hn : 7 ≤ n) {d : ℤ} (hu : u ∈ polygon n a d) :
    exp (-(2 * π * I / n)) * u ∈ polygon n a d := by
  obtain ⟨k, ⟨hl, hh, hd⟩, rfl⟩ := hu
  change exp _ * vertex a (k * (π / (n : ℝ))) ∈ _
  rw [vertex, mul_left_comm, ← exp_add]
  by_cases hk : -(n : ℤ) ≤ k - 2
  · refine ⟨k - 2, ⟨hk, by omega, by omega⟩, ?_⟩
    simp only [Function.comp_apply, vertex]
    push_cast
    congr 2
    ring
  · refine ⟨k - 2 + 2 * n, ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [Function.comp_apply, vertex]
    rw [← Complex.exp_periodic (-(2 * π * I / n) + (↑((k : ℝ) * (π / n)) * I))]
    push_cast
    congr 2
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
    ring

private theorem across_sq (a x : ℝ) :
    ‖2 - vertex a x‖ ^ 2 = a ^ 2 + 4 - 4 * a * Real.cos x := by
  rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, vertex, norm_mul,
    norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one, sq_abs]
  simp [exp_ofReal_mul_I_re]
  ring

/-- Past the last possible switch, the distance to the other centre only increases. -/
private theorem check {P : Set ℂ} (hn : 7 ≤ n) (ha : 0 ≤ a) (hr : r < √D)
    (hc : ∀ {v}, v ∈ P → conj v ∈ P) (d m : ℤ) (hm : 0 ≤ m)
    (hD : D ≤ a ^ 2 + 4 - 4 * a * Real.cos (m * (π / (n : ℝ))))
    (h : ∀ k : ℤ, 0 ≤ k → k < m → k % 2 = d →
      2 - vertex a (k * (π / (n : ℝ))) ∈ P)
    (hu : u ∈ polygon n a d) (hd : ‖2 - u‖ ≤ r) : 2 - u ∈ P := by
  obtain ⟨k, ⟨hl, hh, hk⟩, rfl⟩ := hu
  let x := π / (n : ℝ)
  change ‖2 - vertex a (k * x)‖ ≤ r at hd
  have ht : 0 < x := by unfold x; positivity
  have hm' : |k| < m := by
    by_contra! he
    have hx : |(k : ℝ)| * x ≤ π := by
      rw [← Int.cast_abs]
      have hkn : (↑|k| : ℝ) ≤ n := by exact_mod_cast (abs_le.mpr ⟨hl, hh⟩ : |k| ≤ (n : ℤ))
      exact (mul_le_mul_of_nonneg_right hkn ht.le).trans_eq (by unfold x; field_simp)
    have hcos : Real.cos (k * x) ≤ Real.cos (m * x) := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos ht]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hx
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) ht.le
    apply (hd.trans_lt hr).not_ge
    apply Real.sqrt_le_iff.mpr
    refine ⟨norm_nonneg _, hD.trans ?_⟩
    rw [across_sq]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hcos (by positivity)) _
  rcases le_total 0 k with hk' | hk'
  · exact h k hk' ((le_abs_self k).trans_lt hm') hk
  · simpa [map_ofNat, vertex, ← Complex.exp_conj] using
      hc (h (-k) (by omega) ((neg_le_abs k).trans_lt hm') (by omega))

private def triple (n : ℕ) (a b c : ℝ) :=
  polygon n a 0 ∪ polygon n b 0 ∪ polygon n c 1

private theorem triple_conj (hu : u ∈ triple n a b c) : conj u ∈ triple n a b c := by
  rcases hu with (h | h) | h
  · exact .inl (.inl (polygon_conj h))
  · exact .inl (.inr (polygon_conj h))
  · exact .inr (polygon_conj h)

private theorem triple_turn (hn : 7 ≤ n) (hu : u ∈ triple n a b c) :
    exp (-(2 * π * I / n)) * u ∈ triple n a b c := by
  rcases hu with (h | h) | h
  · exact .inl (.inl (polygon_turn hn h))
  · exact .inl (.inr (polygon_turn hn h))
  · exact .inr (polygon_turn hn h)

private theorem lower (hn : 7 ≤ n) (ha : 1 ≤ a)
    (hle : a ≤ necklaceRadius n)
    (h : ∀ {r : ℝ}, r < √D → ∀ {u : ℂ}, u ∈ triple n a b c → ‖2 - u‖ ≤ r →
      2 - u ∈ triple n a b c) : √D ≤ overlapSuperRadius n n := by
  let r := overlapSuperRadius n n
  by_contra! hr
  have ha' : a ≤ r := hle.trans (necklaceRadius_le_overlapSuperRadius hn)
  have hp : (a : ℂ) - 1 ∈ overlap r := by
    constructor
    · simpa [mem_closedBall, leftCenter, dist_eq_norm, leftDisk, Real.norm_of_nonneg
        (by linarith : 0 ≤ a)] using ha'
    · rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter,
        show (a : ℂ) - 1 - 1 = ((a - 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  let P := triple n a b c
  let S := (fun u : ℂ ↦ u - 1) '' P ∪ (fun u : ℂ ↦ 1 - u) '' P
  have hP : P.Finite := ((polygon_finite ..).union (polygon_finite ..)).union (polygon_finite ..)
  have hs : S.Finite := (hP.image _).union (hP.image _)
  have hneg {z : ℂ} (hz : z ∈ S) : -z ∈ S := by
    rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact .inr ⟨u, hu, by simp⟩
    · exact .inl ⟨u, hu, by simp⟩
  have hl {z : ℂ} (hz : z ∈ S) (hd : z ∈ leftDisk r) : rotation n leftCenter z ∈ S := by
    have hu : z + 1 ∈ P := by
      rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · simpa using hu
      · rw [show (1 : ℂ) - u + 1 = 2 - u by ring]
        apply h hr hu
        simpa only [leftDisk, mem_closedBall, dist_eq_norm, leftCenter, sub_neg_eq_add,
          show (1 : ℂ) - u + 1 = 2 - u by ring] using hd
    exact .inl ⟨_, triple_turn hn hu, by unfold rotation leftCenter; ring⟩
  have hi := (allInfinite_overlap_sInf (admissible_of_seven_le hn hn)).2 _ hp
  apply hi
  apply hs.subset
  have hn₀ : n ≠ 0 := by omega
  refine orbit_subset (.inl ⟨a, .inl (.inl ⟨0, ⟨by omega, by omega, rfl⟩,
    by simp [vertex]⟩), rfl⟩) ?_ ?_
  · apply mem_preserving_of_mapsTo hn₀ (iterate_genA_self hn₀ r)
    intro z hz
    change diskRotation n leftCenter r z ∈ _
    by_cases hd : z ∈ leftDisk r
    · rw [diskRotation_of_mem hd]
      exact hl hz hd
    · rwa [diskRotation_of_notMem hd]
  · apply mem_preserving_of_mapsTo hn₀ (iterate_genB_self hn₀ r)
    intro z hz
    change diskRotation n rightCenter r z ∈ _
    by_cases hd : z ∈ rightDisk r
    · rw [diskRotation_of_mem hd, show rotation n rightCenter z =
          -rotation n leftCenter (-z) by unfold rotation leftCenter rightCenter; ring]
      apply hneg (hl (hneg hz) _)
      rw [leftDisk, mem_closedBall, leftCenter, dist_neg_neg]
      exact hd
    · rwa [diskRotation_of_notMem hd]

/-- The two vertices have complementary horizontal coordinates and equal heights. -/
private def Contact (a x b y : ℝ) : Prop :=
  a * Real.cos x + b * Real.cos y = 2 ∧ a * Real.sin x = b * Real.sin y

private theorem Contact.symm {x y : ℝ} (h : Contact a x b y) : Contact b y a x :=
  ⟨(add_comm ..).trans h.1, h.2.symm⟩

private theorem Contact.switch {x y p q : ℝ} (h : Contact a x b y)
    (hu : vertex b y ∈ triple n p q c) : 2 - vertex a x ∈ triple n p q c := by
  have he : 2 - vertex a x = conj (vertex b y) := by
    apply Complex.ext <;>
      simp only [sub_re, sub_im, Complex.re_ofNat, Complex.im_ofNat, vertex, conj_re,
        conj_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] <;>
      linarith [h.1, h.2]
  exact he.symm ▸ triple_conj hu

private theorem axial : vertex a 0 ∈ polygon n a 0 :=
  ⟨0, ⟨by omega, by omega, rfl⟩, by simp⟩

private theorem even_step (hn : 7 ≤ n) :
    vertex a (2 * (π / (n : ℝ))) ∈ polygon n a 0 :=
  ⟨2, ⟨by omega, by omega, rfl⟩, by norm_num⟩

private theorem odd_step (hn : 7 ≤ n) :
    vertex a (π / (n : ℝ)) ∈ polygon n a 1 :=
  ⟨1, ⟨by omega, by omega, rfl⟩, by norm_num⟩

private theorem odd_next (hn : 7 ≤ n) :
    vertex a (3 * (π / (n : ℝ))) ∈ polygon n a 1 :=
  ⟨3, ⟨by omega, by omega, rfl⟩, by norm_num⟩

private theorem cos_three (t : ℝ) :
    Real.cos (3 * t) = Real.cos t * (2 * Real.cos (2 * t) - 1) := by
  rw [Real.cos_three_mul, Real.cos_two_mul]
  ring

private theorem sin_three (t : ℝ) :
    Real.sin (3 * t) = Real.sin t * (1 + 2 * Real.cos (2 * t)) := by
  rw [Real.sin_three_mul, Real.cos_two_mul_eq_one_sub]
  ring

private theorem cos_four (t : ℝ) :
    Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
  rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]

private theorem necklace_sq (n : ℕ) : necklaceRadius n ^ 2 =
    (Real.cos (π / n) ^ 2)⁻¹ + 8 * (1 - Real.cos (2 * (π / n))) := by
  rw [necklaceRadius, Real.sq_sqrt (by positivity), inv_pow, Real.cos_two_mul_eq_one_sub]
  ring

private theorem bounds (hn : 7 ≤ n) (ha : 1 ≤ a) (hle : a ^ 2 ≤ necklaceRadius n ^ 2)
    (hD : necklaceRadius n ^ 2 < D)
    (h : ∀ {r : ℝ}, r < √D → ∀ {u : ℂ}, u ∈ triple n a b c → ‖2 - u‖ ≤ r →
      2 - u ∈ triple n a b c) :
    necklaceRadius n < √D ∧ √D ≤ overlapSuperRadius n n := by
  exact ⟨Real.lt_sqrt_of_sq_lt hD, lower hn ha
    (le_of_sq_le_sq hle (Real.sqrt_nonneg _)) h⟩

end

end PolygonTrap

open PolygonTrap

/-- An axial seed stays trapped past the necklace threshold at order ten. -/
theorem polygonTrap_ten :
    necklaceRadius 10 < √(34 - 14 * √5) ∧
      √(34 - 14 * √5) ≤ overlapSuperRadius 10 10 := by
  let t : ℝ := π / (10 : ℕ)
  let a := √5 - 1
  let b := 3 - √5
  let c := 2 * b * Real.cos t
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hlow : 2.236 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhigh : √5 < 2.237 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h₂ : Real.cos (2 * t) = (1 + √5) / 4 := by
    rw [show 2 * t = π / 5 by unfold t; push_cast; ring, Real.cos_pi_div_five]
  have h₄ : Real.cos (4 * t) = (√5 - 1) / 4 := by
    rw [cos_four, h₂]
    nlinarith
  have hsq : Real.cos t ^ 2 = (5 + √5) / 8 := by
    rw [Real.cos_two_mul] at h₂
    linarith
  have hi : (Real.cos t ^ 2)⁻¹ = (10 - 2 * √5) / 5 := by
    rw [hsq]; field_simp; nlinarith
  have hn : necklaceRadius 10 ^ 2 = (40 - 12 * √5) / 5 := by
    rw [necklace_sq, hi, h₂]; ring
  have ha : 1 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have ht : 0 < Real.cos t := lt_of_lt_of_le (by norm_num)
    (CriticalRadius.three_quarters_le_cos_pi_div (by decide : 5 ≤ 10))
  have hm : c * Real.cos t = (5 - √5) / 2 := by
    rw [show c = 2 * b * Real.cos t by rfl, mul_assoc, ← sq, hsq]
    unfold b; nlinarith
  have hc : c ^ 2 = 20 - 8 * √5 := by
    rw [show c ^ 2 = 2 * b * (c * Real.cos t) by unfold c; ring, hm]
    unfold b; nlinarith
  have h₀ : Contact a 0 b 0 := by simp [Contact, a, b]; ring
  have haa : Contact a (2 * t) a (2 * t) :=
    ⟨by rw [h₂]; unfold a; nlinarith, rfl⟩
  have hbc : Contact b (2 * t) c t := by
    refine ⟨?_, ?_⟩
    · rw [hm, h₂]; unfold b; nlinarith
    · rw [Real.sin_two_mul]; unfold c; ring
  have hn₇ : 7 ≤ 10 := by decide
  refine bounds (a := a) (b := b) (c := c) hn₇ ha (by rw [hn]; unfold a; nlinarith)
    (by rw [hn]; linarith) ?_
  intro r hr u hu hd
  rcases hu with (hu | hu) | hu
  · refine check hn₇ (by linarith : 0 ≤ a) hr triple_conj 0 4 (by decide) ?_ ?_ hu hd
    · rw [Int.cast_ofNat, h₄]; unfold a; nlinarith
    intro k hk hk' h
    rcases (by omega : k = 0 ∨ k = 2) with rfl | rfl
    · rw [Int.cast_zero, zero_mul]
      exact h₀.switch (.inl (.inr axial))
    · rw [Int.cast_ofNat]
      exact haa.switch (.inl (.inl (even_step hn₇)))
  · refine check hn₇ hb hr triple_conj 0 4 (by decide) ?_ ?_ hu hd
    · rw [Int.cast_ofNat, h₄]; unfold b; nlinarith
    intro k hk hk' h
    rcases (by omega : k = 0 ∨ k = 2) with rfl | rfl
    · rw [Int.cast_zero, zero_mul]
      exact h₀.symm.switch (.inl (.inl axial))
    · rw [Int.cast_ofNat]
      exact hbc.switch (.inr (odd_step hn₇))
  · refine check hn₇ (by unfold c; positivity : 0 ≤ c) hr triple_conj 1 3 (by decide)
      ?_ ?_ hu hd
    · rw [Int.cast_ofNat, hc, cos_three, h₂, mul_assoc 4 c, ← mul_assoc c, hm]
      nlinarith
    intro k hk hk' h
    rw [show k = 1 by omega, Int.cast_one, one_mul]
    exact hbc.symm.switch (.inl (.inr (even_step hn₇)))

/-- An axial seed stays trapped past the necklace threshold at order twelve. -/
theorem polygonTrap_twelve :
    necklaceRadius 12 < √(44 - 24 * √3) ∧
      √(44 - 24 * √3) ≤ overlapSuperRadius 12 12 := by
  let t : ℝ := π / (12 : ℕ)
  let a := 2 * √3 - 2
  let b := 4 - 2 * √3
  let c := (Real.cos t)⁻¹
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hlow : 1.732 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhigh : √3 < 1.733 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hangle : 2 * t = π / 6 := by unfold t; push_cast; ring
  have h₂ : Real.cos (2 * t) = √3 / 2 := by rw [hangle, Real.cos_pi_div_six]
  have hs₂ : Real.sin (2 * t) = 1 / 2 := by rw [hangle, Real.sin_pi_div_six]
  have h₄ : Real.cos (4 * t) = 1 / 2 := by rw [cos_four, h₂]; nlinarith
  have h₅ : Real.cos (5 * t) = Real.sin t := by
    rw [show 5 * t = π / 2 - t by linarith, Real.cos_pi_div_two_sub]
  have hsq : Real.cos t ^ 2 = (2 + √3) / 4 := by
    rw [Real.cos_two_mul] at h₂
    linarith
  have hi : (Real.cos t ^ 2)⁻¹ = 8 - 4 * √3 := by
    rw [hsq]; field_simp; nlinarith
  have hn : necklaceRadius 12 ^ 2 = 16 - 8 * √3 := by
    rw [necklace_sq, hi, h₂]; ring
  have ha : 1 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have ht : 0 < Real.cos t := lt_of_lt_of_le (by norm_num)
    (CriticalRadius.three_quarters_le_cos_pi_div (by decide : 5 ≤ 12))
  have hm : c * Real.cos t = 1 := inv_mul_cancel₀ ht.ne'
  have hc : c ^ 2 = 8 - 4 * √3 := by unfold c; rw [inv_pow, hi]
  have hy : c * Real.sin t = 2 - √3 := by
    rw [Real.sin_two_mul] at hs₂
    unfold c
    field_simp
    apply mul_right_cancel₀ ht.ne'
    nlinarith [congrArg (fun x ↦ (2 - √3) * x) hsq]
  have h₀ : Contact a 0 b 0 := by simp [Contact, a, b]; ring
  have hac : Contact a (2 * t) c (3 * t) := by
    refine ⟨?_, ?_⟩
    · rw [cos_three, ← mul_assoc c, hm, h₂]; unfold a; nlinarith
    · rw [sin_three, ← mul_assoc c, hy, h₂, hs₂]; unfold a; nlinarith
  have hcc : Contact c t c t := ⟨by rw [hm]; norm_num, rfl⟩
  have hn₇ : 7 ≤ 12 := by decide
  refine bounds (a := a) (b := b) (c := c) hn₇ ha (by rw [hn]; unfold a; nlinarith)
    (by rw [hn]; linarith) ?_
  intro r hr u hu hd
  rcases hu with (hu | hu) | hu
  · refine check hn₇ (by linarith : 0 ≤ a) hr triple_conj 0 4 (by decide) ?_ ?_ hu hd
    · rw [Int.cast_ofNat, h₄]; unfold a; nlinarith
    intro k hk hk' h
    rcases (by omega : k = 0 ∨ k = 2) with rfl | rfl
    · rw [Int.cast_zero, zero_mul]
      exact h₀.switch (.inl (.inr axial))
    · rw [Int.cast_ofNat]
      exact hac.switch (.inr (odd_next hn₇))
  · refine check hn₇ hb hr triple_conj 0 2 (by decide) ?_ ?_ hu hd
    · rw [Int.cast_ofNat, h₂]; unfold b; nlinarith
    intro k hk hk' h
    rw [show k = 0 by omega, Int.cast_zero, zero_mul]
    exact h₀.symm.switch (.inl (.inl axial))
  · refine check hn₇ (by unfold c; positivity : 0 ≤ c) hr triple_conj 1 5 (by decide)
      ?_ ?_ hu hd
    · rw [Int.cast_ofNat, hc, h₅, mul_assoc 4 c, hy]
      linarith
    intro k hk hk' h
    rcases (by omega : k = 1 ∨ k = 3) with rfl | rfl
    · rw [Int.cast_one, one_mul]
      exact hcc.switch (.inr (odd_step hn₇))
    · rw [Int.cast_ofNat]
      exact hac.symm.switch (.inl (.inl (even_step hn₇)))

end TDCSG.Supercritical
