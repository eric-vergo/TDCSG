/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.CriticalRadius.ActiveTripleItinerary

/-!
# Return gaps on active frame rays

A repeated centre word bounds the distance between its initial physical sites.
At equal slopes, an injective ray gives a nonzero cyclotomic translation, so
the positions cannot be arbitrarily close.
-/

@[expose] public noncomputable section

open Complex Metric Polynomial Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ProjectionHeight.ActiveFrameRay

open ProjectionHeight ActiveTriple

variable {m n : ℕ} {p : ℂ} {R : ℝ} (a : ActiveFrameRay m n p R)

/-- Number of changes of disk centre between cuts `s` and `s + L`. -/
noncomputable def switchCount (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => switchCount s L +
      (open scoped Classical in if a.center (s + L + 1) = a.center (s + L) then 0 else 1)

/-- The centre word of length `b` starting at a cut. -/
noncomputable def centerWord (b s : ℕ) : Fin b → Bool := fun i ↦
  open scoped Classical in if a.center (s + i) = leftCenter then false else true

/-- Distinct centre words of length `b` starting at cuts `s, …, s + L`. -/
noncomputable def observedWords (b s L : ℕ) : ℕ :=
  ((Finset.range (L + 1)).image fun i ↦ centerWord a b (s + i)).card

theorem switchCount_le (s L : ℕ) : switchCount a s L ≤ L := by
  classical
  induction L with
  | zero => simp [switchCount]
  | succ L ih =>
    rw [switchCount]
    split <;> omega

private theorem center_eq_left_or_right (i : ℕ) :
    a.center i = leftCenter ∨ a.center i = rightCenter := by
  rcases a.turn i with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Every symbol of the centre word determines the corresponding disk centre. -/
theorem center_eq_of_centerWord_eq {s t b : ℕ}
    (hw : centerWord a b s = centerWord a b t) (i : Fin b) :
    a.center (s + i) = a.center (t + i) := by
  have he := congrFun hw i
  rcases a.center_eq_left_or_right (s + i) with h₁ | h₁ <;>
    rcases a.center_eq_left_or_right (t + i) with h₂ | h₂
  · exact h₁.trans h₂.symm
  · norm_num [centerWord, h₁, h₂, leftCenter, rightCenter] at he
  · norm_num [centerWord, h₁, h₂, leftCenter, rightCenter] at he
  · exact h₁.trans h₂.symm

private theorem slope_norm (hN : m.lcm n ≠ 0) (i : ℕ) : ‖(a.frame i).1‖ = 1 :=
  norm_eq_one_of_pow_eq_one (a.pow_eq_one i) hN

private theorem mul_test (hN : m.lcm n ≠ 0) (i : ℕ) :
    (a.frame i).1 * a.test i = a.center i - (a.frame i).2 := by
  have hne := norm_ne_zero_iff.mp ((a.slope_norm hN i).trans_ne one_ne_zero)
  exact mul_div_cancel₀ _ hne

private theorem mul_test_step (hN : m.lcm n ≠ 0) (i : ℕ) :
    (a.frame (i + 1)).1 * (a.test (i + 1) - a.test i) = a.center (i + 1) - a.center i := by
  have h₁ := congrArg Prod.fst (a.step i)
  have h₂ := congrArg Prod.snd (a.step i)
  dsimp only at h₁ h₂
  rw [mul_sub, a.mul_test hN, h₁, mul_assoc, a.mul_test hN, h₂]
  ring

private theorem half_step (hN : m.lcm n ≠ 0) (i : ℕ) :
    (a.test (i + 1) - a.test i) / 2 =
      (a.frame (i + 1)).1⁻¹ * ((a.center (i + 1) - a.center i) / 2) := by
  have hne := norm_ne_zero_iff.mp ((a.slope_norm hN (i + 1)).trans_ne one_ne_zero)
  rw [← a.mul_test_step hN i, mul_div_assoc, inv_mul_cancel_left₀ hne]

private theorem size_half_step (hN : m.lcm n ≠ 0) (i : ℕ) :
    CyclotomicSize (m.lcm n)
      (open scoped Classical in if a.center (i + 1) = a.center i then 0 else 1)
      ((a.test (i + 1) - a.test i) / 2) := by
  classical
  rw [a.half_step hN]
  have hq : ((a.frame (i + 1)).1⁻¹) ^ m.lcm n = 1 := by rw [inv_pow, a.pow_eq_one, inv_one]
  have hc := CyclotomicSize.of_pow_eq_one hN hq
  rcases a.center_eq_left_or_right (i + 1) with h₁ | h₁ <;>
    rcases a.center_eq_left_or_right i with h₂ | h₂
  · simpa [h₁, h₂] using CyclotomicSize.zero (m.lcm n)
  · norm_num [h₁, h₂, leftCenter, rightCenter]
    simpa using hc.neg
  · norm_num [h₁, h₂, leftCenter, rightCenter, mul_one]
    exact hc
  · simpa [h₁, h₂] using CyclotomicSize.zero (m.lcm n)

/-- The normalized test displacement has conjugate bound given by the number of
centre changes. Turns that stay in the same disk contribute zero. -/
theorem cyclotomicSize_half_test_sub (hN : m.lcm n ≠ 0) (s L : ℕ) :
    CyclotomicSize (m.lcm n) (switchCount a s L) ((a.test (s + L) - a.test s) / 2) := by
  classical
  induction L with
  | zero => simpa [switchCount] using CyclotomicSize.zero (m.lcm n)
  | succ L ih =>
    have hs := ih.add (a.size_half_step hN (s + L))
    convert hs using 1
    · rw [switchCount, Nat.cast_add]
      split <;> simp_all
    · rw [← Nat.add_assoc]
      ring

/-- With equal slopes and centres, half the physical separation is the modulus of
the normalized test displacement. -/
theorem dist_site_eq_two_mul_norm (hN : m.lcm n ≠ 0) {s t : ℕ}
    (hu : (a.frame s).1 = (a.frame t).1) (hc : a.center s = a.center t) :
    dist (site a s) (site a t) = 2 * ‖(a.test t - a.test s) / 2‖ := by
  have he : (a.frame t).1 * (a.test t - a.test s) = site a s - site a t := by
    rw [mul_sub, a.mul_test hN, ← hu, a.mul_test hN, hc, site, site, hu]
    ring
  rw [dist_eq_norm, ← he, norm_mul, a.slope_norm hN, one_mul, norm_div, Complex.norm_two]
  ring

include a in
private theorem sq_gap_nonneg (h : Admissible m n) (k : ℕ) :
    0 ≤ R ^ 2 - threshold m n k ^ 2 := by
  obtain ⟨i, _, hi⟩ := a.exists_mem_block_threshold_le_dist (k := k) h 0
  have hT := nonneg_of_mem_radii (isLeast_threshold h k).1
  have hR := mem_closedBall.mp (a.active i)
  rw [dist_comm] at hi
  exact sub_nonneg.mpr (pow_le_pow_left₀ hT (hi.trans hR) 2)

/-- A repeated centre word at equal slopes gives a positive lower bound on the
squared gap. The count is the number of actual changes of disk during the return. -/
theorem one_le_mul_switchCount_pow_of_return (h : Admissible m n) {k s L : ℕ} (hL : 0 < L)
    (hu : (a.frame s).1 = (a.frame (s + L)).1)
    (hw : centerWord a (k + 1) s = centerWord a (k + 1) (s + L)) :
    1 ≤ (R ^ 2 - threshold m n k ^ 2) *
      (switchCount a s L : ℝ) ^ (2 * ((m.lcm n).totient / 2 - 1)) := by
  have hN := three_le_lcm h
  have hN₀ : m.lcm n ≠ 0 := by omega
  have hc (i : ℕ) (hi : i ≤ k) : a.center (s + i) = a.center (s + L + i) :=
    a.center_eq_of_centerWord_eq hw ⟨i, by omega⟩
  have hdist := a.dist_site_eq_two_mul_norm hN₀ hu (by simpa using hc 0 (Nat.zero_le _))
  have hne : site a s ≠ site a (s + L) := by
    intro he
    have hb : (a.frame s).2 = (a.frame (s + L)).2 := by
      simpa only [site, hu, add_right_inj] using he
    have he' := a.injective (Prod.ext hu hb)
    omega
  have hz : (a.test (s + L) - a.test s) / 2 ≠ 0 := by
    intro he
    rw [he, norm_zero, mul_zero] at hdist
    exact hne (dist_eq_zero.mp hdist)
  have hb := site_bound h a a hc
  rw [hdist] at hb
  have hR := a.sq_gap_nonneg h k
  have hgap : ‖(a.test (s + L) - a.test s) / 2‖ ^ 2 ≤ R ^ 2 - threshold m n k ^ 2 := by
    have hm : ‖(a.test (s + L) - a.test s) / 2‖ ≤ √(R ^ 2 - threshold m n k ^ 2) := by
      linarith
    simpa only [Real.sq_sqrt hR] using (pow_le_pow_left₀ (norm_nonneg _) hm 2)
  have hnorm := (a.cyclotomicSize_half_test_sub hN₀ s L).one_le_mul_pow hN hz
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hnorm 2
  rw [one_pow, mul_pow, ← pow_mul, mul_comm ((m.lcm n).totient / 2 - 1) 2] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hgap (by positivity))

private theorem order_eq_of_center_eq {i j : ℕ} (h : a.center i = a.center j) :
    a.order i = a.order j := by
  rcases a.turn i with ⟨h₁, hc₁⟩ | ⟨h₁, hc₁⟩ <;>
    rcases a.turn j with ⟨h₂, hc₂⟩ | ⟨h₂, hc₂⟩ <;>
    first | exact h₁.trans h₂.symm | norm_num [hc₁, hc₂, leftCenter, rightCenter] at h

/-- Repeating the same centre word at equal slopes translates every test by
the same vector in seed coordinates. -/
theorem test_sub_eq_of_return (hN : m.lcm n ≠ 0) {b s t : ℕ}
    (hu : (a.frame s).1 = (a.frame t).1) (hw : centerWord a b s = centerWord a b t)
    (i : Fin b) : a.test (t + i) - a.test (s + i) = a.test t - a.test s := by
  have hc (j : ℕ) (hj : j < b) : a.center (s + j) = a.center (t + j) :=
    a.center_eq_of_centerWord_eq hw ⟨j, hj⟩
  have step (j : ℕ) (hj : j < b)
      (hh : (a.frame (s + j)).1 = (a.frame (t + j)).1) :
      (a.frame (s + (j + 1))).1 = (a.frame (t + (j + 1))).1 := by
    simp only [← Nat.add_assoc, a.step, a.order_eq_of_center_eq (hc j hj), hh]
  have main (j : ℕ) (hj : j < b) :
      (a.frame (s + j)).1 = (a.frame (t + j)).1 ∧
      a.test (t + j) - a.test (s + j) = a.test t - a.test s := by
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      have hlt := Nat.lt_of_succ_lt hj
      obtain ⟨hslope, htest⟩ := ih hlt
      have hs := step j hlt hslope
      refine ⟨hs, ?_⟩
      have he := a.half_step hN (s + j)
      have he' := a.half_step hN (t + j)
      simp only [Nat.add_assoc] at he he'
      rw [hs, hc (j + 1) hj, hc j hlt, ← he'] at he
      linear_combination htest - 2 * he
  exact (main i i.isLt).2

/-- The two copies of a repeated block give a smaller enclosing disk for the
whole block, with a squared saving equal to one quarter the squared return. -/
theorem exists_window_center_of_return (hN : m.lcm n ≠ 0) {b s t : ℕ}
    (hu : (a.frame s).1 = (a.frame t).1) (hw : centerWord a b s = centerWord a b t) :
    ∃ q : ℂ, ∀ i : Fin b, dist (a.test (s + i)) q ^ 2 +
      ‖(a.test t - a.test s) / 2‖ ^ 2 ≤ R ^ 2 := by
  let d := (a.test t - a.test s) / 2
  refine ⟨p - d, fun i ↦ ?_⟩
  have he := a.test_sub_eq_of_return hN hu hw i
  have h₁ : dist (a.test (s + i)) p ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp (a.active (s + i))) 2
  have h₂ : dist (a.test (t + i)) p ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp (a.active (t + i))) 2
  have hp := parallelogram_law_with_norm ℝ (a.test (s + i) - (p - d)) d
  have ha : a.test (s + i) - (p - d) + d = a.test (t + i) - p := by
    dsimp only [d]
    linear_combination -he
  have hb : a.test (s + i) - (p - d) - d = a.test (s + i) - p := by ring
  rw [ha, hb, ← dist_eq_norm, ← dist_eq_norm] at hp
  change dist (a.test (s + i)) (p - d) ^ 2 + ‖d‖ ^ 2 ≤ R ^ 2
  rw [dist_eq_norm]
  linarith

/-- This exact return displacement bounds the radius of every supporting
triple from the repeated block. -/
theorem support_sq_add_return_sq_le (hN : m.lcm n ≠ 0) {b s t : ℕ}
    (hu : (a.frame s).1 = (a.frame t).1) (hw : centerWord a b s = centerWord a b t)
    (u : Fin 3 → Fin b) {r : ℝ} (hr : 0 ≤ r)
    (hs : Supports (fun j ↦ a.test (s + u j)) r) :
    r ^ 2 + ‖(a.test t - a.test s) / 2‖ ^ 2 ≤ R ^ 2 := by
  obtain ⟨q, hq⟩ := a.exists_window_center_of_return hN hu hw
  obtain ⟨j, hj⟩ := hs q
  exact (add_le_add (pow_le_pow_left₀ hr hj 2) le_rfl).trans (hq (u j))

/-- More starting cuts than observed words times available slopes force a repeated
word with equal initial slopes. Both starts are in the sampled interval. -/
theorem exists_return_of_observedWords (h : Admissible m n) {k s L : ℕ}
    (hobs : m.lcm n * observedWords a (k + 1) s L ≤ L) :
    ∃ i j, s ≤ i ∧ i < j ∧ j ≤ s + L ∧
      (a.frame i).1 = (a.frame j).1 ∧ centerWord a (k + 1) i = centerWord a (k + 1) j := by
  classical
  have hN : 0 < m.lcm n := (by decide : 0 < 3).trans_le (three_le_lcm h)
  let Q := nthRootsFinset (m.lcm n) (1 : ℂ)
  let W := (Finset.range (L + 1)).image fun i ↦ centerWord a (k + 1) (s + i)
  let f (i : Fin (L + 1)) : Q × W :=
    (⟨(a.frame (s + i)).1, (mem_nthRootsFinset hN _).mpr (a.pow_eq_one _)⟩,
      ⟨centerWord a (k + 1) (s + i), Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.isLt)⟩)
  have hc : Fintype.card (Q × W) < Fintype.card (Fin (L + 1)) := by
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Q,
      (isPrimitiveRoot_factor hN.ne').card_nthRootsFinset, W, observedWords] using
      Nat.lt_succ_of_le hobs
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have finish (i j : Fin (L + 1)) (hlt : i < j) (he : f i = f j) :
      ∃ i j, s ≤ i ∧ i < j ∧ j ≤ s + L ∧
        (a.frame i).1 = (a.frame j).1 ∧ centerWord a (k + 1) i = centerWord a (k + 1) j := by
    refine ⟨s + i, s + j, Nat.le_add_right .., Nat.add_lt_add_left hlt s, ?_, ?_, ?_⟩
    · exact Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) s
    · exact congrArg (fun v : Q × W ↦ v.1.val) he
    · exact congrArg (fun v : Q × W ↦ v.2.val) he
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact finish i j hlt he
  · exact finish j i hgt he.symm

/-- An upper bound on the number of observed words gives an effective lower bound
on the squared threshold gap using only the sampled interval. -/
theorem one_le_mul_lag_pow_of_observedWords (h : Admissible m n) {k s L : ℕ}
    (hobs : m.lcm n * observedWords a (k + 1) s L ≤ L) :
    1 ≤ (R ^ 2 - threshold m n k ^ 2) * (L : ℝ) ^ (2 * ((m.lcm n).totient / 2 - 1)) := by
  obtain ⟨i, j, his, hij, hj, hu, hw⟩ := a.exists_return_of_observedWords h hobs
  have he : i + (j - i) = j := Nat.add_sub_of_le hij.le
  have hg := a.one_le_mul_switchCount_pow_of_return h (k := k) (s := i) (L := j - i)
    (Nat.sub_pos_of_lt hij) (by rwa [he]) (by rwa [he])
  apply hg.trans
  have hcount : switchCount a i (j - i) ≤ L := (a.switchCount_le i (j - i)).trans (by omega)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcount) _) (a.sq_gap_nonneg h k)

/-- The number of observed binary centre words is bounded by the size of the
full alphabet of words. -/
theorem observedWords_le_pow (b s L : ℕ) : observedWords a b s L ≤ 2 ^ b := by
  unfold observedWords
  exact (Finset.card_le_univ _).trans_eq (by simp)

include a in
/-- The full binary alphabet gives an unconditional return bound. A measured
word count can replace it by `one_le_mul_lag_pow_of_observedWords`. -/
theorem one_le_mul_alphabet_pow (h : Admissible m n) (k : ℕ) :
    1 ≤ (R ^ 2 - threshold m n k ^ 2) *
      ((m.lcm n : ℝ) * 2 ^ (k + 1)) ^ (2 * ((m.lcm n).totient / 2 - 1)) := by
  have hg := a.one_le_mul_lag_pow_of_observedWords h (s := 0)
    (Nat.mul_le_mul_left (m.lcm n) (a.observedWords_le_pow (k + 1) 0 _))
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hg

include a in
/-- The return argument alone gives strictness of the finite frame thresholds. -/
theorem threshold_lt_radius_of_return (h : Admissible m n) (k : ℕ) :
    threshold m n k < R := by
  have hg := a.one_le_mul_alphabet_pow h k
  have hsq := a.sq_gap_nonneg h k
  have hpos : 0 < R ^ 2 - threshold m n k ^ 2 := by
    apply hsq.lt_of_ne'
    intro he
    rw [he, zero_mul] at hg
    norm_num at hg
  have hT := nonneg_of_mem_radii (isLeast_threshold h k).1
  have hR := dist_nonneg.trans (mem_closedBall.mp (a.active 0))
  exact (sq_lt_sq₀ hT hR).mp (sub_pos.mp hpos)

end TDCSG.CriticalRadius.ProjectionHeight.ActiveFrameRay

end
