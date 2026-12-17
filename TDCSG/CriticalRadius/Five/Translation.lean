/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Five.Confinement

/-!
# Translations of signed words

The letter test uses the actual current point. Once the active letters are selected, evaluate
their composite as an affine map on arbitrary inputs. The same pair of integer polynomials
gives its coefficients at `ζ` and those of its conjugate at `ζ²`. Both maps share the integer
label of a reachable centre.

The bounds on gaps between good levels, orbit sizes and translation norms in
`exists_fib_bounds` use one Fibonacci number. The supremum over all seeds and words satisfies
the explicit estimate `conjugateSup_bounds` and the left-sided rate `conjugateSup_isBigO`.
-/

@[expose] public section

open scoped goldenRatio
open Polynomial

namespace TDCSG.Five

/-- Keep exactly the active letters, testing the current input before each actual permutation. -/
noncomputable def selected (r : ℝ) : List Letter → ℂ → List Letter
  | [], _ => []
  | l :: w, z =>
    let rest := selected r w (l.perm 5 r z)
    if dist z l.center ≤ r then l :: rest else rest

/-- Apply the selected rotations after the substitution ζ ↦ ζ².
The centres ±1 are rational and the signed factors ζ or ζ⁻¹ are squared. -/
noncomputable def conjugateAction (v : List Letter) (u : ℂ) : ℂ :=
  v.foldl (fun y l ↦ l.center + (l.factor 5) ^ 2 * (y - l.center)) u

open Label

/-- One signed letter has a rational centre and factor `ζ⁴` or `ζ`. -/
private theorem letter_data (l : Letter) :
    ∃ (c : ℤ) (d : ℕ), l.center = c ∧ l.factor 5 = zeta ^ d := by
  cases l
  · exact ⟨-1, 4, by simp [Letter.center, leftCenter], by
      simp [Letter.factor, exp_rotationAngle_five]⟩
  · exact ⟨-1, 1, by simp [Letter.center, leftCenter], by simp [Letter.factor, zeta]⟩
  · exact ⟨1, 4, by simp [Letter.center, rightCenter], by
      simp [Letter.factor, exp_rotationAngle_five]⟩
  · exact ⟨1, 1, by simp [Letter.center, rightCenter], by simp [Letter.factor, zeta]⟩

/-- The coefficients of the global word and the conjugate action are evaluations of the
same two integer polynomials at `ζ` and `ζ²`, respectively. -/
theorem exists_polynomial_coefficients (v : List Letter) :
    ∃ A B : Polynomial ℤ,
      (∀ u : ℂ, globalWord 5 v u = A.eval₂ (Int.castRingHom ℂ) zeta * u +
        B.eval₂ (Int.castRingHom ℂ) zeta) ∧
      (∀ u : ℂ, conjugateAction v u = A.eval₂ (Int.castRingHom ℂ) (zeta ^ 2) * u +
        B.eval₂ (Int.castRingHom ℂ) (zeta ^ 2)) := by
  induction v with
  | nil => exact ⟨1, 0, by simp [globalWord], by simp [conjugateAction]⟩
  | cons l v ih =>
    obtain ⟨A, B, ha, hb⟩ := ih
    obtain ⟨c, d, hc, hd⟩ := letter_data l
    refine ⟨A * X ^ d, A * (C c - X ^ d * C c) + B, fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [globalWord, ha, Letter.glob, hc, hd]
      simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_sub,
        Int.coe_castRingHom]
      ring
    · change conjugateAction v (l.center + l.factor 5 ^ 2 * (u - l.center)) = _
      rw [hb, hc, hd]
      simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_sub,
        Int.coe_castRingHom]
      ring

/-- The signed letter acts trivially outside its closed disk. -/
private theorem inactive {r : ℝ} {y : ℂ} (l : Letter) (h : ¬dist y l.center ≤ r) :
    l.perm 5 r y = y := by
  cases l
  · exact diskRotation_of_notMem h
  · exact permA_symm_of_notMem h
  · exact diskRotation_of_notMem h
  · exact permB_symm_of_notMem h

/-- At the tested input, the selected global map agrees with the actual word action. -/
theorem globalWord_selected (r : ℝ) (w : List Letter) (z : ℂ) :
    globalWord 5 (selected r w z) z = applyWord 5 r w z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    rw [selected, applyWord, ← ih]
    split
    · next h => rw [globalWord, ← Letter.perm_apply_of_mem h]
    · next h => rw [inactive l h]

/-- The projection with the substitution `ζ ↦ ζ²`. -/
private noncomputable def second : Label →+ ℂ where
  toFun n := ∑ a, (n a : ℂ) * dir a ^ 2
  map_zero' := by simp
  map_add' n m := by simp [add_mul, Finset.sum_add_distrib]

/-- The conjugate projection sends a basis vector to the squared direction. -/
private theorem second_basis (j : Fin 5) : second (basis j) = dir j ^ 2 := by
  simp [second, basis, Pi.single_apply]

/-- Inverse letters update the direction in the opposite sense to forward letters. -/
private theorem next_dir (l : Letter) (j : Fin 5) :
    ∃ k : Fin 5, dir k * l.factor 5 = dir j := by
  have h : dir (j - 1) * zeta = dir j := by
    rw [mul_comm, ← dir_add_one, sub_add_cancel]
  cases l
  · exact ⟨j + 1, by simpa [Letter.factor, exp_rotationAngle_five] using
      dir_add_one_mul_zeta_pow_four j⟩
  · exact ⟨j - 1, by simpa [Letter.factor, zeta] using h⟩
  · exact ⟨j + 1, by simpa [Letter.factor, exp_rotationAngle_five] using
      dir_add_one_mul_zeta_pow_four j⟩
  · exact ⟨j - 1, by simpa [Letter.factor, zeta] using h⟩

/-- A pair of affine maps in a common frame. At least one centre is reachable, and
each centre that passes its own gate is reachable. -/
private def Paired (r : ℝ) (z : ℂ) (f g : ℂ → ℂ) : Prop :=
  let x := (z + 1) / 2
  ∃ (n : Label) (j : Fin 5), weight n = 0 ∧
    (∀ u, u + 1 - 2 * proj n = dir j * (f u + 1)) ∧
    (∀ u, u + 1 - 2 * second n = dir j ^ 2 * (g u + 1)) ∧
    (InWindow r x n → CenterReach r x n) ∧
    (InWindow r x (n + basis j) → CenterReach r x (n + basis j)) ∧
    (CenterReach r x n ∨ CenterReach r x (n + basis j))

variable {r : ℝ} {z : ℂ} {f g : ℂ → ℂ}

/-- An active letter preserves both frame equations. At the right centre, update the left
label by subtracting the new direction from the fixed right label. -/
private theorem Paired.step (h : Paired r z f g) (l : Letter) (hl : dist (f z) l.center ≤ r) :
    Paired r z (fun u ↦ l.glob 5 (f u))
      (fun u ↦ l.center + l.factor 5 ^ 2 * (g u - l.center)) := by
  obtain ⟨n, j, hn, hf, hg, hL, hR, -⟩ := h
  obtain ⟨k, hk⟩ := next_dir l j
  have hk' : dir k ^ 2 * l.factor 5 ^ 2 = dir j ^ 2 := by rw [← mul_pow, hk]
  have htest : 2 * ((z + 1) / 2 - proj n) = dir j * (f z + 1) := by
    linear_combination hf z
  rcases (show l.center = leftCenter ∨ l.center = rightCenter by
    cases l <;> simp [Letter.center]) with he | he
  · rw [he] at hl
    have hw := inWindow_of_two_mul_sub_proj (r := r) (p := leftCenter)
      (by simpa [leftCenter] using htest) hl
    refine ⟨n, k, hn, fun u ↦ ?_, fun u ↦ ?_, hL, fun hright ↦ (hL hw).of_adj ?_, .inl (hL hw)⟩
    · simp only [Letter.glob, he, leftCenter]
      linear_combination hf u - (f u + 1) * hk
    · rw [he, leftCenter]
      linear_combination hg u - (g u + 1) * hk'
    · exact CenterEdge.adj ⟨hn, ⟨k, rfl⟩, hw, hright⟩
  · rw [he] at hl
    have hw := inWindow_of_two_mul_sub_proj (r := r) (p := rightCenter)
      (two_mul_sub_proj_add_basis htest) hl
    have hm : n + basis j - basis k + basis k = n + basis j := sub_add_cancel _ _
    have hwt : weight (n + basis j - basis k) = 0 := by simp [hn]
    refine ⟨n + basis j - basis k, k, hwt, fun u ↦ ?_, fun u ↦ ?_, fun hleft ↦ (hR hw).of_adj ?_,
      by rwa [hm], .inr (by rw [hm]; exact hR hw)⟩
    · simp only [Letter.glob, he, rightCenter, map_sub, map_add, proj_basis, proj_basis]
      linear_combination hf u - (f u - 1) * hk
    · rw [he, rightCenter, map_sub, map_add, second_basis, second_basis]
      linear_combination hg u - (g u - 1) * hk'
    · exact (CenterEdge.adj ⟨hwt, ⟨k, hm.symm⟩, hleft, hm ▸ hw⟩).symm

/-- Extend a common frame by exactly the letters selected by the orbit of its tested input. -/
private theorem Paired.run (h : Paired r z f g) (w : List Letter) :
    Paired r z (fun u ↦ globalWord 5 (selected r w (f z)) (f u))
      (fun u ↦ conjugateAction (selected r w (f z)) (g u)) := by
  induction w generalizing f g with
  | nil => exact h
  | cons l w ih =>
    by_cases hl : dist (f z) l.center ≤ r
    · simp only [selected, hl, ite_true, globalWord, conjugateAction, List.foldl_cons,
        Letter.perm_apply_of_mem (show f z ∈ Metric.closedBall l.center r from hl)]
      exact ih (h.step l hl)
    · simp only [selected, hl, ite_false, inactive l hl]
      exact ih h

/-- The two selected maps use the very same reachable centre and direction. -/
private theorem common_center (r : ℝ) (z : ℂ) (w : List Letter) :
    let v := selected r w z
    ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ (j : Fin 5) (n : Label),
      CenterReach r ((z + 1) / 2) n ∧
      (∀ u : ℂ, globalWord 5 v u = c + (u + 1 - 2 * proj n) / dir j) ∧
      (∀ u : ℂ, conjugateAction v u = c + (u + 1 - 2 * second n) / dir j ^ 2) := by
  have h : Paired r z id id := by
    refine ⟨0, 0, map_zero _, by simp, by simp, fun _ ↦ ⟨0, .inl rfl, .rfl⟩, fun _ ↦ ?_,
      .inl ⟨0, .inl rfl, .rfl⟩⟩
    rw [zero_add]
    exact ⟨_, .inr rfl, .rfl⟩
  obtain ⟨n, j, -, hf, hg, -, -, hn⟩ := h.run w
  simp only [id_eq] at hf hg
  have hd := dir_ne_zero j
  rcases hn with hn | hn
  · refine ⟨leftCenter, .inl rfl, j, n, hn, fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [leftCenter, hf, mul_div_cancel_left₀ _ hd]; ring
    · rw [leftCenter, hg, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd)]; ring
  · refine ⟨rightCenter, .inr rfl, j, n + basis j, hn, fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [rightCenter, map_add, proj_basis, ← sub_eq_iff_eq_add', eq_div_iff hd]
      linear_combination -hf u
    · rw [rightCenter, map_add, second_basis, ← sub_eq_iff_eq_add', eq_div_iff (pow_ne_zero 2 hd)]
      linear_combination -hg u

/-- A conjugate projection has norm at most the sum of the five coordinate bounds. -/
private theorem norm_second_le {n : Label} {N : ℕ} (hn : ∀ a, |n a| ≤ (N : ℤ) + 3) :
    ‖second n‖ ≤ 5 * ((N : ℝ) + 3) := by
  have h (a : Fin 5) : ‖(n a : ℂ) * dir a ^ 2‖ ≤ (N : ℝ) + 3 := by
    rw [norm_mul, norm_pow, norm_dir, one_pow, mul_one, Complex.norm_intCast]
    exact_mod_cast hn a
  change ‖∑ a, (n a : ℂ) * dir a ^ 2‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun a _ ↦ h a)).trans_eq ?_)
  simp [mul_add]

/-- The conjugate translation norms for all seeds and signed words. Each word selects its
active letters at the seed, then evaluates the conjugate of that affine map at zero. -/
noncomputable def conjugateNorms (r : ℝ) : Set ℝ :=
  Set.range fun p : ℂ × List Letter ↦ ‖conjugateAction (selected r p.2 p.1) 0‖

/-- The real supremum of the conjugate translation norms. Its least upper bound property
is established for nonnegative radii below the threshold. -/
noncomputable def conjugateSup (r : ℝ) : ℝ := sSup (conjugateNorms r)

/-- The empty word contributes the norm zero at every radius. -/
theorem zero_mem_conjugateNorms (r : ℝ) : 0 ∈ conjugateNorms r :=
  ⟨(0, []), norm_zero⟩

/-- A common bound on all reachable coordinates controls each signed word at every seed. -/
private theorem signed_of_box {N : ℕ}
    (hbox : ∀ (x : ℂ) (n : Label), CenterReach r x n → ∀ a, |n a| ≤ (N : ℤ) + 3)
    (z : ℂ) (w : List Letter) :
    let v := selected r w z
    globalWord 5 v z = applyWord 5 r w z ∧
    (∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ (j : Fin 5) (n : Label),
      CenterReach r ((z + 1) / 2) n ∧ (∀ a, |n a| ≤ (N : ℤ) + 3) ∧
      (∀ u : ℂ, globalWord 5 v u = c + (u + 1 - 2 * Label.proj n) / dir j) ∧
      (∀ u : ℂ, conjugateAction v u =
        c + (u + 1 - 2 * ∑ a, (n a : ℂ) * dir a ^ 2) / dir j ^ 2)) ∧
    ‖conjugateAction v 0‖ ≤ 10 * (N : ℝ) + 32 := by
  obtain ⟨c, hcent, j, n, hn, hf, hg⟩ := common_center r z w
  have hcoord := hbox _ n hn
  refine ⟨globalWord_selected r w z, ⟨c, hcent, j, n, hn, hcoord, hf, hg⟩, ?_⟩
  have hnorm : ‖c‖ = 1 := by
    rcases hcent with h | h
    · rw [h, leftCenter, norm_neg, norm_one]
    · rw [Set.mem_singleton_iff.mp h, rightCenter, norm_one]
  rw [hg, zero_add]
  refine (norm_add_le _ _).trans ?_
  rw [hnorm, norm_div, norm_pow, norm_dir, one_pow, div_one]
  have hsub := norm_sub_le (1 : ℂ) (2 * second n)
  rw [norm_one, norm_mul, Complex.norm_ofNat] at hsub
  linarith [norm_second_le hcoord]

/-- One Fibonacci number `N` gives gaps at most `N`, absolute coordinates at most `N + 3`,
orbit sizes at most `1 + 10 (2N + 7)⁵` and a least upper bound at most `10N + 32` for the
conjugate translation norms of all seeds and signed words. -/
theorem exists_fib_bounds (hr : 0 ≤ r) (hc : r < √(3 + φ)) :
    ∃ k : ℕ, 3 ≤ k ∧ 0 < Nat.fib k ∧
      (Nat.fib k : ℝ) ≤ 16 * √5 / (3 + φ - r ^ 2) ∧
      (∀ (x : ℂ) (j : Fin 5) (z : ℤ), ∃ i : ℕ, i < Nat.fib k ∧ IsGoodLevel r x j (z + i)) ∧
      (∀ (x : ℂ) (n : Label), CenterReach r x n → ∀ j, |n j| ≤ (Nat.fib k : ℤ) + 3) ∧
      (∀ z : ℂ, (TDCSG.orbit 5 5 r r z).encard ≤
        ↑(1 + 10 * (2 * Nat.fib k + 7) ^ 5 : ℕ)) ∧
      IsLUB (conjugateNorms r) (conjugateSup r) ∧
      conjugateSup r ≤ 10 * (Nat.fib k : ℝ) + 32 ∧
      ∀ (z : ℂ) (w : List Letter),
        let v := selected r w z
        globalWord 5 v z = applyWord 5 r w z ∧
        (∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ (j : Fin 5) (n : Label),
          CenterReach r ((z + 1) / 2) n ∧ (∀ a, |n a| ≤ (Nat.fib k : ℤ) + 3) ∧
          (∀ u : ℂ, globalWord 5 v u = c + (u + 1 - 2 * Label.proj n) / dir j) ∧
          (∀ u : ℂ, conjugateAction v u =
            c + (u + 1 - 2 * ∑ a, (n a : ℂ) * dir a ^ 2) / dir j ^ 2)) ∧
        ‖conjugateAction v 0‖ ≤ 10 * (Nat.fib k : ℝ) + 32 := by
  obtain ⟨k, hk, hp, hsize, hblocks, hbox, horbit⟩ := exists_fib_encard_orbit_le hr hc
  have hub : 10 * (Nat.fib k : ℝ) + 32 ∈ upperBounds (conjugateNorms r) := by
    rintro _ ⟨⟨z, w⟩, rfl⟩
    exact (signed_of_box hbox z w).2.2
  have hlub := isLUB_csSup ⟨0, zero_mem_conjugateNorms r⟩ ⟨_, hub⟩
  exact ⟨k, hk, hp, hsize, hblocks, hbox, horbit, hlub, hlub.2 hub, signed_of_box hbox⟩

/-- For all seeds and signed words, including inverse letters, the selected affine map and
its conjugate have a common reachable label bounded coordinatewise by `Fₖ + 3`. The conjugate
translation has norm at most `10 Fₖ + 32`, where `Fₖ ≤ 16√5 / (3 + φ - r²)`. -/
theorem exists_fib_norm_conjugate_le (hr : 0 ≤ r) (hc : r < √(3 + φ)) :
    ∃ k : ℕ, 3 ≤ k ∧ 0 < Nat.fib k ∧
      (Nat.fib k : ℝ) ≤ 16 * √5 / (3 + φ - r ^ 2) ∧
      ∀ (z : ℂ) (w : List Letter),
        let v := selected r w z
        globalWord 5 v z = applyWord 5 r w z ∧
        (∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ (j : Fin 5) (n : Label),
          CenterReach r ((z + 1) / 2) n ∧ (∀ a, |n a| ≤ (Nat.fib k : ℤ) + 3) ∧
          (∀ u : ℂ, globalWord 5 v u = c + (u + 1 - 2 * Label.proj n) / dir j) ∧
          (∀ u : ℂ, conjugateAction v u =
            c + (u + 1 - 2 * ∑ a, (n a : ℂ) * dir a ^ 2) / dir j ^ 2)) ∧
        ‖conjugateAction v 0‖ ≤ 10 * (Nat.fib k : ℝ) + 32 := by
  obtain ⟨k, hk, hp, hsize, -, -, -, -, -, h⟩ := exists_fib_bounds hr hc
  exact ⟨k, hk, hp, hsize, h⟩

/-- The supremum is nonnegative and grows at most inversely with the squared-radius gap. -/
theorem conjugateSup_bounds (hr : 0 ≤ r) (hc : r < √(3 + φ)) :
    0 ≤ conjugateSup r ∧
      conjugateSup r ≤ (160 * √5 + 32 * (3 + φ)) / (3 + φ - r ^ 2) := by
  obtain ⟨k, -, -, hsize, -, -, -, hlub, hsup, -⟩ := exists_fib_bounds hr hc
  have hδ := sub_pos.mpr ((Real.lt_sqrt hr).mp hc)
  refine ⟨hlub.1 (zero_mem_conjugateNorms r), hsup.trans ((le_div_iff₀ hδ).mpr ?_)⟩
  rw [le_div_iff₀ hδ] at hsize
  linarith [sq_nonneg r]

open scoped Topology

/-- The supremum is big-O of the reciprocal squared-radius gap as the radius approaches
the fivefold threshold from below. -/
theorem conjugateSup_isBigO :
    conjugateSup =O[𝓝[<] (√(3 + φ))] (fun r : ℝ ↦ 1 / (3 + φ - r ^ 2)) := by
  refine Asymptotics.IsBigO.of_bound (160 * √5 + 32 * (3 + φ)) ?_
  have hR : 0 < √(3 + φ) := Real.sqrt_pos.mpr (by linarith [Real.one_lt_goldenRatio])
  filter_upwards [Ico_mem_nhdsLT hR] with r hr
  obtain ⟨h₀, h⟩ := conjugateSup_bounds hr.1 hr.2
  have hδ := sub_pos.mpr ((Real.lt_sqrt hr.1).mp hr.2)
  rw [Real.norm_eq_abs, abs_of_nonneg h₀, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hδ), ← mul_div_assoc, mul_one]
  exact h

end TDCSG.Five

end
