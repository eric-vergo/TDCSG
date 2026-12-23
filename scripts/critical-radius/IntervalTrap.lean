/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Three independent sevenfold steps and cancellation controls

Run `lake env lean scripts/critical-radius/IntervalTrap.lean`.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.IntervalTrap
open Set Metric Supercritical Physics.SpinMask Walls.MixedSpelling Polynomial

namespace IntervalTrapChecks

theorem escapes_of_independent {ι : Type*} [Finite ι] {d : ι → ℝ}
    (h : LinearIndependent ℚ d) : Escapes d := by
  classical
  let := Fintype.ofFinite ι
  have count (l : List ι) : ∑ i, (l.count i : ℚ) • d i = (l.map d).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, add_smul, ite_smul, one_smul, zero_smul,
        Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        List.map_cons, List.sum_cons, add_comm]
  intro l hl he
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil l hl
  exact (Nat.cast_ne_zero.mpr (List.count_pos_iff.mpr hi).ne')
    (Fintype.linearIndependent_iff.mp h (fun j ↦ l.count j) ((count l).trans he) i)

local notation "ζ" => root 7

private noncomputable def tr (k : ℕ) : ℝ := 2 * (ζ ^ k).re

private theorem trace_eq (k : ℕ) : (tr k : ℂ) = ζ ^ k + (ζ ^ k)⁻¹ := by
  rw [Complex.inv_eq_conj (by simp : ‖ζ ^ k‖ = 1), Complex.add_conj]
  rfl

private theorem trace_bounds (k : ℕ) : -2 ≤ tr k ∧ tr k ≤ 2 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm (ζ ^ k)).trans (by simp : ‖ζ ^ k‖ ≤ 1))
  unfold tr
  constructor <;> linarith [h.1, h.2]

noncomputable def steps : Fin 3 → ℝ := ![1, tr 1, tr 2 - 2]

theorem independent : LinearIndependent ℚ steps := by
  have hp : IsPrimitiveRoot ζ 7 := isPrimitiveRoot_factor (by decide)
  have hdeg : (minpoly ℚ ζ).natDegree = 6 := by
    rw [← cyclotomic_eq_minpoly_rat hp (by decide), natDegree_cyclotomic,
      Nat.totient_prime (by decide : Nat.Prime 7)]
  have hi : LinearIndependent ℚ (fun i : Fin 6 ↦ ζ ^ (i : ℕ)) := by
    rw [← hdeg]
    exact linearIndependent_pow ζ
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  rw [Fin.sum_univ_three] at hg
  change g 0 • (1 : ℝ) + g 1 • tr 1 + g 2 • (tr 2 - 2) = 0 at hg
  simp only [Rat.smul_def] at hg
  have h := congrArg Complex.ofReal hg
  push_cast at h
  rw [trace_eq, trace_eq, pow_one] at h
  let u : Fin 6 → ℚ := ![g 2, g 1, g 0 - 2 * g 2, g 1, g 2, 0]
  have hu : ∑ i : Fin 6, u i • ζ ^ (i : ℕ) = 0 := by
    simp [u, Fin.sum_univ_succ, Rat.smul_def]
    have hz := root_ne 7
    field_simp at h
    linear_combination h
  have hz := Fintype.linearIndependent_iff.mp hi u hu
  have h₂ : g 2 = 0 := hz 0
  have h₁ : g 1 = 0 := hz 1
  have h₀ : g 0 - 2 * g 2 = 0 := hz 2
  intro i
  fin_cases i
  · change g 0 = 0
    linarith
  · exact h₁
  · exact h₂

private theorem bounded {m n : ℕ} {v : ℂ} {w : Word} {d x : ℝ}
    (hv : ‖v‖ ≤ 8) (hw : w.length ≤ 24)
    (h : ∀ z, point m n w z = z + d • v) (hx : x ∈ Icc 0 7) (hy : x + d ∈ Icc 0 7) :
    Active m n 80 w (0 + x • v) := by
  have norm (t : ℝ) (ht : t ∈ Icc 0 7) : ‖t • v‖ ≤ 56 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.1, ht.2]
  apply active_of_cost
  rw [h, zero_add, ← add_smul]
  have hlen : (w.length : ℝ) ≤ 24 := by exact_mod_cast hw
  linarith [norm x hx, norm _ hy]

private theorem nonzero (m n : ℕ) (hm : 3 < m) (hn : 3 < n) : chord m n 3 3 ≠ 0 := by
  have h₁ (k : ℕ) (hk : 3 < k) : root k ^ (3 : ℤ) ≠ 1 := by
    have hp : IsPrimitiveRoot (root k) k := isPrimitiveRoot_factor (by omega)
    change root k ^ ((3 : ℕ) : ℤ) ≠ 1
    rw [zpow_natCast, Ne, hp.pow_eq_one_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hk
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (h₁ m hm).symm))
    (sub_ne_zero.mpr (h₁ n hn).symm)

private theorem trace_word (n k : ℕ) : ∃ w : Word, w.length ≤ 12 ∧
    ∀ z, point 7 n w z = z + tr k • chord 7 n 3 3 := by
  obtain ⟨u, hu, _, he⟩ := move_rotated 7 n 3 3 k
  obtain ⟨w, hw, _, hf⟩ := move_rotated 7 n 3 3 (- (k : ℤ))
  refine ⟨u ++ w, by rw [List.length_append]; omega, fun z ↦ ?_⟩
  rw [point_append, he, hf, Complex.real_smul, trace_eq, zpow_neg, zpow_natCast]
  ring

private theorem words (n : ℕ) : ∃ w : Fin 3 → Word, (∀ i, (w i).length ≤ 24) ∧
    ∀ i z, point 7 n (w i) z = z + steps i • chord 7 n 3 3 := by
  obtain ⟨u, hu, _, he⟩ := move_chord 7 n 3 3
  obtain ⟨p, hp, _, hf⟩ := (move_chord 7 n 3 3).neg
  obtain ⟨q, hq, hg⟩ := trace_word n 1
  obtain ⟨s, hs, hh⟩ := trace_word n 2
  refine ⟨![u, q, s ++ p ++ p], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> omega
  · intro i z
    fin_cases i <;> simp [steps, he, hf, hg, hh, sub_smul, two_smul]
    abel

/-- The first and last branches identify inputs in their disjoint interiors. -/
theorem overlap : ∃ x y : ℝ, x ∈ Ioo 0 4 ∧ y ∈ Ioo 5 7 ∧ x + steps 0 = y + steps 2 := by
  have hne : tr 2 - 2 ≠ 0 := independent.ne_zero 2
  obtain ⟨hl, hu⟩ := trace_bounds 2
  have ht : tr 2 < 2 := hu.lt_of_ne (sub_ne_zero.mp hne)
  obtain ⟨y, hy, hy'⟩ := exists_between (show (5 : ℝ) < min 7 (7 - tr 2) by
    rw [lt_min_iff]; constructor <;> linarith)
  rw [lt_min_iff] at hy'
  refine ⟨y + tr 2 - 3, y, ⟨by linarith, by linarith [hy'.2]⟩, ⟨hy, hy'.1⟩, ?_⟩
  change _ + 1 = y + (tr 2 - 2)
  ring

/-- Both equal and unequal orders admit this three-step example. The large
radius allows a uniform elementary bound for all intermediate disk tests. -/
theorem three_steps {n : ℕ} (hn : 3 < n) :
    ∃ w : Fin 3 → Word, Certificate 7 n 80 0 (chord 7 n 3 3) 7 ![0, 4, 5] ![4, 5, 7] steps w := by
  obtain ⟨w, hw, he⟩ := words n
  let a : Fin 3 → ℝ := ![0, 4, 5]
  let b : Fin 3 → ℝ := ![4, 5, 7]
  have cell (i) : 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 7 := by
    fin_cases i <;> norm_num [a, b]
  have land (i) : 0 ≤ a i + steps i ∧ b i + steps i ≤ 7 := by
    obtain ⟨h₁, h₂⟩ := trace_bounds 1
    obtain ⟨h₃, h₄⟩ := trace_bounds 2
    fin_cases i <;> norm_num [a, b, steps] <;> constructor <;> linarith
  have ends (i) (x : ℝ) (hx : x ∈ Icc (a i) (b i)) :
      Active 7 n 80 (w i) (0 + x • chord 7 n 3 3) := by
    refine bounded (norm_chord _ _ _ _) (hw i) (he i)
      ⟨(cell i).1.trans hx.1, hx.2.trans (cell i).2.2⟩ ?_
    exact ⟨(land i).1.trans (add_le_add_left hx.1 _),
      (add_le_add_left hx.2 _).trans (land i).2⟩
  refine ⟨w, by norm_num, nonzero _ _ (by decide) hn, cell, ?_, land, he,
    fun i ↦ ends i _ ⟨le_rfl, (cell i).2.1⟩, fun i ↦ ends i _ ⟨(cell i).2.1, le_rfl⟩⟩
  intro x hx
  rcases le_total x 4 with h | h
  · exact ⟨0, hx.1, h⟩
  rcases le_total x 5 with k | k
  · exact ⟨1, h, k⟩
  · exact ⟨2, k, hx.2⟩

theorem mixed_seam : (orbit 7 5 80 80 ((4 : ℝ) • chord 7 5 3 3)).Infinite := by
  obtain ⟨_, H⟩ := three_steps (by decide : 3 < 5)
  simpa using H.infinite_orbit (by decide) (escapes_of_independent independent)
    (show (4 : ℝ) ∈ Icc 0 7 by constructor <;> norm_num)

private theorem norm_bound {r : ℝ} {u : Word} {p : ℂ}
    (hu : u ≠ []) (hv : Active 7 7 r u p) : ‖p‖ ≤ r + 1 := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons block u ih =>
    obtain ⟨b, k⟩ := block
    by_cases h : u = []
    · subst u
      exact (norm_le_dist_center p b).trans (add_le_add hv.2 le_rfl)
    · exact ih h hv.1

/-- The first step alone is too large, independent of spelling, base and cuts. -/
theorem exclusion {r L : ℝ} {c : ℂ} {a b : Fin 3 → ℝ} {w : Fin 3 → Word}
    (H : Certificate 7 7 r c (chord 7 7 3 3) L a b steps w) :
    2.61 < r ∧ criticalRadius 7 < r := by
  have hl : 1.9 < ‖1 - ζ ^ 3‖ := by
    have h := Seven.one_point_nine_lt_norm_one_sub_zeta_cube
    rw [← FoldedWalk.conj_factor_a, ← map_pow, ← map_one (starRingEnd ℂ),
      ← map_sub, Complex.norm_conj] at h
    exact h
  have hd : 7.22 < ‖chord 7 7 3 3‖ := by
    have hz : ζ ^ (3 : ℤ) = ζ ^ (3 : ℕ) := by norm_num
    rw [chord, hz, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    nlinarith
  have hw : w 0 ≠ [] := by
    intro he
    have h := H.shift 0 0
    rw [he, point, zero_add, show steps 0 = 1 from rfl, one_smul] at h
    exact H.ne h.symm
  have hu : undo (w 0) ≠ [] := by simpa [undo] using hw
  have start := norm_bound hw (H.left 0)
  have finish := norm_bound hu (H.left 0).reverse
  rw [H.shift, show steps 0 = 1 from rfl, one_smul] at finish
  have hb := norm_sub_le (c + a 0 • chord 7 7 3 3 + chord 7 7 3 3) (c + a 0 • chord 7 7 3 3)
  rw [add_sub_cancel_left] at hb
  have hr : 2.61 < r := by linarith
  exact ⟨hr, by linarith [RotationCentres.seven_upper]⟩

theorem seven_minimum :
    ∃ (w : Fin 3 → Word) (R : ℝ), 2.61 < R ∧ R ≤ 80 ∧ criticalRadius 7 < R ∧
      IsAlgebraic ℚ R ∧ (∃ p T l u, Certificate 7 7 R p (chord 7 7 3 3) T l u steps w) ∧
      ∀ s p T l u, Certificate 7 7 s p (chord 7 7 3 3) T l u steps w → R ≤ s := by
  obtain ⟨w, H⟩ := three_steps (by decide : 3 < 7)
  obtain ⟨R, halg, ⟨p, T, l, u, G⟩, hmin⟩ :=
    H.minimum (by decide) (escapes_of_independent independent)
  exact ⟨w, R, (exclusion G).1, hmin _ _ _ _ _ H, (exclusion G).2, halg, ⟨p, T, l, u, G⟩, hmin⟩

/-- Nonzero steps alone permit a genuine two-cycle on the interiors. -/
theorem two_cycle : ∃ (d : Bool → ℝ) (w : Bool → Word) (v : ℂ),
    (∀ i, d i ≠ 0) ∧ ¬ Escapes d ∧ Certificate 7 5 80 0 v 2
      (fun i ↦ if i then 1 else 0) (fun i ↦ if i then 2 else 1) d w ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, x + d false ∈ Ioo 1 2 ∧ x + d false + d true = x := by
  obtain ⟨u, hu, _, he⟩ := move_chord 7 5 3 3
  obtain ⟨p, hp, _, hf⟩ := (move_chord 7 5 3 3).neg
  let d : Bool → ℝ := fun i ↦ if i then -1 else 1
  let w := fun i : Bool ↦ if i then p else u
  have hw (i) : (w i).length ≤ 24 := by cases i <;> simp [w] <;> omega
  have act (i z) : point 7 5 (w i) z = z + d i • chord 7 5 3 3 := by
    cases i <;> simp [w, d, he, hf]
  refine ⟨d, w, chord 7 5 3 3, by intro i; cases i <;> simp [d],
    fun h ↦ h [false, true] (by simp) (by simp [d]), ?_, ?_⟩
  · refine ⟨by norm_num, nonzero _ _ (by decide) (by decide), ?_, ?_, ?_, act, ?_, ?_⟩
    · intro i
      cases i <;> norm_num
    · intro x hx
      rcases le_total x 1 with h | h
      · exact ⟨false, hx.1, h⟩
      · exact ⟨true, h, hx.2⟩
    · intro i
      cases i <;> norm_num [d]
    · intro i
      apply bounded (norm_chord _ _ _ _) (hw i) (act i) <;> cases i <;> norm_num [d]
    · intro i
      apply bounded (norm_chord _ _ _ _) (hw i) (act i) <;> cases i <;> norm_num [d]
  · intro x hx
    simp only [d, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩

/-- Coverage without escape can even coexist with finite full disk orbits. -/
theorem stationary (x : ℝ) : Certificate 3 5 1 0 1 1 (fun _ : Unit ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ 0) (fun _ ↦ []) ∧ (orbit 3 5 1 1 (0 + x • (1 : ℂ))).Finite := by
  exact ⟨⟨by norm_num, one_ne_zero, by simp, fun t ht ↦ ⟨(), ht⟩, by simp,
    by simp [point], by simp [Active], by simp [Active]⟩, finite_orbit_of_le_one _ _ le_rfl le_rfl _⟩

#print axioms escapes_of_positive
#print axioms mem_orbit_of_active
#print axioms Certificate.active
#print axioms Escapes.injective
#print axioms Certificate.infinite_orbit
#print axioms Certificate.isAlgebraic_displacement
#print axioms Certificate.eventually_descent
#print axioms Certificate.isAlgebraic_firstRadius
#print axioms Certificate.cancellation_seven
#print axioms Certificate.minimum
#print axioms escapes_of_independent
#print axioms independent
#print axioms overlap
#print axioms three_steps
#print axioms mixed_seam
#print axioms exclusion
#print axioms seven_minimum
#print axioms two_cycle
#print axioms stationary

end IntervalTrapChecks
