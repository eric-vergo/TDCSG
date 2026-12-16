/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.DiskUnion
public import Mathlib.LinearAlgebra.Span.Basic
import TDCSG.CriticalRadius.QuarticTracksRound
import TDCSG.Supercritical.Translations
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.CriticalRadius.Nonempty
import Mathlib.Algebra.Order.Round

/-! # A two-dimensional grid inside the orbit of zero -/

@[expose] public noncomputable section

open Complex Submodule
open scoped Real

namespace TDCSG.Tiling.PhysicalSupport

variable {m n c a : ℕ} {r : ℝ}

/-- A bounded orbit distinguishes its points by reflected membership tests. -/
theorem separates {O : Set ℂ} {R : ℝ} (hb : ∀ z ∈ O, ‖z‖ ≤ R) (h₀ : 0 ∈ O)
    {u v : ℂ} (hu : u ∈ O) (hne : u ≠ v) :
    ∃ z ∈ O, ¬ (u - z ∈ O ↔ v - z ∈ O) := by
  by_contra! h
  have step (k : ℕ) : k • (v - u) ∈ O ∧ u - k • (v - u) ∈ O := by
    induction k with
    | zero => simpa using And.intro h₀ hu
    | succ k ih =>
      have he : (k + 1) • (v - u) = v - (u - k • (v - u)) := by rw [succ_nsmul]; abel
      rw [he]
      have hm := (h _ ih.2).mp (by simpa using ih.1)
      exact ⟨hm, (h _ hm).mpr (by simpa using ih.2)⟩
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / ‖v - u‖)
  have hk' := hb _ (step k).1
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (by positivity)] at hk'
  exact (not_le.mpr ((div_lt_iff₀ hp).mp hk)) hk'

/-- Outer bound for the physical orbit. -/
theorem norm_le (hr : 1 ≤ r) {z : ℂ} (hz : z ∈ orbit m n r r 0) : ‖z‖ ≤ 1 + r := by
  obtain ⟨g, hg, rfl⟩ := hz
  have h : (0 : ℂ) ∈ diskUnion r r :=
    Or.inr (by simpa [rightDisk, Metric.mem_closedBall, rightCenter] using hr)
  simpa only [max_self] using norm_le_of_mem_diskUnion (apply_mem_diskUnion hg h)

private theorem root_im (hk : 3 ≤ m) : (exp (-(2 * π * I / m))).im ≠ 0 := by
  have h : (2 : ℝ) < m := by exact_mod_cast show 2 < m by omega
  rw [show -(2 * π * I / (m : ℂ)) = ↑(-(2 * π / (m : ℝ))) * I by push_cast; ring,
    exp_ofReal_mul_I_im, Real.sin_neg]
  exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ (by linarith : (0 : ℝ) < m)).mpr
      (by nlinarith [Real.pi_pos]))).ne'

private theorem coordinates {v w : ℂ} (hv : v ≠ 0) (hw : w.im ≠ 0) :
    Function.Bijective (fun p : ℝ × ℝ ↦ p.1 • v + p.2 • (w * v)) := by
  have he (p : ℝ × ℝ) : p.1 • v + p.2 • (w * v) = (↑p.1 + ↑p.2 * w) * v := by
    rw [real_smul, real_smul, add_mul, mul_assoc]
  constructor
  · intro p q h
    dsimp only at h
    rw [he, he, mul_left_inj' hv] at h
    have hi := congrArg im h
    have hr := congrArg re h
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, zero_add,
      add_zero, sub_zero] at hi hr
    have h₂ := mul_right_cancel₀ hw hi
    exact Prod.ext (by rw [h₂] at hr; exact add_right_cancel hr) h₂
  · intro z
    let b := (z / v).im / w.im
    refine ⟨((z / v).re - b * w.re, b), ?_⟩
    dsimp only
    rw [he ((z / v).re - b * w.re, b), ← eq_div_iff hv]
    apply Complex.ext <;> simp [b, hw]

private theorem round_point {v w : ℂ} (hv : ‖v‖ ≤ 8) (hw : ‖w‖ ≤ 8)
    (hs : Function.Surjective (fun p : ℝ × ℝ ↦ p.1 • v + p.2 • w)) (z : ℂ) :
    ∃ y ∈ span ℤ ({v, w} : Set ℂ), ‖z - y‖ ≤ 8 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hs z
  have hb (t : ℝ) (x : ℂ) (hx : ‖x‖ ≤ 8) : ‖t • x - round t • x‖ ≤ 4 := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_sub_round t) hx (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨_, mem_span_pair.mpr ⟨round a, round b, rfl⟩, ?_⟩
  dsimp only
  rw [add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (hb a v hv) (hb b w hw)).trans (by norm_num))

private theorem copies {v w : ℂ} (hv : ‖v‖ ≤ 8) (hw : ‖w‖ ≤ 8)
    (hi : Function.Injective (fun p : ℝ × ℝ ↦ p.1 • v + p.2 • w)) (hc : c ≤ (a + 1) ^ 2) :
    ∃ d : Fin c → ℂ, Function.Injective d ∧
      ∀ i, d i ∈ span ℤ ({v, w} : Set ℂ) ∧ ‖d i‖ ≤ 16 * a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin c) ≤ Fintype.card (Fin (a + 1) × Fin (a + 1)) by
      simpa [sq] using hc)
  let f (i : Fin (a + 1)) := (i.val : ℝ)
  have hf : Function.Injective f := fun i j h ↦ Fin.ext (Nat.cast_injective h)
  have hb (i : Fin (a + 1)) (x : ℂ) (hx : ‖x‖ ≤ 8) : ‖f i • x‖ ≤ a * 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by unfold f; positivity)]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hx (norm_nonneg _)
      (by positivity)
  refine ⟨fun i ↦ f (e i).1 • v + f (e i).2 • w, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · intro i j h
    have he := hi (a₁ := (f (e i).1, f (e i).2)) (a₂ := (f (e j).1, f (e j).2)) h
    exact e.injective (Prod.ext (hf (congrArg Prod.fst he)) (hf (congrArg Prod.snd he)))
  · apply mem_span_pair.mpr
    exact ⟨(e i).1.val, (e i).2.val, by simp [f]⟩
  · exact (norm_add_le ..).trans ((add_le_add (hb _ v hv) (hb _ w hw)).trans (by linarith))

private theorem inner_span {S : Finset ℂ} {b : ℝ}
    (hs : ∀ u ∈ S, ∀ t : ℂ, ‖t‖ + 20 ≤ r → t + u ∈ orbit m n r r t)
    (hsum : (∑ u ∈ S, ‖u‖) + 20 ≤ b) (z : ℂ) (hz : z ∈ span ℤ (S : Set ℂ))
    (hr : ‖z‖ + b ≤ r) : z ∈ orbit m n r r 0 := by
  apply CriticalRadius.Sturmian.QuarticTracks.mem_of_bounded_steps hz (mem_orbit_self ..)
  intro u hu t ht _
  have h := hs u hu t (by linarith)
  constructor
  · intro hmem
    rwa [← CriticalRadius.orbit_eq_of_mem hmem]
  · intro hmem
    rw [← CriticalRadius.orbit_eq_of_mem hmem, CriticalRadius.orbit_eq_of_mem h]
    exact mem_orbit_self ..

/-- A lattice with covering radius at most eight, a square of distinct offsets
and an inner region where all its points belong to the same orbit. -/
theorem grid (hm : 3 ≤ m) (hn : 3 ≤ n) (hc : c ≤ (a + 1) ^ 2) :
    ∃ L : Submodule ℤ ℂ, (∀ z : ℂ, ∃ y ∈ L, ‖z - y‖ ≤ 8) ∧
      (∃ d : Fin c → ℂ, Function.Injective d ∧ ∀ i, d i ∈ L ∧ ‖d i‖ ≤ 16 * a) ∧
      (∀ z ∈ L, ‖z‖ + 36 ≤ r → z ∈ orbit m n r r 0) := by
  classical
  obtain ⟨v, hv, hb, hs⟩ := Supercritical.exists_local_translations hm hn
  let w := exp (-(2 * π * I / m.lcm n))
  have hw : w.im ≠ 0 := root_im (hm.trans (Nat.le_lcm_left m (by omega)))
  have hw' : ‖w * v‖ ≤ 8 := by rw [norm_mul, norm_exp_rotationAngle, one_mul]; exact hb
  have he := coordinates hv hw
  refine ⟨span ℤ {v, w * v}, round_point hb hw' he.2, copies hb hw' he.1 hc, ?_⟩
  intro z hz hr
  let S : Finset ℂ := {v, w * v}
  have hvw : v ≠ w * v := by
    intro e
    have h := mul_right_cancel₀ hv ((one_mul v).trans e)
    exact hw (by rw [← h, one_im])
  have hsum : ∑ u ∈ S, ‖u‖ ≤ 16 := by
    rw [Finset.sum_pair hvw]
    linarith
  refine inner_span (S := S) ?_ (by linarith) z (by simpa [S] using hz) hr
  intro u hu t ht
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · simpa using (hs 0 ht).1
  · simpa [w] using (hs 1 ht).1

private theorem irrational_trace (hm : 3 ≤ m) (hl : m ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) :
    Irrational (2 * Real.cos (2 * π / m)) := by
  by_cases h : 7 ≤ m
  · exact (CriticalRadius.translations_twentyNine_of_seven_le h).2.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  have : m = 5 := by omega
  subst m
  have hi := irrational_cos_rat_mul_pi (r := 2 / 5) (by norm_num)
  rw [show ((2 / 5 : ℚ) : ℝ) * π = 2 * π / (5 : ℕ) by push_cast; ring] at hi
  simpa using hi.natCast_mul (m := 2) (by decide)

private theorem fractional_copies {L : Submodule ℤ ℂ} {α : ℝ} {v : ℂ}
    (hi : Irrational α) (hv : v ≠ 0) (hb : ‖v‖ ≤ 8) (h : v ∈ L) (h' : α • v ∈ L) :
    ∃ d : ℕ → ℂ, Function.Injective d ∧ ∀ i, d i ∈ L ∧ ‖d i‖ ≤ 8 := by
  refine ⟨fun i ↦ Int.fract (i * α) • v, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · intro i j hij
    have he : Int.fract (i * α) = Int.fract (j * α) := smul_left_injective ℝ hv hij
    by_contra hne
    have hn : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    apply (hi.intCast_mul hn).ne_int (⌊i * α⌋ - ⌊j * α⌋)
    unfold Int.fract at he
    push_cast
    linarith
  · change Int.fract (i * α) • v ∈ L
    rw [Int.fract, sub_smul, mul_smul, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
    exact L.sub_mem (L.nsmul_mem h' i) (L.smul_mem _ h)
  · change ‖Int.fract (i * α) • v‖ ≤ 8
    rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans hb

/-- A third rotated step supplies infinitely many distinct offsets in
a bounded interval when the common turn has irrational trace. -/
theorem infinite_offsets (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hl : m.lcm n ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) :
    ∃ L : Submodule ℤ ℂ, (∀ z : ℂ, ∃ y ∈ L, ‖z - y‖ ≤ 8) ∧
      (∃ d : ℕ → ℂ, Function.Injective d ∧ ∀ i, d i ∈ L ∧ ‖d i‖ ≤ 8) ∧
      (∀ z ∈ L, ‖z‖ + 44 ≤ r → z ∈ orbit m n r r 0) := by
  classical
  obtain ⟨v, hv, hb, hs⟩ := Supercritical.exists_local_translations hm hn
  let θ := 2 * π / m.lcm n
  let w := exp (-(2 * π * I / m.lcm n))
  have h₃ := hm.trans (Nat.le_lcm_left m (by omega : 0 < n))
  have hw : w.im ≠ 0 := root_im h₃
  have hw₀ : w ≠ 0 := exp_ne_zero _
  have hw' : ‖w * v‖ ≤ 8 := by rw [norm_mul, norm_exp_rotationAngle, one_mul]; exact hb
  let S : Finset ℂ := {v, w * v, w ^ 2 * v}
  let L := span ℤ (S : Set ℂ)
  have hv' : v ∈ L := subset_span (by simp [S])
  have h₁ : w * v ∈ L := subset_span (by simp [S])
  have h₂ : w ^ 2 * v ∈ L := subset_span (by simp [S])
  refine ⟨L, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨y, hy, he⟩ := round_point hb hw' (coordinates hv hw).2 z
    obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hy
    exact ⟨_, L.add_mem (L.smul_mem a hv') (L.smul_mem b h₁), he⟩
  · have he : ((2 * Real.cos θ : ℝ) : ℂ) = w + w⁻¹ := by
      rw [show w = exp (-((θ : ℂ) * I)) by unfold w θ; push_cast; ring_nf,
        Complex.exp_neg, inv_inv]
      simp only [ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.cos]
      rw [neg_mul, Complex.exp_neg]
      ring
    refine fractional_copies (irrational_trace h₃ hl) (mul_ne_zero hw₀ hv) hw' h₁ ?_
    rw [real_smul, he, ← mul_assoc, add_mul, inv_mul_cancel₀ hw₀, add_mul, one_mul, ← sq]
    exact L.add_mem h₂ hv'
  · have hs' (u : ℂ) (hu : u ∈ S) : ∃ k : ℕ, u = w ^ k * v := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, rfl⟩
    refine inner_span (S := S) ?_ ?_
    · intro u hu t ht
      obtain ⟨k, rfl⟩ := hs' u hu
      exact (hs k ht).1
    · have hcard : S.card ≤ 3 := by
        unfold S
        exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
          ((Finset.card_insert_le ..).trans (by simp)))
      have ht := S.sum_le_card_nsmul (fun x ↦ ‖x‖) 8 (by
        intro u hu
        obtain ⟨k, rfl⟩ := hs' u hu
        rwa [norm_mul, norm_pow, norm_exp_rotationAngle, one_pow, one_mul])
      rw [nsmul_eq_mul] at ht
      linarith [show (S.card : ℝ) ≤ 3 by exact_mod_cast hcard]

end TDCSG.Tiling.PhysicalSupport
