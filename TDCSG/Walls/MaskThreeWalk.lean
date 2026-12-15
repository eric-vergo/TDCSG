/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.MaskThreeBinomial
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Occupation bounds for a walk with two steps

In the set of paths that reach one point, fixing the count of one step fixes the count of
the other. The binomial atom bound then controls the total weight through a finite time.
-/

namespace TDCSG.Walls.MaskThree

open Finset

noncomputable section

private def endpoint (a b x : ℂ) (ij : ℕ × ℕ) : ℂ :=
  x + ij.1 * a + ij.2 * b

private def averaging (a b : ℂ) (p q : ℝ) (n : ℕ) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  ∑ ij ∈ antidiagonal n, binomialWeight p q ij.1 ij.2 * f (endpoint a b x ij)

private theorem averaging_succ (a b : ℂ) (p q : ℝ) (n : ℕ) (f : ℂ → ℝ) (x : ℂ) :
    averaging a b p q (n + 1) f x =
      p * averaging a b p q n f (x + a) + q * averaging a b p q n f (x + b) := by
  unfold averaging binomialWeight
  have hs (m : ℕ) :
      (∑ ij ∈ antidiagonal m,
          (↑((ij.1 + ij.2).choose ij.1) : ℝ) * p ^ ij.1 * q ^ ij.2 * f (endpoint a b x ij)) =
        ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℝ) *
          (p ^ ij.1 * q ^ ij.2 * f (endpoint a b x ij)) := by
    refine sum_congr rfl fun ij h ↦ ?_
    rw [Finset.mem_antidiagonal.mp h]
    ring
  rw [hs, sum_antidiagonal_choose_succ_mul (fun j k ↦
    p ^ j * q ^ k * f (endpoint a b x (j, k))) n, add_comm, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun ij h ↦ ?_
    have h₁ : n - ij.1 = ij.2 := by have := Finset.mem_antidiagonal.mp h; omega
    have h₂ : ij.1 ≤ n := (Nat.le_add_right ..).trans_eq (Finset.mem_antidiagonal.mp h)
    have hchoice : n.choose ij.2 = (ij.1 + ij.2).choose ij.1 := by
      rw [Finset.mem_antidiagonal.mp h, ← Nat.choose_symm h₂, h₁]
    simp only [hchoice, pow_succ, endpoint, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    rw [show x + (↑ij.1 * a + a) + ↑ij.2 * b =
      x + a + ↑ij.1 * a + ↑ij.2 * b by ring]
    ring
  · refine sum_congr rfl fun ij h ↦ ?_
    simp only [pow_succ, endpoint, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    rw [show x + ↑ij.1 * a + (↑ij.2 * b + b) =
      x + b + ↑ij.1 * a + ↑ij.2 * b by ring, Finset.mem_antidiagonal.mp h]
    ring

private theorem averaging_lower {a b : ℂ} {p q d : ℝ} {f : ℂ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (hd : 0 ≤ d)
    (hf : ∀ z, f z ≤ d + p * f (z + a) + q * f (z + b)) (n : ℕ) (x : ℂ) :
    f x ≤ n * d + averaging a b p q n f x := by
  induction n generalizing x with
  | zero => simp [averaging, binomialWeight, endpoint]
  | succ n ih =>
    rw [averaging_succ, Nat.cast_succ]
    have h₁ := mul_le_mul_of_nonneg_left (ih (x + a)) hp
    have h₂ := mul_le_mul_of_nonneg_left (ih (x + b)) hq
    have h₃ := mul_le_mul_of_nonneg_right hpq (show 0 ≤ (n : ℝ) * d by positivity)
    linarith only [hf x, h₁, h₂, h₃]

private theorem sum_inv_sqrt (N : ℕ) :
    ∑ j ∈ range N, 6 / √((j : ℝ) + 1) ≤ 12 * √(N : ℝ) := by
  have h (j : ℕ) : 6 / √((j : ℝ) + 1) ≤ 12 * (√((j : ℝ) + 1) - √(j : ℝ)) := by
    have hs : 0 < √((j : ℝ) + 1) := by positivity
    have hm := Real.sqrt_le_sqrt (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num) :
      (j : ℝ) ≤ j + 1)
    have he₁ := Real.sq_sqrt (show 0 ≤ (j : ℝ) + 1 by positivity)
    have he₂ := Real.sq_sqrt (show 0 ≤ (j : ℝ) by positivity)
    rw [div_le_iff₀ hs]
    nlinarith only [he₁, he₂, mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm)]
  refine (sum_le_sum fun j _ ↦ h j).trans_eq ?_
  rw [← mul_sum]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ, mul_add, ih]
    ring

private def triangle (N : ℕ) : Finset (ℕ × ℕ) :=
  (range N).biUnion antidiagonal

private theorem mem_triangle {N : ℕ} {ij : ℕ × ℕ} :
    ij ∈ triangle N ↔ ij.1 + ij.2 < N := by simp [triangle, Finset.mem_antidiagonal]

private theorem sum_triangle (N : ℕ) (g : ℕ × ℕ → ℝ) :
    ∑ ij ∈ triangle N, g ij = ∑ n ∈ range N, ∑ ij ∈ antidiagonal n, g ij := by
  rw [triangle, sum_biUnion]
  intro n _ m _ h
  refine disjoint_left.mpr fun ij hi hj ↦ h ?_
  rw [← Finset.mem_antidiagonal.mp hi, Finset.mem_antidiagonal.mp hj]

private theorem fst_injOn_endpoint {a b x y : ℂ} (hb : b ≠ 0) :
    Set.InjOn Prod.fst {ij : ℕ × ℕ | endpoint a b x ij = y} := by
  intro i hi j hj h
  have he : endpoint a b x i = endpoint a b x j := hi.trans hj.symm
  unfold endpoint at he
  rw [h, add_right_inj] at he
  exact Prod.ext h (Nat.cast_injective (mul_right_cancel₀ hb he))

private theorem snd_injOn_endpoint {a b x y : ℂ} (ha : a ≠ 0) :
    Set.InjOn Prod.snd {ij : ℕ × ℕ | endpoint a b x ij = y} := by
  intro i hi j hj h
  have he : endpoint a b x i = endpoint a b x j := hi.trans hj.symm
  unfold endpoint at he
  rw [h, add_left_inj, add_right_inj] at he
  exact Prod.ext (Nat.cast_injective (mul_right_cancel₀ ha he)) h

private theorem sum_fiber_weight {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (N : ℕ) (x y : ℂ) :
    ∑ ij ∈ (triangle N).filter (fun ij ↦ endpoint a b x ij = y),
      binomialWeight p q ij.1 ij.2 ≤ 24 * √(N : ℝ) := by
  classical
  let S := (triangle N).filter (fun ij ↦ endpoint a b x ij = y)
  have hW (ij : ℕ × ℕ) :
      binomialWeight p q ij.1 ij.2 ≤ 6 / √(min (ij.1 : ℝ) ij.2 + 1) := by
    exact (le_div_iff₀ (by positivity)).2 (binomialWeight_mul_sqrt_le hp hq hpq _ _)
  have hf (F : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ) (hF : F ⊆ S)
      (hinj : Set.InjOn u {ij : ℕ × ℕ | endpoint a b x ij = y})
      (hrange : ∀ ij ∈ F, u ij < N) (hmin : ∀ ij ∈ F, min (ij.1 : ℝ) ij.2 = u ij) :
      ∑ ij ∈ F, binomialWeight p q ij.1 ij.2 ≤ 12 * √(N : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range N, 6 / √((j : ℝ) + 1) := by
        let g (j : ℕ) := 6 / √((j : ℝ) + 1)
        have hu : Set.InjOn u ↑F := fun i hi j hj he ↦
          hinj ((mem_filter.mp (hF hi)).2) ((mem_filter.mp (hF hj)).2) he
        have hsub : F.image u ⊆ range N := by
          intro j hj
          obtain ⟨ij, hij, rfl⟩ := mem_image.mp hj
          exact mem_range.mpr (hrange ij hij)
        calc
          _ ≤ ∑ ij ∈ F, g (u ij) := by
            refine sum_le_sum fun ij hi ↦ ?_
            simpa only [g, hmin ij hi] using hW ij
          _ = ∑ j ∈ F.image u, g j := (sum_image hu).symm
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by unfold g; positivity)
      _ ≤ _ := sum_inv_sqrt N
  change ∑ ij ∈ S, binomialWeight p q ij.1 ij.2 ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun ij ↦ ij.1 ≤ ij.2)]
  have h₁ := hf (S.filter (fun ij ↦ ij.1 ≤ ij.2)) Prod.fst (filter_subset ..)
    (fst_injOn_endpoint hb)
    (fun ij h ↦ by have := mem_triangle.mp (mem_filter.mp (mem_filter.mp h).1).1; omega)
    (fun ij h ↦ min_eq_left (Nat.cast_le.mpr (mem_filter.mp h).2))
  have h₂ := hf (S.filter (fun ij ↦ ¬ij.1 ≤ ij.2)) Prod.snd (filter_subset ..)
    (snd_injOn_endpoint ha)
    (fun ij h ↦ by have := mem_triangle.mp (mem_filter.mp (mem_filter.mp h).1).1; omega)
    (fun ij h ↦ min_eq_right (Nat.cast_le.mpr (le_of_not_ge (mem_filter.mp h).2)))
  linarith only [h₁, h₂]

private theorem sum_averaging_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {p q M : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) {f : ℂ → ℝ}
    (hs : Summable f) (h₀ : ∀ z, 0 ≤ f z) (hm : (∑' z, f z) ≤ M) (N : ℕ) (x : ℂ) :
    ∑ n ∈ range N, averaging a b p q n f x ≤ 24 * √(N : ℝ) * M := by
  classical
  unfold averaging
  rw [← sum_triangle]
  let U := (triangle N).image (endpoint a b x)
  rw [← sum_fiberwise_of_maps_to (t := U) (g := endpoint a b x)
    (fun ij hij ↦ mem_image_of_mem _ hij) (fun ij ↦
      binomialWeight p q ij.1 ij.2 * f (endpoint a b x ij))]
  calc
    _ ≤ ∑ y ∈ U, 24 * √(N : ℝ) * f y := by
      refine sum_le_sum fun y _ ↦ ?_
      have h (ij : ℕ × ℕ)
          (hi : ij ∈ (triangle N).filter (fun ij ↦ endpoint a b x ij = y)) :
          f (endpoint a b x ij) = f y := congrArg f (mem_filter.mp hi).2
      rw [sum_congr rfl (fun ij hi ↦ by rw [h ij hi]), ← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_fiber_weight ha hb hp hq hpq N x y) (h₀ y)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum U (fun i _ ↦ h₀ i)).trans hm) (by positivity)

/-- A nonnegative summable function satisfying the two-step inequality obeys
a cubic pointwise estimate with a coefficient independent of the steps and weights. -/
public theorem walk_bound {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {f : ℂ → ℝ} {d p q M : ℝ}
    (hs : Summable f) (h₀ : ∀ z, 0 ≤ f z) (hm : (∑' z, f z) ≤ M) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (hf : ∀ z, f z ≤ d + p * f (z + a) + q * f (z + b)) (x : ℂ) :
    f x ^ 3 ≤ 4802 * d * M ^ 2 := by
  have hfxM : f x ≤ M := (hs.le_tsum x (fun y _ ↦ h₀ y)).trans hm
  have hM : 0 ≤ M := (h₀ x).trans hfxM
  by_cases hfx : f x = 0
  · rw [hfx, zero_pow (by decide : (3 : ℕ) ≠ 0)]
    positivity
  have hx : 0 < f x := lt_of_le_of_ne (h₀ x) (Ne.symm hfx)
  let m : ℕ := ⌈48 * M / f x⌉₊
  have hmlower : 48 * M ≤ (m : ℝ) * f x := (div_le_iff₀ hx).mp (Nat.le_ceil _)
  have hmpos : 0 < (m : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hx.le
    linarith
  have hmupper : (m : ℝ) * f x ≤ 49 * M := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 48 * M / f x by positivity)
    have ht := mul_le_mul_of_nonneg_right h.le hx.le
    dsimp only [m]
    rw [add_mul, div_mul_cancel₀ _ hx.ne', one_mul] at ht
    linarith
  let N := m ^ 2
  have hN : (N : ℝ) = (m : ℝ) ^ 2 := by norm_num [N]
  have hsum : (N : ℝ) * f x ≤ (N : ℝ) * ((N : ℝ) * d) + 24 * √(N : ℝ) * M := by
    have he : ∑ _n ∈ range N, f x ≤
        ∑ n ∈ range N, ((N : ℝ) * d + averaging a b p q n f x) := by
      refine sum_le_sum fun n hn ↦ (averaging_lower hp hq hpq hd hf n x).trans ?_
      gcongr
      exact (mem_range.mp hn).le
    rw [sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at he
    exact he.trans (add_le_add le_rfl (sum_averaging_le ha hb hp hq hpq hs h₀ hm N x))
  rw [hN, Real.sqrt_sq hmpos.le] at hsum
  have h₁ : f x ≤ (m : ℝ) ^ 2 * d + f x / 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hmpos)
    have h₂ := mul_le_mul_of_nonneg_left hmlower (show 0 ≤ (m : ℝ) / 2 by positivity)
    linarith only [hsum, h₂]
  have h₂ : f x ^ 2 * ((m : ℝ) ^ 2 * d) ≤ (49 * M) ^ 2 * d := by
    rw [← mul_assoc, ← mul_pow, mul_comm (f x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmupper 2) hd
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (f x)), h₂]

end

end TDCSG.Walls.MaskThree
