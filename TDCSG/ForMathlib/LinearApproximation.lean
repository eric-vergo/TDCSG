/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Linear approximation of sequences

A sequence with uniformly bounded additive defect stays within that bound of a linear sequence.
For a sequence with associated integer heights, bounded height steps, and unbounded heights above,
control of the defect on pairs with nearby height sums gives a linear approximation in height.
-/

@[expose] public section

open Filter Topology

/-- A sequence with additive defect at most `B` is within `B` of a linear sequence. -/
theorem exists_linear_approx_of_add_defect
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : ℕ → E} {B : ℝ} (hF₀ : F 0 = 0) (_hB : 0 ≤ B)
    (hdefect : ∀ m n, ‖F (m + n) - (F m + F n)‖ ≤ B) :
    ∃ v : E, ∀ m : ℕ, ‖F m - (m : ℝ) • v‖ ≤ B := by
  have hmul (t m : ℕ) : ‖F (t * m) - (t : ℝ) • F m‖ ≤ (t : ℝ) * B := by
    induction t with
    | zero => simp [hF₀]
    | succ t ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_smul, one_smul]
      calc
        _ = ‖(F (t * m + m) - (F (t * m) + F m)) +
              (F (t * m) - (t : ℝ) • F m)‖ := by
          congr 1
          abel
        _ ≤ B + (t : ℝ) * B := (norm_add_le _ _).trans (add_le_add (hdefect _ _) ih)
        _ = ((t : ℝ) + 1) * B := by ring
  let A (n : ℕ) : E := ((n + 1 : ℕ) : ℝ)⁻¹ • F (n + 1)
  have hA (n : ℕ) : A n ∈ Metric.closedBall 0 (‖F 1‖ + B) := by
    let t := n + 1
    have ht : 0 < (t : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hbound : ‖F t‖ ≤ (t : ℝ) * (‖F 1‖ + B) := calc
      ‖F t‖ ≤ ‖F t - (t : ℝ) • F 1‖ + ‖(t : ℝ) • F 1‖ := by
        simpa only [sub_add_cancel] using norm_add_le (F t - (t : ℝ) • F 1) ((t : ℝ) • F 1)
      _ ≤ (t : ℝ) * B + (t : ℝ) * ‖F 1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        exact add_le_add_left (by simpa only [mul_one] using hmul t 1) _
      _ = _ := by ring
    rw [mem_closedBall_zero_iff]
    change ‖(t : ℝ)⁻¹ • F t‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← div_eq_inv_mul]
    exact (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hbound)
  obtain ⟨v, -, φ, hφ, hv⟩ := (isCompact_closedBall _ _).tendsto_subseq hA
  refine ⟨v, fun m ↦ ?_⟩
  -- Compare the two estimates at the common index `t * m` before taking the limit.
  have hcompare (n : ℕ) : ‖F m - (m : ℝ) • A n‖ ≤ B + (m : ℝ) * B / (n + 1 : ℕ) := by
    let t := n + 1
    have ht : 0 < (t : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hscaled :
        ‖(t : ℝ) • (F m - (m : ℝ) • A n)‖ ≤ (t : ℝ) * B + (m : ℝ) * B := calc
      _ = ‖((t : ℝ) • F m - F (t * m)) + (F (m * t) - (m : ℝ) • F t)‖ := by
        change ‖(t : ℝ) • (F m - (m : ℝ) • ((t : ℝ)⁻¹ • F t))‖ = _
        rw [smul_sub, smul_comm (t : ℝ) (m : ℝ), smul_inv_smul₀ ht.ne',
          Nat.mul_comm m t, sub_add_sub_cancel]
      _ ≤ _ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (hmul m t))
        rw [norm_sub_rev]
        exact hmul t m
    change ‖F m - (m : ℝ) • A n‖ ≤ B + (m : ℝ) * B / (t : ℝ)
    calc
      _ ≤ ((t : ℝ) * B + (m : ℝ) * B) / (t : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hscaled
        exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hscaled)
      _ = _ := by rw [add_div, mul_div_cancel_left₀ B ht.ne']
  have hleft : Tendsto (fun n ↦ ‖F m - (m : ℝ) • A (φ n)‖)
      atTop (𝓝 ‖F m - (m : ℝ) • v‖) :=
    (tendsto_const_nhds.sub (hv.const_smul (m : ℝ))).norm
  have htop : Tendsto (fun n ↦ ((φ n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (((strictMono_id.add_const 1).comp hφ).tendsto_atTop)
  have hright : Tendsto (fun n ↦ B + (m : ℝ) * B / (φ n + 1 : ℕ))
      atTop (𝓝 B) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (htop.const_div_atTop ((m : ℝ) * B))
  exact le_of_tendsto_of_tendsto' hleft hright (fun n ↦ hcompare (φ n))

/-- If the heights start at zero, are unbounded above, and change by at most `L` in one step,
a bound of `B` on differences of pairs whose height sums differ by at most `3 * L` gives a
linear approximation in height with error at most `2 * B`. -/
theorem exists_linear_approx_of_height_pair_defect
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {z : ℕ → E} {h : ℕ → ℤ} {L : ℕ} {B : ℝ} (hz : z 0 = 0) (hh : h 0 = 0)
    (hB : 0 ≤ B) (hhigh : ¬ BddAbove (Set.range h))
    (hstep : ∀ i, |h (i + 1) - h i| ≤ (L : ℤ))
    (hdefect : ∀ i j k l, |(h i + h j) - (h k + h l)| ≤ (3 : ℤ) * L →
      ‖(z i + z j) - (z k + z l)‖ ≤ B) :
    ∃ v : E, ∀ i, ‖z i - (h i : ℝ) • v‖ ≤ 2 * B := by
  have hcross (m : ℕ) : ∃ i, (m : ℤ) ≤ h i := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.mp hhigh (m : ℤ)
    exact ⟨i, hi.le⟩
  let s (m : ℕ) := Nat.find (hcross m)
  have hs₀ : s 0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hcross 0) (by simp [hh]))
  have hs (m : ℕ) : 0 ≤ h (s m) - (m : ℤ) ∧ h (s m) - (m : ℤ) ≤ (L : ℤ) := by
    refine ⟨sub_nonneg.mpr (Nat.find_spec (hcross m)), ?_⟩
    cases hsm : s m with
    | zero => rw [hh]; omega
    | succ i =>
      have hlt : h i < (m : ℤ) := lt_of_not_ge (Nat.find_min (hcross m) (by
        change i < s m
        rw [hsm]
        exact Nat.lt_succ_self i))
      have hle := (abs_le.mp (hstep i)).2
      omega
  have hadd (m n : ℕ) : ‖z (s (m + n)) - (z (s m) + z (s n))‖ ≤ B := by
    have hheight : |(h (s (m + n)) + h 0) - (h (s m) + h (s n))| ≤ (3 : ℤ) * L := by
      rw [hh, add_zero, abs_le]
      have hm := hs m
      have hn := hs n
      have hmn := hs (m + n)
      rw [Nat.cast_add] at hmn
      omega
    simpa only [hz, add_zero] using hdefect (s (m + n)) 0 (s m) (s n) hheight
  obtain ⟨v, hv⟩ := exists_linear_approx_of_add_defect (F := z ∘ s)
    (by simpa only [Function.comp_apply, hs₀] using hz) hB hadd
  refine ⟨v, fun i ↦ ?_⟩
  by_cases hi : 0 ≤ h i
  · let m := (h i).toNat
    have hm : (m : ℤ) = h i := Int.toNat_of_nonneg hi
    have hm' : (m : ℝ) = (h i : ℝ) := by exact_mod_cast hm
    have hheight : |(h i + h 0) - (h (s m) + h 0)| ≤ (3 : ℤ) * L := by
      rw [hh, add_zero, add_zero, abs_le, ← hm]
      have := hs m
      omega
    have hclose : ‖z i - z (s m)‖ ≤ B := by
      simpa only [hz, add_zero] using hdefect i 0 (s m) 0 hheight
    calc
      ‖z i - (h i : ℝ) • v‖ = ‖(z i - z (s m)) + (z (s m) - (m : ℝ) • v)‖ := by
        rw [sub_add_sub_cancel, hm']
      _ ≤ B + B := (norm_add_le _ _).trans (add_le_add hclose (hv m))
      _ = 2 * B := (two_mul B).symm
  · let m := (-h i).toNat
    have hm : (m : ℤ) = -h i := Int.toNat_of_nonneg (by omega)
    have hm' : (h i : ℝ) = -(m : ℝ) := by
      exact_mod_cast (show h i = -(m : ℤ) by omega)
    have hheight : |(h i + h (s m)) - (h 0 + h 0)| ≤ (3 : ℤ) * L := by
      rw [hh, zero_add, sub_zero, abs_le]
      have := hs m
      omega
    have hclose : ‖z i + z (s m)‖ ≤ B := by
      simpa only [hz, add_zero, sub_zero] using hdefect i (s m) 0 0 hheight
    calc
      ‖z i - (h i : ℝ) • v‖ = ‖(z i + z (s m)) - (z (s m) - (m : ℝ) • v)‖ := by
        rw [hm', neg_smul, sub_neg_eq_add]
        congr 1
        abel
      _ ≤ B + B := (norm_sub_le _ _).trans (add_le_add hclose (hv m))
      _ = 2 * B := (two_mul B).symm
