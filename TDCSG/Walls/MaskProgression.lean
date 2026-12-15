/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskPowerLower
public import TDCSG.Walls.MaskProgressionKernel
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The sharp exponent for masks on an arithmetic progression

The sum over integer tuples with a prescribed total isolates a single
coefficient. Dropping one coordinate in each summand leaves a residual
and a product of `m - 1` input values.
-/

open Finset

namespace TDCSG.Walls.MaskProgression

noncomputable section

variable {m : ℕ} {c : ℤ → ℂ} {w : Fin m → ℂ} {ε : ℝ}

/-- Enclose each finite set of tuples in the box of its coordinate projections. -/
private theorem tuple_mass (ι : Type) [Fintype ι] (hc : Summable c) :
    Summable (fun x : ι → ℤ ↦ ∏ i, ‖c (x i)‖) ∧
      (∑' x : ι → ℤ, ∏ i, ‖c (x i)‖) ≤ (∑' t, ‖c t‖) ^ Fintype.card ι := by
  classical
  have h (s : Finset (ι → ℤ)) : ∑ x ∈ s, ∏ i, ‖c (x i)‖ ≤
      (∑' t, ‖c t‖) ^ Fintype.card ι := by
    let T (i : ι) := s.image (fun x ↦ x i)
    have hs : s ⊆ Fintype.piFinset T := fun x hx ↦
      Fintype.mem_piFinset.mpr fun i ↦ mem_image_of_mem _ hx
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦
      prod_nonneg fun _ _ ↦ norm_nonneg _)).trans ?_
    rw [← prod_univ_sum T (fun _ t ↦ ‖c t‖), ← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ hc.norm.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  have hs := summable_of_sum_le (fun x ↦ prod_nonneg fun _ _ ↦ norm_nonneg _) h
  exact ⟨hs, hs.tsum_le_of_sum_le h⟩

private def row (b : Fin m) (w : Fin m → ℂ) (s : ℤ) : ℂ :=
  ∑ a, if s = (b.val : ℤ) - a.val then w a else 0

private theorem row_zero (b : Fin m) (w : Fin m → ℂ) : row b w 0 = w b := by
  have h (a : Fin m) : (0 : ℤ) = (b.val : ℤ) - a.val ↔ a = b := by omega
  simp [row, h]

private theorem row_bound (b : Fin m) (w : Fin m → ℂ) (s : ℤ) :
    ‖row b w s‖ ≤ ∑ i, ‖w i‖ := by
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ ↦ ?_)
  split <;> simp

private theorem row_sum (b : Fin m) (w : Fin m → ℂ) (c : ℤ → ℂ) (s : ℤ) :
    ∑' t, row b w (t + s) * c t =
      ∑ a, w a * c ((b.val : ℤ) - s - a.val) := by
  let f (a : Fin m) (t : ℤ) := if t = (b.val : ℤ) - s - a.val then w a * c t else 0
  have hf (a : Fin m) (_ : a ∈ univ) : Summable (f a) := by
    apply summable_of_ne_finset_zero (s := {(b.val : ℤ) - s - a.val})
    intro t ht
    rw [mem_singleton] at ht
    exact ite_eq_right ht
  have hh (t : ℤ) : row b w (t + s) * c t = ∑ a, f a t := by
    unfold row f
    rw [sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [show t + s = (b.val : ℤ) - a.val ↔ t = (b.val : ℤ) - s - a.val by omega,
      ite_mul, zero_mul]
  simp_rw [hh]
  rw [Summable.tsum_finsetSum hf]
  simp [f]

private def entry (b : Fin m) (w : Fin m → ℂ) (c : ℤ → ℂ) (j : Fin m)
    (x : Fin m → ℤ) : ℂ :=
  kernel b j x * row b w (∑ i, x i) * ∏ i, c (x i)

private theorem summable_entry (b j : Fin m) (w : Fin m → ℂ) (hc : Summable c) :
    Summable (entry b w c j) := by
  refine .of_norm_bounded ((tuple_mass (Fin m) hc).1.mul_left
    (((m - 1).choose b.val : ℝ) * ∑ i, ‖w i‖)) fun x ↦ ?_
  rw [entry, norm_mul, norm_mul, norm_prod]
  gcongr
  · exact kernel_bound b j x
  · exact row_bound b w _

private theorem isolate (b : Fin m) (w : Fin m → ℂ) (hc : Summable c) :
    ∑ j, ∑' x, entry b w c j x = w b * c 0 ^ m := by
  rw [← Summable.tsum_finsetSum (fun j _ ↦ summable_entry b j w hc),
    tsum_eq_single (0 : Fin m → ℤ)]
  · have hz : ∑ i, (0 : Fin m → ℤ) i = (b.val : ℤ) - b.val := by simp
    simp only [entry, ← sum_mul, kernel_sum b b _ hz]
    simp [row_zero]
  intro x hx
  simp only [entry, ← sum_mul]
  by_cases he : ∃ a : Fin m, ∑ i, x i = (b.val : ℤ) - a.val
  · obtain ⟨a, ha⟩ := he
    have h : ¬ ∀ i, x i = 0 := fun h ↦ hx (funext h)
    rw [kernel_sum a b x ha, ite_eq_right h, zero_mul, zero_mul]
  · push Not at he
    simp [row, he]

private def join (j : Fin m) :
    ({i // i ≠ j} → ℤ) × ℤ ≃ (Fin m → ℤ) :=
  (Equiv.prodComm _ _).trans (Equiv.funSplitAt j ℤ).symm

private theorem join_self (j : Fin m) (y : {i // i ≠ j} → ℤ) (t : ℤ) :
    join j (y, t) j = t := by
  simp [join, Equiv.funSplitAt, Equiv.piSplitAt_symm_apply]

private theorem join_other (j : Fin m) (y : {i // i ≠ j} → ℤ) (t : ℤ)
    (i : Fin m) (hi : i ≠ j) : join j (y, t) i = y ⟨i, hi⟩ := by
  simp [join, Equiv.funSplitAt, Equiv.piSplitAt_symm_apply, hi]

private theorem fiber (b j : Fin m) (w : Fin m → ℂ) (c : ℤ → ℂ)
    (y : {i // i ≠ j} → ℤ) :
    ∑' t, entry b w c j (join j (y, t)) =
      kernel b j (join j (y, 0)) * (∏ i, c (y i)) *
        ∑ a, w a * c ((b.val : ℤ) - (∑ i, y i) - a.val) := by
  rw [← row_sum, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  have hk : kernel b j (join j (y, t)) = kernel b j (join j (y, 0)) := by
    apply kernel_congr
    intro i hi
    rw [join_other _ _ _ _ hi, join_other _ _ _ _ hi]
  have hm (i : Fin m) : i ∈ univ.erase j ↔ i ≠ j := by simp
  have hh (i : {i // i ≠ j}) : join j (y, t) i = y i := join_other j y t i i.property
  have hs : ∑ i, join j (y, t) i = t + ∑ i, y i := by
    rw [← add_sum_erase _ _ (mem_univ j), join_self, sum_subtype
      (p := fun i ↦ i ≠ j) (F := inferInstance) _ hm]
    simp only [hh]
  have hp : ∏ i, c (join j (y, t) i) = c t * ∏ i, c (y i) := by
    rw [← mul_prod_erase _ _ (mem_univ j), join_self, prod_subtype
      (p := fun i ↦ i ≠ j) (F := inferInstance) _ hm]
    simp only [hh]
  rw [entry, hs, hp, hk]
  ac_rfl

private theorem column_bound (b j : Fin m) (hc : Summable c)
    (he : ∀ t : ℤ, ‖∑ i, w i * c (t - (i.val : ℤ))‖ ≤ ε) :
    ‖∑' x, entry b w c j x‖ ≤ ((m - 1).choose b.val : ℝ) * ε *
      (∑' t, ‖c t‖) ^ (m - 1) := by
  have hε := (norm_nonneg _).trans (he 0)
  let K := ((m - 1).choose b.val : ℝ)
  have hs : Summable (fun p ↦ entry b w c j (join j p)) :=
    (join j).summable_iff.mpr (summable_entry b j w hc)
  rw [← (join j).tsum_eq, hs.tsum_prod]
  obtain ⟨hy, hm⟩ := tuple_mass {i // i ≠ j} hc
  have hn : Fintype.card {i // i ≠ j} = m - 1 := by
    rw [Fintype.card_subtype_compl (fun i ↦ i = j), Fintype.card_subtype_eq,
      Fintype.card_fin]
  rw [hn] at hm
  apply (norm_tsum_le_tsum_norm hs.prod.norm).trans
  refine (hs.prod.norm.tsum_le_tsum (fun y ↦ ?_) (hy.mul_left (K * ε))).trans ?_
  · simp only [fiber, norm_mul, norm_prod]
    rw [mul_right_comm K]
    gcongr
    · exact kernel_bound _ _ _
    · exact he _
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- A uniform residual bound for a progression of `m` taps on the integers.
All weights may be complex, including zero. -/
public theorem line (b : Fin m) (hc : Summable c)
    (he : ∀ t : ℤ, ‖∑ i, w i * c (t - (i.val : ℤ))‖ ≤ ε) :
    ‖w b‖ * ‖c 0‖ ^ m ≤ m * ((m - 1).choose b.val : ℝ) * ε *
      (∑' t, ‖c t‖) ^ (m - 1) := by
  rw [← norm_pow, ← norm_mul, ← isolate b w hc]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun j _ ↦ column_bound b j hc he)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [mul_assoc, le_refl]

/-- A progression on the discrete plane, in any direction and with any origin. -/
public theorem plane (b : Fin m) {a d : ℂ} (hd : d ≠ 0) {c : ℂ → ℂ}
    {M : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖∑ i, w i * c (z - (a + i.val * d))‖ ≤ ε) (x : ℂ) :
    ‖w b‖ * ‖c x‖ ^ m ≤ m * ((m - 1).choose b.val : ℝ) * ε * M ^ (m - 1) := by
  let y (t : ℤ) := x + t * d
  have hi : Function.Injective y := fun i j hij ↦
    Int.cast_injective (mul_right_cancel₀ hd (add_left_cancel hij))
  let f (t : ℤ) := c (y t)
  have hf : Summable f := hc.comp_injective hi
  have hmass : (∑' t, ‖f t‖) ≤ M :=
    (hf.norm.tsum_le_tsum_of_inj y hi (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hc.norm).trans hm
  have h (t : ℤ) : ‖∑ i, w i * f (t - (i.val : ℤ))‖ ≤ ε := by
    have hh (i : Fin m) : y t + a - (a + i.val * d) = y (t - i.val) := by
      unfold y
      push_cast
      ring
    simpa only [hh, f] using he (y t + a)
  have hε := (norm_nonneg _).trans (he x)
  have H := line b hf h
  rw [show f 0 = c x by simp [f, y]] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hmass _) (by positivity))

/-- The same estimate in the finite translation mask notation. -/
public theorem bound (b : Fin m) {a d : ℂ} (hd : d ≠ 0) {w c : ℂ → ℂ}
    {M : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖MaskPower.mask (univ.image fun i : Fin m ↦ a + i.val * d) w c z‖ ≤ ε)
    (x : ℂ) :
    ‖w (a + b.val * d)‖ * ‖c x‖ ^ m ≤ m * ((m - 1).choose b.val : ℝ) * ε * M ^ (m - 1) := by
  have hi : Function.Injective (fun i : Fin m ↦ a + i.val * d) := fun i j hij ↦
    Fin.ext (Nat.cast_injective (mul_right_cancel₀ hd (add_left_cancel hij)))
  refine plane b (a := a) (w := fun i ↦ w (a + i.val * d)) hd hc hm ?_ x
  intro z
  simpa only [MaskPower.mask, sum_image hi.injOn] using he z

/-- For each chosen position, `n + 1` is the least natural exponent valid
with a uniform positive constant, even just on the integer taps. -/
public theorem isLeast {n : ℕ} (b : Fin (n + 1)) :
    IsLeast {p : ℕ | ∃ K : ℝ, 0 < K ∧ MaskPower.Control (MaskPower.taps n) b.val p K}
      (n + 1) := by
  have ht : (univ.image fun i : Fin (n + 1) ↦ (0 : ℂ) + i.val * 1) = MaskPower.taps n := by
    ext z
    simp only [MaskPower.taps, mem_image, mem_univ, true_and, mul_one, zero_add, mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, hz⟩ ↦ ⟨⟨i, hi⟩, hz⟩⟩
  constructor
  · refine ⟨((n + 1 : ℕ) : ℝ) * n.choose b.val, ?_, ?_⟩
    · have hb := Nat.choose_pos (Nat.lt_succ_iff.mp b.isLt)
      positivity
    intro w c M ε hc hm he x
    rw [← ht] at he
    simpa only [zero_add, mul_one, Nat.add_sub_cancel] using bound b one_ne_zero hc hm he x
  rintro p ⟨K, hK, h⟩
  by_contra! hp
  have hb : (b.val : ℂ) ∈ MaskPower.taps n := mem_image.mpr ⟨_, mem_range.mpr b.isLt, rfl⟩
  have hw := norm_pos_iff.mpr ((MaskPower.taps_spec n).2.2.2 _ hb)
  obtain ⟨c, ε, _, hc, hm, he, hl⟩ := MaskPower.lower (Nat.lt_succ_iff.mp hp) (div_pos hK hw)
  have hu := h _ c 1 ε hc hm he 0
  rw [one_pow, mul_one] at hu
  rw [div_mul_eq_mul_div, div_lt_iff₀ hw, mul_comm (‖c 0‖ ^ p)] at hl
  exact hl.not_ge hu

end

end TDCSG.Walls.MaskProgression
