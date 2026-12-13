/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.OrbitSphere
public import TDCSG.Family.FrameEndpoints
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Order.Minimal
import TDCSG.CriticalRadius.FrameChord
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.Family.FrameReturn

/-!
# Rational spans of arbitrarily short frame shifts

At a fixed seed the rational span of the shifts below a cutoff stabilizes as the cutoff
decreases to zero. The resulting space is also constant on some interval directly to the
right of each radius. After a radius increase, clearing a common denominator realizes all
sufficiently short integer combinations of any three prescribed vectors as frame shifts.
-/

@[expose] public section

open Complex Set Submodule
open TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r s : ℝ} {p q v w d : ℂ}

/-- The rational space spanned at every positive scale by the shifts at a seed. -/
noncomputable def stableShiftSpace (n : ℕ) (r : ℝ) (p : ℂ) : Submodule ℚ ℂ :=
  ⨅ ε : ℝ, ⨅ _ : 0 < ε, span ℚ {d | FrameShift n r p d ∧ ‖d‖ < ε}

/-- Stable vectors are spanned by shifts shorter than any prescribed positive cutoff. -/
theorem stableShiftSpace_le_span {ε : ℝ} (hε : 0 < ε) :
    stableShiftSpace n r p ≤ span ℚ {d | FrameShift n r p d ∧ ‖d‖ < ε} :=
  iInf₂_le ε hε

private theorem span_frameShift_le_cyclotomicField (hn : n ≠ 0) {ε : ℝ} :
    span ℚ {d | FrameShift n r p d ∧ ‖d‖ < ε} ≤
      (cyclotomicField n).toSubalgebra.toSubmodule :=
  span_le.2 fun _ hd ↦ hd.1.mem_cyclotomicField hn

/-- Stable vectors lie in the rotation field. -/
theorem stableShiftSpace_le_cyclotomicField (hn : n ≠ 0) :
    stableShiftSpace n r p ≤ (cyclotomicField n).toSubalgebra.toSubmodule :=
  (stableShiftSpace_le_span zero_lt_one).trans (span_frameShift_le_cyclotomicField hn)

private theorem finiteDimensional_cyclotomicField (hn : n ≠ 0) :
    FiniteDimensional ℚ (cyclotomicField n).toSubalgebra.toSubmodule := by
  change FiniteDimensional ℚ (cyclotomicField n)
  apply FiniteDimensional.of_finrank_pos
  rw [finrank_cyclotomicField_of_ne_zero hn]
  exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)

/-- A monotone family of finite-dimensional spaces has a least value to the right of
each parameter. -/
private theorem exists_eq_right_of_monotone (V : ℝ → Submodule ℚ ℂ) (hV : Monotone V)
    (hfin : ∀ t, FiniteDimensional ℚ (V t)) (r : ℝ) :
    ∃ t > r, ∀ s ∈ Ioc r t, V s = V t := by
  obtain ⟨t, ht, hmin⟩ := exists_minimalFor_of_wellFoundedLT (r < ·)
    (fun s ↦ Module.finrank ℚ (V s)) (exists_gt r)
  let _ := hfin t
  refine ⟨t, ht, fun s hs ↦ eq_of_le_of_finrank_le (hV hs.2) ?_⟩
  exact hmin hs.1 (finrank_mono (hV hs.2))

/-- Once the cutoff is small enough, every shift shorter than it is a stable vector. -/
theorem exists_mem_stableShiftSpace_of_small (hn : n ≠ 0) (r : ℝ) (p : ℂ) :
    ∃ ε > (0 : ℝ), ∀ ⦃d : ℂ⦄, FrameShift n r p d → ‖d‖ < ε → d ∈ stableShiftSpace n r p := by
  let _ := finiteDimensional_cyclotomicField hn
  let V (ε : ℝ) := span ℚ {d | FrameShift n r p d ∧ ‖d‖ < ε}
  have hV : Monotone V := fun _ _ h ↦ span_mono fun _ hd ↦ ⟨hd.1, hd.2.trans_le h⟩
  obtain ⟨ε, hε, heq⟩ := exists_eq_right_of_monotone V hV
    (fun _ ↦ finiteDimensional_of_le (span_frameShift_le_cyclotomicField hn)) 0
  have hle : V ε ≤ stableShiftSpace n r p := by
    refine le_iInf₂ fun δ hδ ↦ ?_
    rcases le_total ε δ with h | h
    · exact hV h
    · exact (heq δ ⟨hδ, h⟩).ge
  exact ⟨ε, hε, fun _ hd h ↦ hle (subset_span ⟨hd, h⟩)⟩

/-- Enlarging the disks preserves the stable space by inclusion. -/
theorem stableShiftSpace_mono (hrs : r ≤ s) : stableShiftSpace n r p ≤ stableShiftSpace n s p :=
  le_iInf₂ fun _ hε ↦ (stableShiftSpace_le_span hε).trans
    (span_mono fun _ hd ↦ ⟨hd.1.mono hrs, hd.2⟩)

/-- The stable space is constant on a sufficiently short interval to the right. -/
theorem exists_stableShiftSpace_eq_right (hn : n ≠ 0) (r : ℝ) (p : ℂ) :
    ∃ t > r, ∀ s ∈ Ioc r t, stableShiftSpace n s p = stableShiftSpace n t p := by
  let _ := finiteDimensional_cyclotomicField hn
  exact exists_eq_right_of_monotone (fun s ↦ stableShiftSpace n s p)
    (fun _ _ h ↦ stableShiftSpace_mono h)
    (fun _ ↦ finiteDimensional_of_le (stableShiftSpace_le_cyclotomicField hn)) r

/-- A frame reaching within the radius margin transports the whole stable space by
division by its linear part. -/
theorem div_mem_stableShiftSpace_of_reachableFrame (hn : n ≠ 0) {α b : ℂ}
    (hf : ReachableFrame n s p (α, b)) (hq : dist (α * p + b) q ≤ s - r)
    (hv : v ∈ stableShiftSpace n r q) : v / α ∈ stableShiftSpace n s p := by
  obtain ⟨ε, hε, hsmall⟩ := exists_mem_stableShiftSpace_of_small hn s p
  have hα : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have hle : stableShiftSpace n r q ≤
      (stableShiftSpace n s p).comap (LinearMap.mulRight ℚ α⁻¹) := by
    refine (stableShiftSpace_le_span hε).trans (span_le.2 fun d hd ↦ ?_)
    change d * α⁻¹ ∈ stableShiftSpace n s p
    rw [← div_eq_mul_inv]
    exact hsmall (hd.1.prepend hn hf hq) (by rw [norm_div, hα, div_one]; exact hd.2)
  rw [div_eq_mul_inv]
  exact hle hv

/-- A limiting endpoint with fixed linear part transports the stable space at any
larger radius. -/
theorem mem_stableShiftSpace_of_mem_closure_frameEndpoints (hn : n ≠ 0) {α : ℂ}
    (hq : q ∈ closure (frameEndpoints n r p α)) (hrs : r < s)
    (hv : v ∈ stableShiftSpace n r q) : v / α ∈ stableShiftSpace n s p := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hq _ (sub_pos.mpr hrs)
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hz
  exact div_mem_stableShiftSpace_of_reachableFrame hn (hf.mono hrs.le)
    (by rw [add_sub_cancel, dist_comm]; exact hd.le) hv

/-- All stable vectors at a limit point of the orbit transport to the original seed by a
single rotation at any larger radius. -/
theorem exists_div_mem_stableShiftSpace_of_mem_closure_orbit (hn : n ≠ 0)
    (hq : q ∈ closure (orbit n n r r p)) (hrs : r < s) :
    ∃ α : ℂ, α ^ n = 1 ∧
      ∀ ⦃v : ℂ⦄, v ∈ stableShiftSpace n r q → v / α ∈ stableShiftSpace n s p := by
  rw [← image_reachableFrames_eq_orbit hn] at hq
  obtain ⟨_, ⟨⟨α, b⟩, hf, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hq _ (sub_pos.mpr hrs)
  refine ⟨α, ReachableFrame.pow_fst_eq_one hf hn, fun _ hv ↦ ?_⟩
  exact div_mem_stableShiftSpace_of_reachableFrame hn (ReachableFrame.mono hf hrs.le)
    ((dist_comm _ _).trans_le hd.le) hv

private theorem exists_nsmul_mem_closure_of_mem_span {S : Set ℂ} {x : ℂ} (hx : x ∈ span ℚ S) :
    ∃ m : ℕ, 0 < m ∧ m • x ∈ AddSubgroup.closure S := by
  let H := AddSubgroup.closure S
  induction hx using span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using (AddSubgroup.subset_closure hx : x ∈ H)⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi, hix⟩ := hx
    obtain ⟨j, hj, hjy⟩ := hy
    refine ⟨i * j, Nat.mul_pos hi hj, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm i j x]
    exact H.add_mem (H.nsmul_mem hix j) (H.nsmul_mem hjy i)
  | smul a x _ hx =>
    obtain ⟨i, hi, hix⟩ := hx
    refine ⟨a.den * i, Nat.mul_pos a.den_pos hi, ?_⟩
    rw [mul_smul, smul_comm i a x, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact H.zsmul_mem hix a.num

private theorem exists_small_spanning_frameShifts (hn : n ≠ 0) (r : ℝ) (p : ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (f : Fin k → ℂ), (∀ i, FrameShift n r p (f i)) ∧
      ∑ i, ‖f i‖ ≤ δ ∧ stableShiftSpace n r p ≤ span ℚ (range f) := by
  let _ := finiteDimensional_cyclotomicField hn
  let ε := δ / (n.totient + 1 : ℝ)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let S := {d | FrameShift n r p d ∧ ‖d‖ < ε}
  have hle : span ℚ S ≤ (cyclotomicField n).toSubalgebra.toSubmodule :=
    span_frameShift_le_cyclotomicField hn
  let _ := finiteDimensional_of_le hle
  obtain ⟨f, hf, hspan, -⟩ := exists_fun_fin_finrank_span_eq ℚ S
  refine ⟨_, f, fun i ↦ (hf i).1, ?_, hspan.symm ▸ stableShiftSpace_le_span hε⟩
  have hcard : Module.finrank ℚ (span ℚ S) ≤ n.totient :=
    (finrank_mono hle).trans_eq (finrank_cyclotomicField_of_ne_zero hn)
  refine (Finset.sum_le_card_nsmul _ _ ε fun i _ ↦ (hf i).2.le).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ (n.totient + 1 : ℝ) * ε := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hcard).trans (le_add_of_nonneg_right zero_le_one)) hε.le
    _ = δ := mul_div_cancel₀ _ (by positivity)

/-- After one common dilation, each sufficiently short integer combination of three stable
vectors is a shift at the enlarged radius. The bound on its norm is independent of the
common denominator. -/
theorem exists_nsmul_frameShift_of_mem_stableShiftSpace (hn : n ≠ 0) (hrs : r < s)
    (hv : v ∈ stableShiftSpace n r p) (hw : w ∈ stableShiftSpace n r p)
    (hd : d ∈ stableShiftSpace n r p) :
    ∃ m : ℕ, 0 < m ∧ ∀ ⦃x : ℂ⦄, x ∈ AddSubgroup.closure ({m • v, m • w, m • d} : Set ℂ) →
      ‖x‖ ≤ (s - r) / 4 → FrameShift n s p x := by
  have hδ : 0 < (s - r) / 4 := by linarith
  obtain ⟨k, f, hf, hsum, hspan⟩ := exists_small_spanning_frameShifts hn r p hδ
  let H := AddSubgroup.closure (range f)
  obtain ⟨i, hi, hiv⟩ := exists_nsmul_mem_closure_of_mem_span (hspan hv)
  obtain ⟨j, hj, hjw⟩ := exists_nsmul_mem_closure_of_mem_span (hspan hw)
  obtain ⟨l, hl, hld⟩ := exists_nsmul_mem_closure_of_mem_span (hspan hd)
  let m := i * j * l
  have hle : AddSubgroup.closure ({m • v, m • w, m • d} : Set ℂ) ≤ H := by
    apply (AddSubgroup.closure_le H).2
    rintro x (rfl | rfl | rfl)
    · rw [show m = l * (j * i) by dsimp [m]; ac_rfl, mul_smul, mul_smul]
      exact H.nsmul_mem (H.nsmul_mem hiv j) l
    · rw [show m = l * (i * j) from Nat.mul_comm _ _, mul_smul, mul_smul]
      exact H.nsmul_mem (H.nsmul_mem hjw i) l
    · rw [show m = i * j * l from rfl, mul_smul]
      exact H.nsmul_mem hld (i * j)
  refine ⟨m, Nat.mul_pos (Nat.mul_pos hi hj) hl, fun x hx hxsmall ↦ ?_⟩
  obtain ⟨u, hu, hvalid⟩ :=
    exists_word_of_mem_frameShift_closure_of_sum_le hf hsum (hle hx) hxsmall
  have hm : p + x ∈ frameEndpoints n s p 1 := by
    refine ⟨u, by simpa using hvalid 0 (by simpa using hδ.le), fun z ↦ ?_⟩
    rw [hu, one_mul]
    abel
  exact ⟨1, 0, .one, by simpa using (mem_frameEndpoints_iff_reachableFrame hn).mp hm⟩

end TDCSG.CriticalRadius

end
