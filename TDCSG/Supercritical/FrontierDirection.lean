/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.LocalShifts
import TDCSG.CriticalRadius.StrictOrbit

/-!
# A local direction on the frontier

Small translations preserving an orbit locally also preserve the frontier of its closure.
A subsequence of their directions converges on the unit circle. Rounding the desired
distance down to a whole number of steps gives local segments in the limiting direction.
-/

public section

open Filter Metric Set Topology

namespace TDCSG.Supercritical

variable {x y w : ℂ} {d : ℝ} {S : Set ℂ}

private theorem closure_shift_iff (h : ∀ z ∈ ball x d, z ∈ S ↔ z + w ∈ S)
    (hy : y ∈ ball x d) : y ∈ closure S ↔ y + w ∈ closure S := by
  have hd := sub_pos.mpr (mem_ball.mp hy)
  rw [Metric.mem_closure_iff, Metric.mem_closure_iff]
  constructor
  · intro hc ε hε
    obtain ⟨z, hz, hz'⟩ := hc _ (lt_min hε hd)
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hz'
    have hzx : z ∈ ball x d := mem_ball.mpr (by linarith [dist_triangle_left z x y])
    exact ⟨z + w, (h z hzx).mp hz, by rwa [dist_add_right]⟩
  · intro hc ε hε
    obtain ⟨z, hz, hz'⟩ := hc _ (lt_min hε hd)
    have he : dist y (z - w) = dist (y + w) z := by
      rw [← dist_add_right y (z - w) w, sub_add_cancel]
    rw [← he] at hz'
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hz'
    have hzx : z - w ∈ ball x d := mem_ball.mpr (by
      linarith [dist_triangle_left (z - w) x y])
    exact ⟨z - w, (h _ hzx).mpr (by rwa [sub_add_cancel]), h₁⟩

private theorem frontier_shift_iff (h : ∀ z ∈ ball x d, z ∈ S ↔ z + w ∈ S)
    (hy : y ∈ ball x d) :
    y ∈ frontier (closure S) ↔ y + w ∈ frontier (closure S) := by
  rw [frontier_eq_closure_inter_closure, closure_closure, mem_inter_iff, mem_inter_iff]
  exact and_congr (closure_shift_iff h hy)
    (closure_shift_iff (S := (closure S)ᶜ) (fun _ hz ↦ not_congr (closure_shift_iff h hz)) hy)

private theorem step_mem (hy : y ∈ S) (hyx : dist y x < d)
    (hw : ∀ z ∈ ball x (2 * d), z ∈ S → z + w ∈ S)
    (k : ℕ) (hk : (k : ℝ) * ‖w‖ < d) : y + (k : ℝ) • w ∈ S := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hk
    have hk' : (k : ℝ) * ‖w‖ < d := by linarith [norm_nonneg w]
    rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
    apply hw _ _ (ih hk')
    have he : dist (y + (k : ℝ) • w) y = (k : ℝ) * ‖w‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mem_ball.mpr (by linarith [dist_triangle (y + (k : ℝ) • w) y x])

private theorem segment_mem (hS : IsClosed S) (hy : y ∈ S) (hyx : dist y x < d)
    {w : ℕ → ℂ} {v : ℂ} (hne : ∀ i, w i ≠ 0)
    (hstep : ∀ i, ∀ z ∈ ball x (2 * d), z ∈ S → z + w i ∈ S)
    (hzero : Tendsto (fun i ↦ ‖w i‖) atTop (𝓝 0))
    (hv : Tendsto (fun i ↦ ‖w i‖⁻¹ • w i) atTop (𝓝 v))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < d) : y + t • v ∈ S := by
  let k (i : ℕ) := ⌊t / ‖w i‖⌋₊
  have hp (i : ℕ) := norm_pos_iff.mpr (hne i)
  have hup (i : ℕ) : (k i : ℝ) * ‖w i‖ ≤ t :=
    (le_div_iff₀ (hp i)).mp (Nat.floor_le (div_nonneg ht (hp i).le))
  have hlo (i : ℕ) : t - ‖w i‖ ≤ (k i : ℝ) * ‖w i‖ := by
    have h : t < ((k i : ℝ) + 1) * ‖w i‖ := (div_lt_iff₀ (hp i)).mp (Nat.lt_floor_add_one _)
    linarith
  have htend : Tendsto (fun i ↦ (k i : ℝ) * ‖w i‖) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using tendsto_const_nhds (x := t) |>.sub hzero)
      tendsto_const_nhds hlo hup
  refine hS.mem_of_tendsto (tendsto_const_nhds.add (htend.smul hv)) (Eventually.of_forall ?_)
  intro i
  simp only [mul_smul, smul_inv_smul₀ (hp i).ne']
  exact step_mem hy hyx (hstep i) _ ((hup i).trans_lt ht')

/-- Arbitrarily short shifts preserving a set on a fixed ball give parallel
local segments through all nearby points of the frontier of its closure. -/
theorem frontier_direction_of_shifts (hsmall : ∀ ε > (0 : ℝ), ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < ε ∧
    ∀ z ∈ ball x d, z ∈ S ↔ z + w ∈ S) (hd : 0 < d) :
    ∃ v : ℂ, v ≠ 0 ∧ ∃ δ > (0 : ℝ), ∀ y ∈ frontier (closure S) ∩ ball x δ,
      ∀ t : ℝ, |t| < δ → y + t • v ∈ frontier (closure S) := by
  let δ := d / 3
  have hδ : 0 < δ := by unfold δ; positivity
  choose w hne hnorm hmove using fun i : ℕ ↦
    hsmall _ (lt_min hδ (by positivity : (0 : ℝ) < 1 / (i + 1 : ℝ)))
  have hzero : Tendsto (fun i ↦ ‖w i‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _)
      (fun i ↦ (lt_min_iff.mp (hnorm i)).2.le)
  have hunit (i : ℕ) : ‖w i‖⁻¹ • w i ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne i))]
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hunit
  rw [mem_sphere, dist_zero_right] at hv
  refine ⟨v, norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero), δ, hδ, ?_⟩
  have hiff (i : ℕ) (z : ℂ) (hz : z ∈ ball x d) :
      z ∈ frontier (closure S) ↔ z + w i ∈ frontier (closure S) :=
    frontier_shift_iff (hmove i) hz
  rintro y ⟨hy, hyx⟩ t ht
  obtain ⟨ht₁, ht₂⟩ := abs_lt.mp ht
  rcases le_total 0 t with ht₀ | ht₀
  · refine segment_mem isClosed_frontier hy (mem_ball.mp hyx)
      (w := w ∘ φ) (fun i ↦ hne (φ i)) ?_ (hzero.comp hφ.tendsto_atTop) hlim ht₀ ht₂
    intro i z hz
    exact (hiff (φ i) z (mem_ball.mpr (by unfold δ at hz; linarith [mem_ball.mp hz]))).mp
  · rw [← neg_smul_neg t v]
    refine segment_mem isClosed_frontier hy (mem_ball.mp hyx)
      (w := fun i ↦ -w (φ i)) (fun i ↦ neg_ne_zero.mpr (hne (φ i))) ?_ ?_ ?_
      (neg_nonneg.mpr ht₀) (by linarith)
    · intro i z hz hz'
      have he : dist (z + -w (φ i)) z = ‖w (φ i)‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_neg]
      have hzδ : z + -w (φ i) ∈ ball x d := by
        have hw := (lt_min_iff.mp (hnorm (φ i))).1
        unfold δ at hw hz
        exact mem_ball.mpr (by linarith [dist_triangle (z + -w (φ i)) z x, mem_ball.mp hz])
      exact (hiff (φ i) _ hzδ).mpr (by simpa using hz')
    · simp only [norm_neg]
      exact hzero.comp hφ.tendsto_atTop
    · simp only [norm_neg, smul_neg]
      exact hlim.neg

/-- A common direction of local segments through all nearby points of the frontier. -/
theorem frontier_direction {m n : ℕ} {r s : ℝ} (h : Admissible m n) (hr : 2 ≤ r) (hrs : r < s)
    (hall : AllInfinite m n r (closedUnion r)) (p : ℂ) (hx : x ∈ openUnion s) :
    ∃ v : ℂ, v ≠ 0 ∧ ∃ δ > (0 : ℝ), ∀ y ∈ frontier (closure (orbit m n s s p)) ∩ ball x δ,
      ∀ t : ℝ, |t| < δ → y + t • v ∈ frontier (closure (orbit m n s s p)) := by
  obtain ⟨d, hd, hsmall⟩ := localShifts_of_allInfinite h hr hrs hall hx
  refine frontier_direction_of_shifts ?_ hd
  intro ε hε
  obtain ⟨w, hw, he, hmove⟩ := hsmall ε hε
  refine ⟨w, hw, he, fun z hz ↦ ?_⟩
  have heq := CriticalRadius.orbit_eq_of_mem (hmove z hz)
  constructor
  · intro hz'
    rw [← CriticalRadius.orbit_eq_of_mem hz']
    exact hmove z hz
  · intro hz'
    rw [← CriticalRadius.orbit_eq_of_mem hz', heq]
    exact mem_orbit_self _ _ _ _ _

end TDCSG.Supercritical
