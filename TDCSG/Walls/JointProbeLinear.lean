/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.JointProbeWindow

/-!
# Linear probe depth from two directions on a pulled-back rim
-/

@[expose] public section

open Filter Metric TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Scan.SwapTranscript TDCSG.Five.EdgeTranscript
open scoped Topology ComplexConjugate

namespace TDCSG.Scan.JointProbe

local notation "r₅" => (5 / 2 : ℝ)

private theorem second_direction {c v : ℂ} {ρ : ℝ} (hv : ‖v‖ = r₅) (hf : ‖c + v‖ < ρ) :
    ∃ u : ℂ, ‖u‖ = r₅ ∧ ‖c + u‖ < ρ ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (y : ℂ) (d : ℝ), 0 < d →
        |(v * conj y).re| ≤ d → |(u * conj y).re| ≤ d → ‖y‖ ≤ K * d := by
  let z (t : ℝ) := (1 : ℂ) + t • Complex.I
  let u (t : ℝ) := ‖z t‖⁻¹ • (z t * v)
  have hz : z 0 = 1 := by simp [z]
  have hu : ContinuousAt (fun t ↦ ‖c + u t‖) 0 := by
    have : ‖z 0‖ ≠ 0 := by simp [hz]
    have h : ContinuousAt z 0 := by unfold z; fun_prop
    exact (continuousAt_const.add ((h.norm.inv₀ this).smul (h.mul continuousAt_const))).norm
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖c + u t‖ < ρ :=
    (hu.eventually (gt_mem_nhds (by simpa [u, hz] using hf))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht'⟩ := (he.and self_mem_nhdsWithin).exists
  change 0 < t at ht'
  have hpos : 0 < ‖z t‖ := norm_pos_iff.mpr fun e ↦ by
    have := congrArg Complex.re e
    simp [z] at this
  refine ⟨u t, ?_, ht, 1 + (1 + ‖z t‖) / t, by positivity, fun y d hd hy hu' ↦ ?_⟩
  · rw [show u t = _ from rfl, norm_smul_of_nonneg (by positivity), norm_mul, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul, hv]
  let p := v * conj y
  have hrow : ‖z t‖ * (u t * conj y).re = p.re - t * p.im := by
    calc
      _ = ((‖z t‖ • u t) * conj y).re := by
        conv_rhs => rw [smul_mul_assoc, Complex.smul_re, smul_eq_mul]
      _ = (z t * p).re := by
        unfold u p
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, mul_assoc]
      _ = _ := by rw [show z t = 1 + t • Complex.I from rfl, add_mul, one_mul, smul_mul_assoc,
        Complex.add_re, Complex.smul_re, Complex.I_mul_re, smul_eq_mul]; ring
  have hi : |p.im| ≤ (1 + ‖z t‖) / t * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht',
      show |p.im| * t = |p.im * t| by rw [abs_mul, abs_of_pos ht'], abs_le]
    change |p.re| ≤ d at hy
    obtain ⟨h₁, h₂⟩ := abs_le.mp hy
    obtain ⟨h₃, h₄⟩ := abs_le.mp hu'
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₃ hpos.le,
      mul_le_mul_of_nonneg_left h₄ hpos.le]
  have hh : ‖p‖ ≤ d + (1 + ‖z t‖) / t * d :=
    (Complex.norm_le_abs_re_add_abs_im p).trans (add_le_add hy hi)
  unfold p at hh
  rw [norm_mul, Complex.norm_conj, hv] at hh
  linarith [norm_nonneg y]

private theorem matching_translates {q : List Letter} {c : ℂ} {ρ : ℝ}
    (hq : ∀ x : ℂ, ‖x‖ < ρ → ∀ y, bits 5 r₅ q x = bits 5 r₅ q y →
      (dist x c ≤ r₅ ↔ dist y c ≤ r₅))
    {n : ℕ} {a : Label} (ha : weight a = 0) (hx : 2 * proj a ∈ depthImage r₅ n)
    (hf : ‖2 * proj a‖ < ρ) (hm : dist (2 * proj a) c ≤ r₅)
    {y : ℂ} (hy : Same 5 r₅ (n + q.length) 0 y) :
    dist (2 * proj a + y) c ≤ r₅ := by
  obtain ⟨w, hw, he, ht⟩ := net_translation ha hx
  obtain ⟨hp, hs⟩ := bits_append_eq (hy (w ++ q) (by simpa using hw))
  rw [he, ht _ hp] at hs
  exact (hq _ hf _ hs).mp hm

private theorem projected_bound {q : List Letter} {c v : ℂ} {ρ D : ℝ}
    (hq : ∀ x : ℂ, ‖x‖ < ρ → ∀ y, bits 5 r₅ q x = bits 5 r₅ q y →
      (dist x c ≤ r₅ ↔ dist y c ≤ r₅))
    (hv : ‖v‖ = r₅) (hf : ‖c + v‖ < ρ) (hD : 0 < D)
    (hnet : ∀ᶠ n : ℕ in atTop, ∀ x : ℂ, ‖x‖ ≤ ρ →
      ∃ a : Label, weight a = 0 ∧ 2 * proj a ∈ depthImage r₅ n ∧
        dist x (2 * proj a) ≤ D / n) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℂ, Same 5 r₅ (n + q.length) 0 y →
      |(v * conj y).re| ≤ 20 * (D / n) := by
  have ht : Tendsto (fun n : ℕ ↦ D / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hnet, ht.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    ht.eventually_lt_const (show 0 < (ρ - ‖c + v‖) / 4 by linarith),
    eventually_gt_atTop 0] with n hn h₁ h₂ hn' y hy
  let d := D / (n : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let x := c + (1 - d) • v
  have hclose : dist (c + v) x = d * r₅ := by
    rw [dist_eq_norm, show c + v - x = d • v by unfold x; rw [sub_smul, one_smul]; abel,
      norm_smul_of_nonneg hd.le, hv]
  have hbound : ‖x‖ + d < ρ := by
    rw [dist_comm, dist_eq_norm] at hclose
    change d < _ at h₂
    linarith [norm_sub_norm_le x (c + v)]
  obtain ⟨a, ha, hx, hax⟩ := hn x (by linarith)
  let b := 2 * proj a
  change dist x b ≤ d at hax
  have hfit : ‖b‖ < ρ := by
    rw [dist_comm, dist_eq_norm] at hax
    linarith [norm_sub_norm_le b x]
  have hmem : dist b c ≤ r₅ := by
    have he : dist x c = (1 - d) * r₅ := by
      unfold x
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg (sub_nonneg.mpr h₁.le), hv]
    rw [dist_comm] at hax
    linarith [dist_triangle b x c]
  have hproj {z : ℂ} (hz : Same 5 r₅ (n + q.length) 0 z) :
      (v * conj z).re ≤ 20 * d := by
    have hm : dist (b + z) c ≤ r₅ := matching_translates hq ha hx hfit hmem hz
    have he : ‖v + z‖ ≤ r₅ + 4 * d := by
      have hh := dist_triangle (c + v + z) (b + z) c
      rw [dist_add_right, dist_eq_norm (c + v + z) c,
        show c + v + z - c = v + z by abel] at hh
      linarith [dist_triangle (c + v) x b]
    have hh := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr he
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq, hv] at hh
    change d < 1 at h₁
    nlinarith [Complex.normSq_nonneg z]
  have hneg : Same 5 r₅ (n + q.length) 0 (-y) := by
    intro w hw
    rw [← bits_swap_neg (x := (0 : ℂ)), ← bits_swap_neg (x := -y), neg_zero, neg_neg]
    exact hy (swap w) (by simpa using hw)
  have hnz := hproj hneg
  rw [map_neg, mul_neg, Complex.neg_re] at hnz
  exact abs_le.mpr ⟨by change -(20 * d) ≤ _; linarith, hproj hy⟩

/-- At the seed, matching all records up to a fixed overhead plus depth
`n` forces an arbitrary competitor within distance `A / n`. -/
theorem seed_resolution :
    ∃ (A : ℝ) (b : ℕ), 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ y : ℂ, Same 5 r₅ (n + b) 0 y → ‖y‖ ≤ A / n := by
  obtain ⟨ρ, hp, hr⟩ := exists_between (sub_pos.mpr criticalRadius_lt_five_halves)
  obtain ⟨q, c, hc, hq⟩ := cutting_disk hp hr
  have hc₀ : 0 < ‖c‖ := by linarith [(abs_lt.mp hc).1,
    show 0 ≤ criticalRadius 5 by rw [criticalRadius_five]; positivity]
  let v := -(r₅ / ‖c‖) • c
  have hv : ‖v‖ = r₅ := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), div_mul_cancel₀ _ hc₀.ne']
  have hf : ‖c + v‖ < ρ := by
    rw [show c + v = (1 - r₅ / ‖c‖) • c by
      unfold v; rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg],
      norm_smul, Real.norm_eq_abs, ← abs_of_pos hc₀, ← abs_mul, sub_mul, one_mul,
      abs_of_pos hc₀, div_mul_cancel₀ _ hc₀.ne']
    exact hc
  obtain ⟨u, hu, hu', K, hK, hk⟩ := second_direction hv hf
  obtain ⟨D, hD, hnet⟩ := depthImage_coverage hp.le hr
  refine ⟨K * (20 * D), q.length, by positivity, ?_⟩
  filter_upwards [projected_bound hq hv hf hD hnet, projected_bound hq hu hu' hD hnet,
    eventually_gt_atTop 0] with n hn hn' hn₀ y hy
  rw [mul_div_assoc, mul_div_assoc]
  exact hk y _ (by positivity) (hn y hy) (hn' y hy)

/-- Linear depth separates the entire bounded arrival set. The multiplicative
constant is existential and independent of its cardinality. -/
theorem linear_depth :
    ∃ C : ℕ, ∀ L : ℕ, ∀ x ∈ depthImage r₅ L, ∀ y ∈ depthImage r₅ L,
      Same 5 r₅ (C * L) x y → x = y := by
  obtain ⟨A, b, hA, ht⟩ := seed_resolution
  obtain ⟨N, hn⟩ := eventually_atTop.mp ht
  obtain ⟨K, hk⟩ := exists_nat_gt (2 * A / shortChord)
  let M := max N K
  have hs := shortChord_pos
  have hM : 2 * A < (M : ℝ) * shortChord :=
    (div_lt_iff₀ hs).mp (hk.trans_le (by exact_mod_cast le_max_right N K))
  refine ⟨1 + M + b, fun L x hx y hy he ↦ ?_⟩
  by_contra hne
  have hsep := depthImage_separation hx hy hne
  have hL : 0 < L := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hsep
    linarith
  have hM₀ : 0 < M := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hM
    linarith
  obtain ⟨w, hw, hxo⟩ := hx
  have hr : applyWord 5 r₅ (undo w) x = 0 := hxo ▸ apply_undo 5 r₅ w 0
  have hl : (undo w).length + (M * L + b) ≤ (1 + M + b) * L := by
    rw [length_undo, Nat.add_mul, Nat.add_mul, one_mul]
    have := Nat.le_mul_of_pos_right b hL
    omega
  have hh : Same 5 r₅ (M * L + b) 0 (applyWord 5 r₅ (undo w) y) := by
    intro u hu
    have hf := (bits_append_eq (he (undo w ++ u) (by rw [List.length_append]; omega))).2
    rwa [hr] at hf
  have hbound := hn (M * L) ((le_max_left N K).trans (Nat.le_mul_of_pos_right M hL)) _ hh
  have hd := Scan.dist_eq (he (undo w) (by omega))
  rw [hr, dist_zero_left] at hd
  rw [hd, Nat.cast_mul, le_div_iff₀ (by positivity)] at hbound
  nlinarith [mul_le_mul_of_nonneg_left hsep (Nat.cast_nonneg (α := ℝ) M)]

end TDCSG.Scan.JointProbe

end
