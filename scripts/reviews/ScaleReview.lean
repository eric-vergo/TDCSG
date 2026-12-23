/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream controls for the registered crop and phased mask estimates -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Metric Set
open TDCSG.Supercritical
open TDCSG.Walls TDCSG.Walls.AdaptiveRow TDCSG.Walls.LinearCrop
open TDCSG.Walls.MaskVariance

namespace ScaleReview

noncomputable section

/-- Uniform reciprocal bounds for the physical scale, with equality at one column on the left. -/
theorem tolerance_bounds {r : ℝ} {m : ℕ} (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) :
    1 / 288 ≤ (r + 1) * m * tolerance r m ∧ (r + 1) * m * tolerance r m < 1 / 192 := by
  have hr' : 0 < r + 1 := by linarith [two_lt_necklaceRadius_five.trans_le hr]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (r + 1) * m * tolerance r m = (m : ℝ) / (96 * (2 * (m : ℝ) + 1)) := by
    unfold tolerance step
    push_cast
    field_simp
    ring
  rw [he, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- The two one-column packets can be read precisely below their first contact. -/
theorem two_packets_iff {δ : ℝ} :
    (∃ read : ℂ → ℕ, ∀ i : Fin 2, ∀ z ∈ closedBall (seed i) δ, read z = i.val) ↔
      δ < 1 / 6 := by
  constructor
  · rintro ⟨read, h⟩
    have hh := packet_radius_lt (m := 1) (by decide) (read := read) h
    norm_num [step] at hh ⊢
    exact hh
  · intro hδ
    classical
    refine ⟨fun z ↦ if z ∈ closedBall (seed (0 : Fin 2)) δ then 0 else 1, ?_⟩
    intro i z hz
    fin_cases i
    · exact ite_eq_left hz
    · refine ite_eq_right fun h₀ ↦ ?_
      have hsep : dist (seed (0 : Fin 2)) (seed (1 : Fin 2)) = 1 / 3 := by
        norm_num [seed, step, dist_eq_norm, ← Complex.ofReal_neg, ← Complex.ofReal_sub,
          Complex.norm_real]
      have htri := dist_triangle (seed (0 : Fin 2)) z (seed (1 : Fin 2))
      rw [hsep, dist_comm (seed (0 : Fin 2)) z] at htri
      have hz₁ : dist z (seed (1 : Fin 2)) ≤ δ := mem_closedBall.mp hz
      linarith [mem_closedBall.mp h₀]

/-- For a single column, even the complement of one point can be erased after recentering. -/
theorem singleton_crop {r : ℝ} (hr : necklaceRadius 5 ≤ r) :
    ∃ u : Fin 1 → ℂ, InstalledInCrop r (closedBall (u 0) 0)ᶜ (u 0) 0 u ∧
      u 0 ∉ observation r (closedBall (u 0) 0)ᶜ (u 0) 0 (seed (0 : Fin 2)) ∧
      u 0 ∈ observation r (closedBall (u 0) 0)ᶜ (u 0) 0 (seed (1 : Fin 2)) := by
  obtain ⟨C, -, hi⟩ := install hr
  obtain ⟨a, -, ha⟩ := hi 1 (by decide) ∅ 0 (by simp)
  let u := TDCSG.Five.Label.internal ∘ a
  have h : InstalledInCrop r (closedBall (u 0) 0)ᶜ (u 0) 0 u :=
    ⟨fun j ↦ by have hj : j = 0 := Subsingleton.elim _ _; simp [hj], ha.2⟩
  have hz (i : Fin 2) : seed i ∈ closedBall (seed i) (2 * tolerance r 1) :=
    mem_closedBall_self (by positivity [tolerance_pos hr 1])
  refine ⟨u, h, ?_, ?_⟩
  · rw [h.mem_observation_iff 0 (hz 0) 0]
    decide
  · exact (h.mem_observation_iff 1 (hz 1) 0).mpr (by decide)

/-- Twelve center rows force a crop radius of at least thirteen sixths. -/
theorem six_columns {r N : ℝ} (hr : necklaceRadius 5 ≤ r) {E : Set ℂ} {c : ℂ}
    {u : Fin 6 → ℂ} (h : InstalledInCrop r E c N u) : (13 : ℝ) / 6 ≤ N := by
  have hcenter (i : Fin 12) (j : Fin 6) :
      u j ∈ StarModel.sample (seed i) 0 r ↔ TDCSG.Tiling.PatternSynthesis.row i j = true :=
    h.2 i _ (mem_closedBall_self (by positivity [tolerance_pos hr 6])) j
  have hl := crop_radius_ge_of_centers hr (m := 6) (by decide) hcenter (fun j ↦ (h.1 j).1)
  norm_num at hl
  linarith

/-- At the physical threshold all twelve packets work after a maximal erasure and a boundary offset. -/
theorem threshold_crop :
    let r := necklaceRadius 5
    ∃ N : ℝ, (13 : ℝ) / 6 ≤ N ∧
      ∃ u : Fin 6 → ℂ, Function.Injective u ∧
        let c : ℂ := 3 + Complex.I
        let E := (closedBall c N)ᶜ
        ∃ t : Tree E 4, t.Uses u ∧
          (∀ i : Fin 12, ∀ z ∈ closedBall (seed i) (tolerance r 6),
            ∀ e : ℂ, ‖e‖ ≤ tolerance r 6 →
            t.run (observation r E c N (z + e)) = i.val) ∧
          ¬ ∃ s : Tree E 3, s.Uses u ∧
            ∀ i : Fin 12, s.run (observation r E c N (seed i)) = i.val := by
  dsimp only
  let r := necklaceRadius 5
  let c : ℂ := 3 + Complex.I
  have hr : necklaceRadius 5 ≤ r := le_rfl
  obtain ⟨C, -, hC⟩ := install hr
  let N := C * (6 : ℝ)
  let E := (closedBall c N)ᶜ
  obtain ⟨a, -, ha⟩ := hC 6 (by decide) E c (by simp [E, N])
  have hm : 0 < (6 : ℕ) := by decide
  obtain ⟨t, ht, hreads⟩ := (ha.depth_iff hr hm (d := 4)).mpr (by decide)
  refine ⟨N, six_columns hr ha, _, ha.injective hr hm, t, ht,
    fun i z hz e he ↦ hreads i _ (add_mem_packet hz he), ?_⟩
  rintro ⟨s, hs, hs'⟩
  have hdepth := (ha.depth_iff hr hm (d := 3)).mp ⟨s, hs, fun i z hz ↦ ?_⟩
  · norm_num at hdepth
  · have same (k : ℕ) (v : Tree E k) (hv : v.Uses (TDCSG.Five.Label.internal ∘ a)) :
        v.run (observation r E c N z) = v.run (observation r E c N (seed i)) := by
      induction v with
      | leaf => rfl
      | node w hw yes no hy hn =>
        rw [Tree.Uses] at hv
        obtain ⟨j, rfl⟩ := hv.1
        have eq : (TDCSG.Five.Label.internal ∘ a) j ∈ observation r E c N z ↔
            (TDCSG.Five.Label.internal ∘ a) j ∈ observation r E c N (seed i) :=
          (ha.mem_observation_iff i hz j).trans
          (ha.mem_observation_iff i
            (mem_closedBall_self (by positivity [tolerance_pos hr 6])) j).symm
        by_cases h : (TDCSG.Five.Label.internal ∘ a) j ∈ observation r E c N z
        · simp only [Tree.run, h, eq.mp h, ite_true, hy hv.2.1]
        · simp only [Tree.run, h, mt eq.mpr h, ite_false, hn hv.2.2]
    exact (same 3 s hs).trans (hs' i)

/-- One translated crop works with distinct golden starts after every lower time cutoff. -/
theorem late_returns :
    let r := necklaceRadius 5
    let c : ℂ := 3 + Complex.I
    ∃ N : ℝ, (13 : ℝ) / 6 ≤ N ∧ ∃ k : ℕ, 0 < k ∧ ∃ u : Fin 6 → ℂ,
      InstalledInCrop r (closedBall c N)ᶜ c N u ∧
        ∀ L : ℕ, ∃ s : Fin 12 → ℕ, (∀ i, L ≤ s i) ∧ Function.Injective s ∧
          ∀ (i : Fin 12) (j : Fin 6),
            u j ∈ observation r (closedBall c N)ᶜ c N (seed i) ↔
              TDCSG.Physics.Fibonacci.record 0 (s i + j.val * k) = true := by
  dsimp only
  let r := necklaceRadius 5
  let c : ℂ := 3 + Complex.I
  obtain ⟨C, -, hC⟩ := common_table (r := r) le_rfl
  let N := C * (6 : ℝ)
  let E := (closedBall c N)ᶜ
  obtain ⟨k, hk, -, hs⟩ := hC 6 (by decide)
  obtain ⟨u, hu, ht⟩ := hs E c (by simp [E, N])
  refine ⟨N, six_columns le_rfl hu, k, hk, u, hu, fun L ↦ ?_⟩
  obtain ⟨s, hsL, hs'⟩ := ht L
  have hz (i : Fin 12) : seed i ∈ closedBall (seed i) (2 * tolerance r 6) :=
    mem_closedBall_self (by positivity [tolerance_pos (r := r) le_rfl 6])
  have hread (i : Fin 12) (j : Fin 6) := (hs' i _ (hz i) j).1
  refine ⟨s, hsL, fun i l he ↦ ?_, hread⟩
  apply TDCSG.Tiling.PatternSynthesis.row_injective 6
  funext j
  have hb (i : Fin 12) := (hu.mem_observation_iff i (hz i) j).symm.trans (hread i j)
  have hbool := hb i
  rw [he] at hbool
  have hiff := hbool.trans (hb l).symm
  cases hi : TDCSG.Tiling.PatternSynthesis.row i j <;>
    cases hl : TDCSG.Tiling.PatternSynthesis.row l j <;> simp_all

private def spike (z : ℂ) : ℂ := if z = 0 then 1 else 0

private theorem spike_summable : Summable spike :=
  summable_of_ne_finset_zero (s := ({0} : Finset ℂ)) (by simp [spike])

private theorem spike_mass : (∑' z, ‖spike z‖) = 1 := by
  rw [tsum_eq_single 0]
  · simp [spike]
  · intro z hz
    simp [spike, hz]

private def quarterStep : Step := ⟨Complex.I, Complex.I, Complex.norm_I⟩

private def stay : Step := ⟨0, 1, norm_one⟩

/-- A unit imaginary displacement and phase force attainment of the primitive budget on two sites. -/
theorem phased_primitive_endpoints :
    ∃ f : ℂ → ℂ, grad quarterStep f = spike ∧ (∀ x, ‖f x‖ ≤ 1 / 2) ∧
      max ‖f 0‖ ‖f Complex.I‖ = 1 / 2 := by
  obtain ⟨f, hg, hf⟩ :=
    primitive quarterStep Complex.I_ne_zero spike_summable spike_mass.le
  have hg₀ := congrFun hg 0
  simp only [grad, quarterStep, zero_add, spike, ite_true] at hg₀
  have htri := norm_sub_le (f 0) (Complex.I * f Complex.I)
  rw [hg₀, norm_one, norm_mul, Complex.norm_I, one_mul] at htri
  have hmax₀ := le_max_left ‖f 0‖ ‖f Complex.I‖
  have hmax₁ := le_max_right ‖f 0‖ ‖f Complex.I‖
  exact ⟨f, hg, hf, le_antisymm (max_le (hf 0) (hf _)) (by linarith)⟩

/-- The nonzero step may come last, including at zero error for the balanced estimate. -/
theorem stationary_last_shift {c : ℂ → ℂ} (hc : Summable c)
    (h : walk stay stay quarterStep c = c) : c = 0 := by
  funext x
  have hm : (∑' z, ‖c z‖) ≤ ∑' z, ‖c z‖ := le_rfl
  have hx := criterion stay stay quarterStep (Or.inr (Or.inr Complex.I_ne_zero)) hc hm
    (f := 0) (g := 0) (h := 0) (δ := 0)
    (by simp) (by simp) (by simp) (fun z ↦ by rw [h]; simp [grad]) x
  simp only [zero_mul, mul_zero, Pi.zero_apply] at hx ⊢
  exact norm_eq_zero.mp (by nlinarith)

/-- With all three shifts zero and phases one, a unit-mass spike is stationary. -/
theorem zero_shifts_obstruction :
    Summable spike ∧ (∑' z, ‖spike z‖) = 1 ∧ walk stay stay stay spike = spike ∧ ‖spike 0‖ = 1 := by
  refine ⟨spike_summable, spike_mass, ?_, by simp [spike]⟩
  funext x
  simp only [walk, stay, add_zero, one_mul]
  ring

/-- A repeated tap can cancel even with nonzero coefficients and a noncollinear phase. -/
theorem phased_repeated_tap :
    ∀ z, ‖2 * spike z + (2 * Complex.I) * spike (z - 1) +
      (-(2 * Complex.I)) * spike (z - 1)‖ ≤ 2 := by
  intro z
  rw [show 2 * spike z + (2 * Complex.I) * spike (z - 1) +
    (-(2 * Complex.I)) * spike (z - 1) = 2 * spike z by ring, norm_mul]
  by_cases hz : z = 0 <;> simp [spike, hz]

/-- The public estimate accepts the repeated phased tap with a non-unit common modulus. -/
theorem repeated_tap_estimate : (2 : ℝ) * ‖spike 0‖ ^ 2 ≤ 16 * 2 * 1 := by
  have h := equal (a := 0) (b := 1) (d := 1)
    (u := 2) (v := 2 * Complex.I) (w := -(2 * Complex.I)) (by norm_num)
    (by simp) (by simp) spike_summable spike_mass.le
    (ε := 2) (fun z ↦ by simpa only [sub_zero] using phased_repeated_tap z) 0
  simpa using h

/-- The matching-modulus hypothesis excludes a fixed three-tap second difference. -/
theorem unequal_tap_obstruction (K : ℝ) (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖c z - 2 * c (z - 1) + c (z - 2)‖ ≤ ε) ∧
      K * ε < ‖c 0‖ ^ 2 := by
  obtain ⟨c, ε, hfin, hc, hm, he, hl⟩ := MaskPower.lower (n := 2) (p := 2) le_rfl hK
  refine ⟨c, ε, hfin, hc, hm, fun z ↦ ?_, hl⟩
  classical
  have ht : MaskPower.taps 2 = ({0, 1, 2} : Finset ℂ) := by
    rw [MaskPower.taps, show Finset.range (2 + 1) = ({0, 1, 2} : Finset ℕ) by decide]
    simp
  have ha : (0 : ℂ) ∉ ({1, 2} : Finset ℂ) := by norm_num
  have hb : (1 : ℂ) ≠ 2 := by norm_num
  specialize he z
  rw [ht, MaskPower.mask, Finset.sum_insert ha, Finset.sum_pair hb] at he
  norm_num [MaskPower.weight, sub_eq_add_neg, ← add_assoc] at he ⊢
  exact he

end

#print axioms TDCSG.Walls.LinearCrop.install
#print axioms TDCSG.Walls.LinearCrop.common_table
#print axioms TDCSG.Walls.LinearCrop.packet_radius_lt
#print axioms TDCSG.Walls.LinearCrop.crop_radius_ge_of_centers
#print axioms TDCSG.Walls.MaskVariance.primitive
#print axioms TDCSG.Walls.MaskVariance.smoothing
#print axioms TDCSG.Walls.MaskVariance.criterion
#print axioms TDCSG.Walls.MaskVariance.equal
#print axioms TDCSG.Walls.MaskVariance.power_iff
#print axioms threshold_crop
#print axioms singleton_crop
#print axioms late_returns
#print axioms phased_primitive_endpoints
#print axioms stationary_last_shift
#print axioms repeated_tap_estimate
#print axioms unequal_tap_obstruction

end ScaleReview
