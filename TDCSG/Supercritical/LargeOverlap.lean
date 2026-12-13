/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.FirstRadius
public import TDCSG.Supercritical.LargeLocal
public import TDCSG.Supercritical.LargeOverlapTransfer
import TDCSG.Supercritical.LargeOverlapGeometry
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Large orders separate the overlap and union thresholds

For orders at least 110, every orbit from the union is dense at radius two, whereas
every orbit from the overlap is already infinite at one plus 110 divided by the smaller
order. Thus the infimum for universal infinitude on the overlap tends to one, even for
unrelated orders. The argument does not require monotonicity on the growing overlap.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.Supercritical

/-- Infimum of the positive radii giving every seed in the closed overlap infinite orbit. -/
noncomputable def overlapSuperRadius (m n : ℕ) : ℝ :=
  sInf (positiveRadii (AllInfinite m n) overlap)

variable {m n : ℕ} {r : ℝ}

theorem admissible_of_seven_le (hm : 7 ≤ m) (hn : 7 ≤ n) : Admissible m n := by
  refine ⟨by omega, by omega, ?_⟩
  have hl := hm.trans (Nat.le_lcm_left m (show 0 < n by omega))
  simp
  omega

private theorem margin {k : ℕ} {x : ℂ}
    (hx : ‖x‖ < 10 / (k : ℝ)) (hr : 1 + 110 / (k : ℝ) ≤ r) :
    ‖x‖ + 1 + 100 / (k : ℝ) < r := by
  linarith [show 10 / (k : ℝ) + 100 / k = 110 / k by ring]

/-- Two powers bring every overlap seed within the margin for local infinitude. -/
theorem allInfinite_overlap_of_large_orders_of_le_two (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hr : 1 + 110 / (min m n : ℕ) ≤ r) (hr' : r ≤ 2) :
    AllInfinite m n r (overlap r) := by
  have h₁ : 1 ≤ r := by linarith [show (0 : ℝ) ≤ 110 / (min m n : ℕ) by positivity]
  refine ⟨⟨0, by simp [overlap, leftDisk, rightDisk, leftCenter, rightCenter, h₁]⟩,
    fun p hp ↦ ?_⟩
  have he : 1 + 7 / (min m n : ℕ) ≤ r := by
    refine le_trans ?_ hr
    gcongr
    norm_num
  obtain ⟨x, hx, hx'⟩ := orbit_meets_central_ball (by omega) (by omega) he hr' hp
  rw [← CriticalRadius.orbit_eq_of_mem hx]
  exact infinite_orbit_of_large_orders_of_lt hm hn (margin hx' hr)

private theorem below_two (hm : 111 ≤ m) (hn : 111 ≤ n) :
    1 + 110 / (min m n : ℕ) < (2 : ℝ) := by
  have hk : (110 : ℝ) < (min m n : ℕ) := by exact_mod_cast (show 110 < min m n by omega)
  linarith [(div_lt_one (by linarith : (0 : ℝ) < (min m n : ℕ))).mpr hk]

/-- For large orders, the fixed-centre obstruction to universal density is sharp.
The endpoint is included. -/
theorem allDense_two_of_large_orders (hm : 110 ≤ m) (hn : 110 ≤ n) :
    AllDense m n 2 (closedUnion 2) := by
  apply allDense_two_of_central_ball (by omega)
  intro x y hx hy
  have hk : (110 : ℝ) ≤ (min m n : ℕ) := by exact_mod_cast le_min hm hn
  have hr : 1 + 110 / (min m n : ℕ) ≤ (2 : ℝ) := by
    linarith [(div_le_one (by linarith : (0 : ℝ) < (min m n : ℕ))).mpr hk]
  exact mem_closure_orbit_of_large_orders (by omega) (by omega)
    (margin hx hr) (margin hy hr)

/-- Every orbit from the union is infinite precisely from radius two onward. -/
theorem superRadius_eq_two_of_large_orders (hm : 110 ≤ m) (hn : 110 ≤ n) :
    superRadius m n = 2 := by
  have h : Admissible m n := admissible_of_seven_le (by omega) (by omega)
  exact le_antisymm ((allInfinite_closedUnion_iff h).mp
    ((allDense_two_of_large_orders hm hn).allInfinite (by norm_num))) (two_le_superRadius h)

/-- One dense orbit and universal density have the same exact test in all three domains. -/
theorem density_iff_of_large_orders (hm : 110 ≤ m) (hn : 110 ≤ n) (hr : 0 < r)
    (D : Set ℂ) (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    (HasDense m n r D ↔ 2 ≤ r) ∧ (AllDense m n r D ↔ 2 ≤ r) := by
  have hd (h : 2 ≤ r) : AllDense m n r D := by
    have ha := (allDense_two_of_large_orders hm hn).mono_radius
      (by omega) (by omega) (by omega) le_rfl h
    rcases hD with rfl | rfl | rfl
    exacts [ha, (allDense_openUnion_iff_closedUnion hr).mpr ha,
      (allDense_overlap_iff_closedUnion hr).mpr ha]
  have he (h : AllDense m n r D) : HasDense m n r D := by
    obtain ⟨p, hp⟩ := h.1
    exact ⟨p, hp, h.2 p hp⟩
  have hb (h : HasDense m n r D) := two_le_of_allInfinite (h.allInfinite hr)
  exact ⟨⟨hb, he ∘ hd⟩, ⟨hb ∘ he, hd⟩⟩

/-- Every overlap seed has infinite orbit at and above the explicit bound. -/
theorem allInfinite_overlap_of_large_orders (hm : 110 ≤ m) (hn : 110 ≤ n)
    (hr : 1 + 110 / (min m n : ℕ) ≤ r) : AllInfinite m n r (overlap r) := by
  rcases le_total r 2 with h | h
  · exact allInfinite_overlap_of_large_orders_of_le_two (by omega) (by omega) hr h
  · have hr' : 0 < r := by linarith
    exact ((density_iff_of_large_orders hm hn hr' _ (.inr (.inr rfl))).2.mpr h).allInfinite hr'

/-- Infinitude of every overlap orbit implies existence of an infinite orbit in the union. -/
theorem firstRadius_le_overlapSuperRadius (h : Admissible m n) :
    firstRadius m n ≤ overlapSuperRadius m n := by
  obtain ⟨⟨p, hp⟩, hall⟩ := allInfinite_overlap_sInf h
  exact (hasInfinite_overlap_iff_closedUnion.trans (hasInfinite_iff_firstRadius_le h)).mp
    ⟨p, hp, hall p hp⟩

/-- The overlap and union thresholds are strictly separated even for mixed orders. -/
theorem large_order_thresholds (hm : 111 ≤ m) (hn : 111 ≤ n) :
    1 < firstRadius m n ∧ firstRadius m n ≤ overlapSuperRadius m n ∧
    overlapSuperRadius m n ≤ 1 + 110 / (min m n : ℕ) ∧
    1 + 110 / (min m n : ℕ) < (2 : ℝ) ∧ superRadius m n = 2 := by
  have h : Admissible m n := admissible_of_seven_le (by omega) (by omega)
  have hm' : 110 ≤ m := by omega
  have hn' : 110 ≤ n := by omega
  exact ⟨one_lt_firstRadius h, firstRadius_le_overlapSuperRadius h,
    csInf_le bddBelow_positiveRadii
      ⟨by positivity, allInfinite_overlap_of_large_orders hm' hn' le_rfl⟩,
    below_two hm hn, superRadius_eq_two_of_large_orders hm' hn'⟩

/-- Requiring all overlap orbits to be infinite has strictly smaller infimum than
requiring all orbits in the union to be infinite. -/
theorem overlapSuperRadius_lt_superRadius (hm : 111 ≤ m) (hn : 111 ≤ n) :
    overlapSuperRadius m n < superRadius m n := by
  obtain ⟨_, _, hle, hlt, he⟩ := large_order_thresholds hm hn
  exact (hle.trans_lt hlt).trans_eq he.symm

private theorem tendsto_bound :
    Tendsto (fun k : ℕ × ℕ ↦ (1 : ℝ) + 110 / (min k.1 k.2 : ℕ)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ × ℕ ↦ min k.1 k.2) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (b, b)] with k hk
    exact le_min hk.1 hk.2
  have h' : Tendsto (fun k : ℕ × ℕ ↦ ((min k.1 k.2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h'.const_div_atTop 110)

/-- Each fixed radius above tangency works for all sufficiently large pairs of orders. -/
theorem eventually_allInfinite_overlap (hr : 1 < r) :
    ∀ᶠ k : ℕ × ℕ in atTop, AllInfinite k.1 k.2 r (overlap r) := by
  filter_upwards [eventually_ge_atTop (110, 110), tendsto_bound.eventually (gt_mem_nhds hr)]
    with k hk h
  exact allInfinite_overlap_of_large_orders hk.1 hk.2 (le_of_lt h)

/-- The overlap infimum tends to tangency as both orders increase independently. -/
theorem tendsto_overlapSuperRadius :
    Tendsto (fun k : ℕ × ℕ ↦ overlapSuperRadius k.1 k.2) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_bound
  · filter_upwards [eventually_ge_atTop (111, 111)] with k hk
    obtain ⟨h₁, h₂, _⟩ := large_order_thresholds hk.1 hk.2
    exact h₁.le.trans h₂
  · filter_upwards [eventually_ge_atTop (111, 111)] with k hk
    exact (large_order_thresholds hk.1 hk.2).2.2.1

/-- The first radius has the same limit, including along mixed-order pairs. -/
theorem tendsto_firstRadius :
    Tendsto (fun k : ℕ × ℕ ↦ firstRadius k.1 k.2) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_overlapSuperRadius
  · filter_upwards [eventually_ge_atTop (111, 111)] with k hk
    exact (large_order_thresholds hk.1 hk.2).1.le
  · filter_upwards [eventually_ge_atTop (111, 111)] with k hk
    exact (large_order_thresholds hk.1 hk.2).2.1

end TDCSG.Supercritical
