/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ChartMarginPatch
import TDCSG.Walls.OrbitRowBasic

/-!
# A uniform strict margin for fivefold windows

The compact parameters are the lower radius, radius increment, translation
length and direction. At coincidence the last coordinate still records
the direction from which the two offsets approach each other.
-/

public section

open Filter Metric Set TDCSG.CriticalRadius TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel
open scoped Topology RealInnerProductSpace

namespace TDCSG.Walls.ChartMargin

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

private abbrev Params := ℝ × ℝ × ℝ × ℂ

private def Separates (κ : ℝ) (q : Params) : Prop :=
  let (s, δ, h, v) := q
  let d := κ * min 1 (δ + h)
  0 ≤ δ → 0 ≤ h → 0 < δ + h →
    ∃ w, T w < s + δ - d ∧ s + d < T (w + h • v)

variable {s δ h κ κ' : ℝ} {v : ℂ}

private theorem Separates.mono {q : Params} (he : Separates κ q) (hk : κ' ≤ κ) :
    Separates κ' q := by
  obtain ⟨s, δ, h, v⟩ := q
  intro hδ hh hpos
  obtain ⟨w, hw, hw'⟩ := he hδ hh hpos
  have hle := mul_le_mul_of_nonneg_right hk (le_min zero_le_one hpos.le)
  exact ⟨w, by linarith, by linarith⟩

private theorem unit_patch (hs : R < s) (hv : ‖v‖ = 1) :
    ∃ c n : ℂ, ‖n‖ = 1 ∧ 0 < ⟪n, v⟫ ∧
      ∀ᶠ z in 𝓝 (c + s • n), T z = dist z c := by
  obtain ⟨p, c, hp, hv', hloc⟩ := exists_patch hs hv
  have hs₀ := (zero_lt_one.trans_le (one_le_criticalRadius five_radii)).trans hs
  have hn : ‖p - c‖ = s := by rw [← dist_eq_norm, ← hloc.self_of_nhds, hp]
  refine ⟨c, s⁻¹ • (p - c), ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs₀), hn,
      inv_mul_cancel₀ hs₀.ne']
  · rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hs₀) hv'
  · rwa [smul_inv_smul₀ hs₀.ne', add_sub_cancel]

private theorem near_equal (hs : R < s) (hv : ‖v‖ = 1) :
    ∃ κ > (0 : ℝ), ∀ᶠ q in 𝓝 (s, (0 : ℝ), (0 : ℝ), v), Separates κ q := by
  obtain ⟨c, n, hn, hv', hloc⟩ := unit_patch hs hv
  obtain ⟨κ, hk, hk'⟩ := exists_between (show 0 < min 1 ⟪n, v⟫ / 4 by positivity)
  obtain ⟨hk₁, hkv⟩ := lt_min_iff.mp ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hk')
  let q₀ : Params := (s, 0, 0, v)
  let t (q : Params) := q.1 + q.2.1 - 2 * κ * (q.2.1 + q.2.2.1)
  let f (q : Params) := c + t q • n
  let g (q : Params) := f q + q.2.2.1 • q.2.2.2
  have ht : Continuous t := by unfold t; fun_prop
  have hf : Continuous f := continuous_const.add (ht.smul continuous_const)
  have hg : Continuous g := hf.add (continuous_snd.snd.fst.smul continuous_snd.snd.snd)
  have htf : Tendsto f (𝓝 q₀) (𝓝 (c + s • n)) := by simpa [q₀, f, t] using hf.tendsto q₀
  have htg : Tendsto g (𝓝 q₀) (𝓝 (c + s • n)) := by simpa [q₀, g, f, t] using hg.tendsto q₀
  have ht₀ : 0 < t q₀ := by
    simpa [t, q₀] using (zero_lt_one.trans_le (one_le_criticalRadius five_radii)).trans hs
  have hc : Continuous (fun q : Params ↦ ⟪n, q.2.2.2⟫) :=
    continuous_const.inner continuous_snd.snd.snd
  have hdot : ∀ᶠ q : Params in 𝓝 q₀, κ * 4 < ⟪n, q.2.2.2⟫ :=
    (isOpen_lt (continuous_const (y := κ * 4)) hc).eventually_mem (x := q₀) hkv
  refine ⟨κ, hk, ?_⟩
  filter_upwards [htf.eventually hloc, htg.eventually hloc, hdot,
    (isOpen_lt continuous_const ht).eventually_mem ht₀] with q h₁ h₂ hvq htq
  obtain ⟨s, δ, h, v⟩ := q
  let u := t (s, δ, h, v)
  change 0 < u at htq
  change κ * 4 < ⟪n, v⟫ at hvq
  intro hδ hh hpos
  have hcost : T (c + u • n) = u := by
    change T (c + u • n) = dist (c + u • n) c at h₁
    rw [h₁, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htq,
      hn, mul_one]
  have hshift : u + h * ⟪n, v⟫ ≤ T (c + u • n + h • v) := by
    change T (c + u • n + h • v) = dist (c + u • n + h • v) c at h₂
    rw [h₂, dist_eq_norm, add_assoc, add_sub_cancel_left]
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, one_mul] using real_inner_le_norm n (u • n + h • v)
  have he : u = s + δ - 2 * κ * (δ + h) := rfl
  have hle := mul_le_mul_of_nonneg_left (min_le_right 1 (δ + h)) hk.le
  have hpos' := mul_pos hk hpos
  refine ⟨c + u • n, ?_, lt_of_lt_of_le ?_ hshift⟩
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hvq.le hh,
      mul_le_mul_of_nonneg_right hk₁.le hδ]

private theorem near_distinct (hs : R < s) (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hv : ‖v‖ = 1)
    (hp : 0 < δ + h) :
    ∃ κ > (0 : ℝ), ∀ᶠ q in 𝓝 (s, δ, h, v), Separates κ q := by
  have hne : (s + δ, h • v) ≠ (s, (0 : ℂ)) := by
    intro he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have hn := congrArg norm h₂
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, hv, mul_one, norm_zero] at hn
    linarith
  obtain ⟨_, -, hd⟩ := relativelyDense_strict hs (le_add_of_nonneg_right hδ) hne
  obtain ⟨_, ⟨a, -, -, h₁, h₂⟩, -⟩ := hd 0
  let w := 2 * proj a - h • v
  have hw : T w < s + δ := h₁
  have hw' : s < T (w + h • v) := by simpa [w] using h₂
  obtain ⟨κ, hk, hk'⟩ := exists_between (lt_min (sub_pos.mpr hw) (sub_pos.mpr hw'))
  let q₀ := (s, δ, h, v)
  have hc : Continuous (fun q : Params ↦ T (w + q.2.2.1 • q.2.2.2)) :=
    continuous_threshold.comp (continuous_const.add
      (continuous_snd.snd.fst.smul continuous_snd.snd.snd))
  have h₃ : ∀ᶠ q : Params in 𝓝 q₀, T w < q.1 + q.2.1 - κ := by
    apply (isOpen_lt continuous_const
      ((continuous_fst.add continuous_snd.fst).sub continuous_const)).eventually_mem
    change T w < s + δ - κ
    linarith [(lt_min_iff.mp hk').1]
  have h₄ : ∀ᶠ q : Params in 𝓝 q₀, q.1 + κ < T (w + q.2.2.1 • q.2.2.2) := by
    apply (isOpen_lt (continuous_fst.add continuous_const) hc).eventually_mem
    change s + κ < T (w + h • v)
    linarith [(lt_min_iff.mp hk').2]
  refine ⟨κ, hk, ?_⟩
  filter_upwards [h₃, h₄] with q h₃' h₄'
  obtain ⟨s, δ, h, v⟩ := q
  change T w < s + δ - κ at h₃'
  change s + κ < T (w + h • v) at h₄'
  intro _ _ _
  have hle := mul_le_mul_of_nonneg_left (min_le_left 1 (δ + h)) hk.le
  exact ⟨w, by linarith, by linarith⟩

private theorem uniform {a b : ℝ} (ha : R < a) :
    ∃ κ > (0 : ℝ), ∀ q ∈ Icc a b ×ˢ Icc 0 (b - a) ×ˢ Icc 0 (b + 2) ×ˢ sphere (0 : ℂ) 1,
      Separates κ q := by
  let K := Icc a b ×ˢ Icc 0 (b - a) ×ˢ Icc 0 (b + 2) ×ˢ sphere (0 : ℂ) 1
  have hc : IsCompact K := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere ..)))
  refine hc.induction_on (p := fun S ↦ ∃ κ > (0 : ℝ), ∀ q ∈ S, Separates κ q)
    ⟨1, one_pos, fun _ h ↦ h.elim⟩ ?_ ?_ ?_
  · rintro S U h ⟨κ, hk, hw⟩
    exact ⟨κ, hk, fun q hq ↦ hw q (h hq)⟩
  · rintro S U ⟨κ, hk, hs⟩ ⟨κ', hk', hu⟩
    refine ⟨min κ κ', lt_min hk hk', fun q hq ↦ ?_⟩
    rcases hq with h | h
    · exact (hs q h).mono (min_le_left ..)
    · exact (hu q h).mono (min_le_right ..)
  · rintro ⟨s, δ, h, v⟩ ⟨hs, hδ, hh, hv⟩
    have hs' := ha.trans_le hs.1
    have hv' : ‖v‖ = 1 := by simpa using hv
    have hlocal : ∃ κ > (0 : ℝ), ∀ᶠ q in 𝓝 (s, δ, h, v), Separates κ q := by
      rcases lt_or_ge 0 (δ + h) with hp | hp
      · exact near_distinct hs' hδ.1 hh.1 hv' hp
      have he : δ = 0 := by linarith [hδ.1, hh.1]
      have he' : h = 0 := by linarith [hδ.1, hh.1]
      rw [he, he']
      exact near_equal hs' hv'
    obtain ⟨κ, hk, hκ⟩ := hlocal
    exact ⟨{q | Separates κ q}, mem_nhdsWithin_of_mem_nhds hκ, κ, hk, fun _ h ↦ h⟩

private theorem direction (x y : ℂ) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ dist x y • v = x - y := by
  by_cases he : x = y
  · exact ⟨1, norm_one, by simp [he]⟩
  have hn := (dist_pos.mpr he).ne'
  refine ⟨(dist x y)⁻¹ • (x - y), ?_, smul_inv_smul₀ hn _⟩
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, ← dist_eq_norm,
    inv_mul_cancel₀ hn]

/-- A strict separating point with clearance proportional to the truncated
sum of the change in radius and the shift of the physical offset. -/
theorem exists_margin (a b : ℝ) (ha : R < a) :
    ∃ κ > (0 : ℝ), ∀ r s : ℝ, s ∈ Icc a b → r ∈ Icc s b → ∀ x y : ℂ, (r, x) ≠ (s, y) →
      let d := κ * min 1 (r - s + dist x y)
      ∃ z : ℂ, T (z - x) < r - d ∧ s + d < T (z - y) := by
  obtain ⟨κ, hκ, hu⟩ := uniform (b := b) ha
  obtain ⟨k, hk, hk'⟩ := exists_between (lt_min (lt_min hκ one_pos) (sub_pos.mpr ha))
  obtain ⟨hkk, hk₁⟩ := lt_min_iff.mp (lt_min_iff.mp hk').1
  have hka := (lt_min_iff.mp hk').2
  refine ⟨k, hk, fun r s hs hr x y hne ↦ ?_⟩
  have hδ := sub_nonneg.mpr hr.1
  have hp : 0 < r - s + dist x y := by
    rcases hr.1.eq_or_lt with h | h
    · exact add_pos_of_nonneg_of_pos hδ (dist_pos.mpr fun he ↦ hne (Prod.ext h.symm he))
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) dist_nonneg
  rcases le_or_gt (dist x y) (b + 2) with h | h
  · obtain ⟨v, hv, he⟩ := direction x y
    have hm := hu (s, r - s, dist x y, v)
      ⟨hs, ⟨hδ, sub_le_sub hr.2 hs.1⟩, ⟨dist_nonneg, h⟩, by simpa using hv⟩
    obtain ⟨w, hw, hw'⟩ := hm.mono hkk.le hδ dist_nonneg hp
    rw [add_sub_cancel] at hw
    rw [he, ← add_sub_assoc] at hw'
    exact ⟨w + x, by rwa [add_sub_cancel_right], hw'⟩
  · have hle := mul_le_mul_of_nonneg_left (min_le_left 1 (r - s + dist x y)) hk.le
    have h₀ : T 0 ≤ R := zero_mem_closedSublevel le_rfl
    have hn : ‖x - y‖ ≤ T (x - y) + 1 := norm_le_add_one le_rfl
    rw [dist_eq_norm] at h
    refine ⟨x, ?_, ?_⟩
    · rw [sub_self]
      linarith [hs.1, hr.1]
    · linarith [hs.2]

end TDCSG.Walls.ChartMargin
