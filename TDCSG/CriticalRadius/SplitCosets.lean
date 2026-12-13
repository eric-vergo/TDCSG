/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SplitDetours
import TDCSG.CriticalRadius.FamilyCosetCover
import TDCSG.ForMathlib.LagDisplacements
import Mathlib.Order.Interval.Set.Nat

/-!
# A split contact escaping every finite family of cosets

At a transcendental critical radius, for every direction a switch ray has an outward
split contact approached arbitrarily late outside every finite family of cosets of
subgroups with proper integer heights. The subgroup may vary from coset to coset.

-/

public section

namespace TDCSG.CriticalRadius

open Complex Filter Metric Set
open scoped Topology

universe u

/-- A finite coset cover by subgroups with proper integer heights suffices outside
one subcritical disk. Every other centre is within boundedly many steps of this cover. -/
private theorem IsSwitchRay.isAlgebraic_of_cosets_outside {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hinf : (range a).Infinite) {q : ℂ} {s : ℝ} (hs : s < criticalRadius n)
    {ι : Type*} [Finite ι] (H : ι → AddSubgroup ℂ) (b : ι → ℂ) (f : ∀ i, H i →+ ℤ)
    (hproper : ∀ (i : ι) (B : ℤ) (R : ℝ), {z : H i | |f i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hcover : ∀ j, s < dist q (a j) → ∃ i, a j - b i ∈ H i) :
    IsAlgebraic ℚ (criticalRadius n) := by
  have hq : IsSwitchRay n (criticalRadius n + dist q p) q a c :=
    ⟨h.injective, h.center, fun i ↦ (dist_triangle q p _).trans
      ((add_le_add_right (h.active i) _).trans_eq (add_comm _ _)), h.step⟩
  obtain ⟨B, hB⟩ := hq.exists_bounded_gap_dist_gt hs
  let D := ⋃ k ∈ Iic B, lagDisplacements a k
  have hD : D.Finite := (finite_Iic B).biUnion fun k _ ↦
    finite_lagDisplacements (finite_range_switch_displacement hn h.center h.step) k
  let : Finite D := hD.to_subtype
  refine isAlgebraic_criticalRadius_of_finite_family_coset_cover hn
    (fun t : ι × D ↦ H t.1) (fun t ↦ b t.1 - (t.2 : ℂ)) (fun t ↦ f t.1)
    (fun t ↦ hproper t.1) hinf ?_ h.center h.active h.step
  intro j
  obtain ⟨k, hk, hj⟩ := hB j
  obtain ⟨i, hi⟩ := hcover _ hj
  refine ⟨(i, ⟨a (j + k) - a j, mem_iUnion₂.mpr ⟨k, hk, mem_range_self j⟩⟩), ?_⟩
  change a j - (b i - (a (j + k) - a j)) ∈ H i
  rwa [show a j - (b i - (a (j + k) - a j)) = a (j + k) - b i by abel]

/-- If a neighbourhood of the split contacts meets the original ray only in a finite
family of cosets of subgroups with proper integer heights, the radius is algebraic. -/
theorem IsSwitchRay.isAlgebraic_of_finite_family_coset_cover_near_raySplitContacts
    {n : ℕ} (hn : n ≠ 0) {p : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    {U : Set ℂ} (hU : IsOpen U) (hsub : raySplitContacts n (criticalRadius n) p a c ⊆ U)
    {ι : Type*} [Finite ι] (H : ι → AddSubgroup ℂ) (b : ι → ℂ) (f : ∀ i, H i →+ ℤ)
    (hproper : ∀ (i : ι) (B : ℤ) (R : ℝ), {z : H i | |f i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hcover : ∀ j, p - a j ∈ U → ∃ i, a j - b i ∈ H i) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  obtain ⟨F, -, s, hs, a', c', h', -, hinf, hkeep⟩ := h.exists_detour_ray_of_open_cover hn
    htr (U := fun _ : Unit ↦ U) (fun _ ↦ hU) (hsub.trans (subset_iUnion (fun _ : Unit ↦ U) ()))
  refine htr (h'.isAlgebraic_of_cosets_outside hn hinf (q := p) hs H b f hproper ?_)
  intro j hj
  obtain ⟨⟨i, hi⟩, hz⟩ := (hkeep j).resolve_left hj.not_ge
  obtain ⟨_, -, hu⟩ := mem_iUnion₂.mp hz
  rw [← hi] at hu ⊢
  exact hcover i hu

/-- If some positive shift puts a point inside the disk, all sufficiently small
positive shifts put a whole neighbourhood in the quadratically smaller disk, provided
the starting offsets lie in the original disk. -/
private theorem eventually_shift_near_inside {r l : ℝ} {z v : ℂ} (hl : 0 < l)
    (hz : ‖z + l • v‖ < r) :
    ∃ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ w : ℂ, ‖w‖ ≤ r → dist w z < ε →
      ‖w + t • v‖ ≤ r - t ^ 2 := by
  let ε := (r - ‖z + l • v‖) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hz)
  refine ⟨ε, hε, ?_⟩
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t * l < ε :=
    (continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin,
    (eventually_lt_nhds hl).filter_mono nhdsWithin_le_nhds] with t htl ht₀ ht' w hw hdist
  have hnorm : ‖w + l • v‖ ≤ r - l * t := by
    have h := norm_sub_norm_le (w + l • v) (z + l • v)
    rw [add_sub_add_right_eq_sub, ← dist_eq_norm] at h
    unfold ε at hdist htl
    linarith only [h, hdist, htl]
  let u := t / l
  have hu : 0 ≤ u := div_nonneg (show 0 < t from ht₀).le hl.le
  have hu' : u ≤ 1 := (div_le_one hl).mpr ht'.le
  have hul : u * l = t := div_mul_cancel₀ _ hl.ne'
  calc
    ‖w + t • v‖ = ‖(1 - u) • w + u • (w + l • v)‖ := by
      congr 1
      rw [sub_smul, one_smul, smul_add, smul_smul, hul]
      abel
    _ ≤ (1 - u) * ‖w‖ + u * ‖w + l • v‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu'), Real.norm_of_nonneg hu]
        using norm_add_le ((1 - u) • w) (u • (w + l • v))
    _ ≤ (1 - u) * r + u * (r - l * t) :=
      add_le_add (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hu'))
        (mul_le_mul_of_nonneg_left hnorm hu)
    _ = r - u * l * t := by ring
    _ = r - t ^ 2 := by rw [hul, pow_two]

private theorem IsSwitchRay.exists_raySplitContact_escaping_cosets {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (v : ℂ) :
    ∃ w ∈ raySplitContacts n (criticalRadius n) p a c,
      (∀ t : ℝ, 0 ≤ t → criticalRadius n ≤ ‖w + t • v‖) ∧
      ∀ ε > 0, ∀ {ι : Type u} [Finite ι] (H : ι → AddSubgroup ℂ) (b : ι → ℂ)
        (f : ∀ i, H i →+ ℤ),
        (∀ (i : ι) (B : ℤ) (R : ℝ), {z : H i | |f i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) →
        ∃ i, dist (p - a i) w < ε ∧ ∀ l, a i - b l ∉ H l := by
  by_contra! hlocal
  let r := criticalRadius n
  let S := raySplitContacts n r p a c
  -- Contacts that move inside need no cosets. For the others use the local cover.
  have hchoose (w : S) : ∃ ε > 0, ∃ (ι : Type u) (_ : Finite ι)
      (H : ι → AddSubgroup ℂ) (b : ι → ℂ) (f : ∀ i, H i →+ ℤ),
      (∀ (i : ι) (B : ℤ) (R : ℝ), {z : H i | |f i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, dist (p - a j) (w : ℂ) < ε →
        r - t ^ 2 < dist (p + t • v) (a j) → ∃ i, a j - b i ∈ H i := by
    by_cases hw : ∀ t : ℝ, 0 ≤ t → r ≤ ‖(w : ℂ) + t • v‖
    · obtain ⟨ε, hε, ι, hι, H, b, f, hproper, hcover⟩ := hlocal _ w.property hw
      exact ⟨ε, hε, ι, hι, H, b, f, hproper,
        Eventually.of_forall fun _ j hj _ ↦ hcover j hj⟩
    push Not at hw
    obtain ⟨l, hl, hlt⟩ := hw
    have hl' : 0 < l := hl.lt_of_ne fun he ↦ by
      rw [← he, zero_smul, add_zero, w.property.1] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨ε, hε, hshift⟩ := eventually_shift_near_inside hl' hlt
    refine ⟨ε, hε, ULift.{u} Empty, inferInstance, fun _ ↦ ⊥, fun _ ↦ 0, fun _ ↦ 0,
      fun i ↦ i.down.elim, ?_⟩
    filter_upwards [hshift] with t ht j hj hout
    rw [dist_eq_norm, add_sub_right_comm] at hout
    exact (hout.not_ge (ht _ ((dist_eq_norm _ _).symm.trans_le (h.active j)) hj)).elim
  choose ε hε I hI H b f hproper hcover using hchoose
  let U (w : S) := ball (w : ℂ) (ε w)
  have hsub : S ⊆ ⋃ w, U w := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (hε ⟨w, hw⟩)⟩
  obtain ⟨F, hF, s, hs, a', c', h', -, hinf, hkeep⟩ :=
    h.exists_detour_ray_of_open_cover hn htr (U := U) (fun _ ↦ isOpen_ball) hsub
  -- A single shift works on all chosen neighbourhoods and on the smaller disk.
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (p + t • v) p + s < r - t ^ 2 := by
    have hc : ContinuousAt (fun t : ℝ ↦ dist (p + t • v) p + s) 0 := by fun_prop
    have hd : ContinuousAt (fun t : ℝ ↦ r - t ^ 2) 0 := by fun_prop
    exact (hc.eventually_lt hd (by simpa using hs)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hinner, ht₀⟩ := ((hF.eventually_all.mpr fun w _ ↦ hcover w).and
    (hsmall.and (eventually_mem_nhdsWithin (s := Ioi 0)))).exists
  let : Finite F := hF.to_subtype
  let : ∀ w : F, Finite (I w) := fun w ↦ hI w
  let J := Σ w : F, I w
  refine htr (h'.isAlgebraic_of_cosets_outside hn hinf (q := p + t • v)
    (sub_lt_self _ (pow_pos (show 0 < t from ht₀) 2)) (fun x : J ↦ H x.1 x.2)
    (fun x ↦ b x.1 x.2) (fun x ↦ f x.1 x.2) (fun x ↦ hproper x.1 x.2) ?_)
  intro j hj
  rcases hkeep j with hsmall' | ⟨⟨i, hi⟩, hz⟩
  · exact (hj.not_ge ((dist_triangle _ p _).trans
      ((add_le_add_right hsmall' _).trans hinner.le))).elim
  · obtain ⟨w, hw, hu⟩ := mem_iUnion₂.mp hz
    rw [← hi] at hu hj ⊢
    obtain ⟨l, hl⟩ := ht w hw i hu hj
    exact ⟨⟨⟨w, hw⟩, l⟩, hl⟩

/-- For every direction, one split contact of the original ray points weakly outwards
and is approached arbitrarily late outside every finite family of cosets of subgroups
with proper integer heights. The contact can be chosen before the family. -/
theorem IsSwitchRay.exists_raySplitContact_escaping_finite_family_cosets {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (v : ℂ) :
    ∃ w ∈ raySplitContacts n (criticalRadius n) p a c,
      (∀ t : ℝ, 0 ≤ t → criticalRadius n ≤ ‖w + t • v‖) ∧
      ∀ ε > 0, ∀ {ι : Type u} [Finite ι] (H : ι → AddSubgroup ℂ) (b : ι → ℂ)
        (f : ∀ i, H i →+ ℤ),
        (∀ (i : ι) (B : ℤ) (R : ℝ), {z : H i | |f i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) →
        ∀ j, ∃ i ≥ j, dist (p - a i) w < ε ∧ ∀ l, a i - b l ∉ H l := by
  obtain ⟨w, hw, hout, hescape⟩ := h.exists_raySplitContact_escaping_cosets hn htr v
  refine ⟨w, hw, hout, ?_⟩
  intro ε hε ι hι H b f hproper j
  -- Include the initial centres as singleton cosets.
  let K : ι ⊕ Fin j → AddSubgroup ℂ := Sum.elim H (fun _ ↦ ⊥)
  let d : ι ⊕ Fin j → ℂ := Sum.elim b fun i ↦ a i
  let g : ∀ l, K l →+ ℤ
    | .inl i => f i
    | .inr _ => 0
  have hg (l : ι ⊕ Fin j) (B : ℤ) (R : ℝ) :
      {z : K l | |g l z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite := by
    cases l with
    | inl i => exact hproper i B R
    | inr i =>
      change {z : (⊥ : AddSubgroup ℂ) | _}.Finite
      exact Set.toFinite _
  obtain ⟨i, hi, havoid⟩ := hescape ε hε K d g hg
  refine ⟨i, le_of_not_gt fun hij ↦ havoid (.inr ⟨i, hij⟩) ?_, hi, fun l ↦ havoid (.inl l)⟩
  exact AddSubgroup.mem_bot.mpr (sub_self _)

end TDCSG.CriticalRadius
