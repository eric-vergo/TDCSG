/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicTorusDensity
import TDCSG.CriticalRadius.Attainment
import TDCSG.CriticalRadius.Algebraicity

/-!
# Fixed torus rotations above a sextic threshold

The stable rank-four alternative gives deterministic planar dynamics at every
infinite critical seed. At seven a separate pair of rotation centres gives the
same result at zero above the certified upper bound.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicTorus

open Set Submodule CubicRank QuarticTracks

variable {n : ℕ} {r δ : ℝ} {p : ℂ}

open Scale RotationCentres

/-- One base supports every eligible rotation at every enlarged radius and scale. -/
def Common (n : ℕ) (r : ℝ) (p : ℂ) : Prop :=
  ∀ a : ℝ, Irrational a → a ∈ Ioo 0 1 → (a : ℂ) ∈ cyclotomicField n →
    ∀ s > r, ∀ ε > (0 : ℝ), ∃ x y W, ‖x‖ + ‖y‖ < ε ∧ Placed n s p x y a W

/-- It suffices to have no line and rank at least four at arbitrarily small cutoffs
at the original radius. -/
theorem common_of_rank (hn : 3 ≤ n) (hd : n.totient = 6)
    (h : ∀ ε > (0 : ℝ), ∃ δ ∈ Ioc 0 ε, 4 ≤ Module.finrank ℚ (space n r p δ) ∧
      ¬ Line n (space n r p δ)) : Common n r p := by
  intro a ha hi hk s hs ε hε
  obtain ⟨δ, ⟨hδ, hu⟩, hr, hl⟩ := h (min ε ((s - r) / 8)) (lt_min hε (by linarith))
  have hV : space n r p δ ≤ (cyclotomicField n).toSubmodule := by
    simpa only [Nat.lcm_self, space] using
      (shifts_le (m := n) (n := n) (r := r) (p := p) (δ := δ) (by rw [Nat.lcm_self]; omega))
  obtain ⟨v, w, hvw, hv, hav, hw, haw⟩ := directions hn hd ha hk hV hr hl
  obtain ⟨x, y, W, hxy, hW⟩ := of_directions hn hd ha hi hk hδ hvw hv hav hw haw
    (s := s) (c := p) (by rw [dist_self]; linarith [(le_min_iff.mp hu).2])
  exact ⟨x, y, W, hxy.trans_le (le_min_iff.mp hu).1, hW⟩

/-- The choice between a segment and a tile may be made at each infinite critical
seed before fixing a slope, an enlargement or a target diameter. -/
theorem at_seed (hn : 3 ≤ n) (hd : n.totient = 6)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) :
    CubicItinerary.Common n (criticalRadius n) p ∨ Common n (criticalRadius n) p := by
  by_cases h : ∀ ε > 0, Line n (space n (criticalRadius n + ε) p ε)
  · exact Or.inl (CubicItinerary.common_of_lines hn hd h)
  push Not at h
  obtain ⟨δ, hδ, hl⟩ := h
  right
  apply common_of_rank hn hd
  intro ε hε
  have hmin := lt_min hε hδ
  have hle : space n (criticalRadius n) p (min ε δ) ≤ space n (criticalRadius n + δ) p δ := by
    apply span_mono
    intro x hx
    have hn₀ : n ≠ 0 := by omega
    obtain ⟨hx₁, hx₂⟩ := (mem_shifts_iff hn₀).mp hx
    exact (mem_shifts_iff hn₀).mpr ⟨hx₁.trans (min_le_right _ _),
      hx₂.mono (le_add_of_nonneg_right hδ.le)⟩
  have hnl : ¬ Line n (space n (criticalRadius n) p (min ε δ)) := fun l ↦ hl (l.mono hle)
  exact ⟨_, ⟨hmin, min_le_left _ _⟩, (line_or_rank hn hd ht hp hmin).resolve_left hnl, hnl⟩

/-- The stable no-line branch of the cubic itinerary theorem. -/
theorem stable (hn : 3 ≤ n) (hd : n.totient = 6) (hδ : 0 < δ)
    (hr : Module.finrank ℚ (space n (r + δ) p δ) = 4)
    (hl : ¬ Line n (space n (r + δ) p δ))
    (he : ∀ t ∈ Icc r (r + δ), ∀ ε ∈ Ioc 0 δ, space n t p ε = space n (r + δ) p δ) :
    Common n r p := by
  apply common_of_rank hn hd
  intro ε hε
  have hp := lt_min hε hδ
  refine ⟨min ε δ, ⟨hp, min_le_left _ _⟩, ?_⟩
  rw [he r ⟨le_rfl, by linarith⟩ _ ⟨hp, min_le_right _ _⟩]
  exact ⟨hr.ge, hl⟩

/-- Unless the threshold is algebraic, one infinite critical seed supports every
cubic segment itinerary or every infinite critical seed supports the planar exchange. -/
theorem trichotomy (hn : 3 ≤ n) (hd : n.totient = 6) :
    IsAlgebraic ℚ (criticalRadius n) ∨
    (∃ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
      CubicItinerary.Common n (criticalRadius n) p) ∨
    ((∃ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) ∧
      ∀ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite →
        Common n (criticalRadius n) p) := by
  by_cases ht : IsAlgebraic ℚ (criticalRadius n)
  · exact Or.inl ht
  rcases (CubicItinerary.trichotomy hn hd).resolve_left ht with h | ⟨δ, hδ, h⟩
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨exists_infinite_orbit_criticalRadius
    (by_contra fun h ↦ ht (isAlgebraic_criticalRadius_of_not_nonempty h)), ?_⟩)
  intro p hp
  obtain ⟨hr, hl, he⟩ := h p hp
  exact stable hn hd hδ hr hl he

local notation "B" => (1.623576155884372 : ℝ)

/-- At seven, the certified centres yield two independent directions and every
eligible torus exchange above the bound, with a common base at the origin. -/
theorem seven : Common 7 B 0 := by
  intro a ha hi hk s hs ε hε
  let δ := min ε ((s - B) / 10)
  have hδ : 0 < δ := lt_min hε (by linarith)
  obtain ⟨C, -, hC, hlt, hsites⟩ := seven_centres
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity) hlt
  have h₁ : ‖C ^ k‖ < δ / 4 := by rwa [norm_pow]
  have h₂ : ‖C ^ (k + 1)‖ < ‖C ^ k‖ := by
    rw [norm_pow, norm_pow, pow_succ]
    exact mul_lt_mul_of_pos_left hlt (by positivity) |>.trans_eq (mul_one _)
  have hne : C ^ k ≠ C ^ (k + 1) := fun h ↦ h₂.ne (congrArg norm h.symm)
  have hd : dist (C ^ k) (C ^ (k + 1)) < δ / 2 := by
    rw [dist_eq_norm]
    linarith [norm_sub_le (C ^ k) (C ^ (k + 1))]
  let u := Letter.factor 7 .a
  have hu : u ^ 12 ≠ 1 :=
    mt ((isPrimitiveRoot_factor (n := 7) (by decide)).pow_eq_one_iff_dvd 12).mp (by decide)
  have hnorm : ‖1 - u‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, show ‖u‖ = 1 from Letter.norm_factor _ _]
    norm_num
  obtain ⟨v, hv, hv₀, hm⟩ := line_of_pair (n := 7) (by decide) (by decide) hu
    (hsites k) (hsites (k + 1)) hne (δ := δ) (s := B + δ)
    ((mul_le_mul_of_nonneg_right hnorm dist_nonneg).trans (by linarith)) (by linarith)
  have rotate {z : ℂ} (hz : z ∈ space 7 (B + δ) (C ^ k) δ) :
      u * z ∈ space 7 (B + δ) (C ^ k) δ := by
    induction hz using span_induction with
    | mem z hz =>
      exact subset_span (mul_mem_shifts (by decide)
        (RotationCentres.mono (show B ≤ B + δ by linarith) (hsites k)) hz)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul b x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ b hx
  have hind : LinearIndependent ℝ ![u * v, v] := by
    refine linearIndependent_fin2.mpr ⟨hv₀, fun t ht ↦ ?_⟩
    change t • v = u * v at ht
    rw [Complex.real_smul] at ht
    exact im_factor_a_ne_zero (n := 7) (by decide)
      (by rw [show Letter.factor 7 .a = (t : ℂ) from (mul_right_cancel₀ hv₀ ht).symm]; rfl)
  have hav : a • (u * v) ∈ space 7 (B + δ) (C ^ k) δ := by
    rw [← mul_smul_comm]
    exact rotate (hm a hk)
  obtain ⟨x, y, W, hxy, hW⟩ := of_directions (by decide) (by decide) ha hi hk hδ hind
    (rotate hv) hav hv (hm a hk) (s := s) (c := 0) (by
      rw [dist_zero_left]
      linarith [show δ ≤ (s - B) / 10 from min_le_right _ _])
  exact ⟨x, y, W, hxy.trans_le (min_le_left _ _), hW⟩

end TDCSG.CriticalRadius.Sturmian.CubicTorus
