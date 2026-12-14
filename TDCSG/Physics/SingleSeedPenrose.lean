/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SingleSeed
public import TDCSG.Walls.PentagridTiling
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Deflated Penrose crops in the interior orbit of zero

Every tile meeting a bounded crop of either one-sided Penrose tiling has all four
corners in the same interior orbit after sufficiently deep golden deflation.
The corresponding directed unit edge moves have uniform strict words on the crop.
-/

@[expose] public section

open Set Metric Filter TDCSG.CriticalRadius TDCSG.Family
open scoped goldenRatio Topology

namespace TDCSG.Five

open Cyc Label

local notation "E" => embed pointE
local notation "R" => criticalRadius 5
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

private theorem dir_mem_adjoin (i : Fin 5) : dir i ∈ O :=
  pow_mem (Algebra.subset_adjoin (mem_singleton zeta)) _

private theorem penroseSide_subset_adjoin (m : ℕ) : penroseSide m ⊆ O := by
  intro x hx
  change ∀ᶠ ε : ℝ in 𝓝[>] 0, x ∈ penroseWindow ((-1 : ℂ) ^ m * ε) at hx
  obtain ⟨ε, hε⟩ := hx.exists
  obtain ⟨a, rfl, -⟩ := hε
  rw [proj_apply]
  exact sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (dir_mem_adjoin i)

private theorem tau_mem_adjoin : ((φ : ℂ) - 1) ∈ O := by
  have h : dir 1 + dir 4 = (φ : ℂ) - 1 := by simpa [dir] using zeta_add_zeta_pow_four
  exact h ▸ add_mem (dir_mem_adjoin 1) (dir_mem_adjoin 4)

/-- A fixed bounded physical region of the cyclotomic module lies in the orbit of zero
after deep deflation. One strict word per directed difference works on the full lens. -/
theorem eventually_cyclotomic_ball_zero {r : ℝ} (hr : R < r) (L : ℝ) :
    ∃ s < r, ∀ᶠ k : ℕ in atTop,
      (∀ x ∈ O, ‖x‖ ≤ L → chordScale k * x ∈ orbit 5 5 s s 0) ∧
      ∀ d ∈ O, ∃ w, (∀ z, globalWord 5 w z = z + chordScale k * d) ∧
        ∀ x : ℂ, ‖x‖ ≤ L → ‖x + d‖ ≤ L →
          WordValid 5 s w (chordScale k * x) (chordScale k * x) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_between (sub_pos.mpr hr)
  obtain ⟨s, hs, hw⟩ := cyclotomic_lens_zero hρr
  have hsmall : ∀ᶠ k in atTop, ‖chordScale k‖ * L < ρ :=
    (tendsto_chordScale.norm.mul_const L).eventually_lt_const (by simpa using hρ)
  refine ⟨s, hs, ?_⟩
  filter_upwards [hsmall] with k hk
  have hfit {x : ℂ} (hx : ‖x‖ ≤ L) : ‖chordScale k * x‖ ≤ ρ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hk.le
  have hword (d : ℂ) (hd : d ∈ O) := hw (((φ : ℂ) - 1) ^ k * d)
    (mul_mem (pow_mem tau_mem_adjoin _) hd)
  have he (d : ℂ) : 2 * E * (((φ : ℂ) - 1) ^ k * d) = chordScale k * d := by
    rw [chordScale, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  constructor
  · intro x hx hb
    obtain ⟨w, hg, hv⟩ := hword x hx
    rw [he x] at hg hv
    have hv₀ := hv 0 (by simpa using hρ.le) (by simpa using hfit hb)
    have hmove := IntervalWalk.applyWord_eq_globalWord_of_valid hv₀
    rw [hg, zero_add] at hmove
    rw [← hmove]
    exact applyWord_mem_orbit _ (mem_orbit_self ..)
  · intro d hd
    obtain ⟨w, hg, hv⟩ := hword d hd
    rw [he d] at hg hv
    refine ⟨w, hg, fun x hx hx' ↦ hv _ (hfit hx) ?_⟩
    rw [← mul_add]
    exact hfit hx'

/-- A choice of either Penrose side yields its actual rhombs in the same orbit, including
all corners of any tile meeting the crop. Each of the ten directed edge vectors has a
single strict word usable wherever both unscaled endpoints lie in the enlarged crop. -/
theorem eventually_penrose_crop_zero {r : ℝ} (hr : R < r) (m : ℕ) (L : ℝ) :
    ∃ s < r, ∀ᶠ k : ℕ in atTop,
      (∀ T ∈ rhombTiles (penroseSide m), (T ∩ closedBall 0 L).Nonempty →
        ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ T = gridRhomb z i j ∧
          ∀ x ∈ rhombVertices z i j, chordScale k * x ∈ orbit 5 5 s s 0) ∧
      ∀ (i : Fin 5) (forward : Bool),
        let d := if forward then dir i else -dir i
        ∃ w, (∀ z, globalWord 5 w z = z + chordScale k * d) ∧
          ∀ x : ℂ, ‖x‖ ≤ L + 4 → ‖x + d‖ ≤ L + 4 →
            WordValid 5 s w (chordScale k * x) (chordScale k * x) := by
  obtain ⟨s, hs, hk⟩ := eventually_cyclotomic_ball_zero hr (L + 4)
  refine ⟨s, hs, ?_⟩
  filter_upwards [hk] with k hk
  constructor
  · rintro T ⟨z, i, j, hij, hv, rfl⟩ hT
    refine ⟨z, i, j, hij, rfl, fun x hx ↦ hk.1 x (penroseSide_subset_adjoin m (hv hx)) ?_⟩
    simpa [mem_closedBall] using gridRhomb_subset_of_meets hT (subset_convexHull ℝ _ hx)
  · intro i forward
    cases forward
    · exact hk.2 _ (neg_mem (dir_mem_adjoin i))
    · exact hk.2 _ (dir_mem_adjoin i)

/-- Every positive ball about zero contains infinitely many orbit sites above the
first critical radius, whereas each bounded Penrose crop has finitely many tiles. -/
theorem orbit_zero_inter_ball_infinite {r ρ : ℝ} (hr : R < r) (hρ : 0 < ρ) :
    (orbit 5 5 r r 0 ∩ ball (0 : ℂ) ρ).Infinite := by
  let S := (orbit 5 5 r r 0 ∩ ball (0 : ℂ) ρ) \ ({0} : Set ℂ)
  have hclosure : (0 : ℂ) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hmin : 0 < min (r - R) (min ρ ε) := lt_min (sub_pos.mpr hr) (lt_min hρ hε)
    obtain ⟨k, hk⟩ := (tendsto_chordScale.norm.eventually_lt_const
      (show ‖(0 : ℂ)‖ < min (r - R) (min ρ ε) by simpa only [norm_zero] using hmin)).exists
    obtain ⟨hkR, hkre⟩ := lt_min_iff.mp hk
    obtain ⟨hkρ, hkε⟩ := lt_min_iff.mp hkre
    have he : chordScale k = 2 * E * ((φ : ℂ) - 1) ^ k := by
      rw [chordScale, Complex.ofReal_sub, Complex.ofReal_one, mul_comm]
    refine ⟨chordScale k, ⟨⟨(mem_orbit_zero_iff_cyclotomic hkR).2 ?_, ?_⟩, ?_⟩, ?_⟩
    · exact ⟨0, _, pow_mem tau_mem_adjoin _, by simpa using he⟩
    · simpa [mem_ball] using hkρ
    · simpa using chordScale_ne_zero k
    · simpa [dist_comm] using hkε
  intro hfin
  have hc : IsClosed S := (hfin.subset sdiff_subset).isClosed
  have h : (0 : ℂ) ∈ S := hc.closure_eq ▸ hclosure
  exact h.2 (mem_singleton 0)

end TDCSG.Five

end
