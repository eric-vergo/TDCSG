/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FrameShiftRank
public import TDCSG.CriticalRadius.ProjectionHeightPaths
import TDCSG.ForMathlib.BoundedSteps

/-!
# Small mixed frame differences at a finite seed

Replay two paths at different seeds, making their endpoints coincide. This allows
bounded steps at the larger radius. All the small shifts lie in the rational span
of a single real basis, including in the collinear case.
-/

@[expose] public section

open Complex Metric Set Submodule TDCSG.CriticalRadius.ProjectionHeight

namespace TDCSG.CriticalRadius.FrameRate

/-- The translation in the coordinates of the original seed. -/
noncomputable def offset (f : ℂ × ℂ) : ℂ := f.2 / f.1

variable {m n : ℕ} {p : ℂ} {r δ : ℝ}

private def small (m n : ℕ) (p : ℂ) (r δ : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ δ ∧ ∃ f ∈ frames m n (closedBall p r), ∃ g ∈ frames m n (closedBall p r),
    f.1 = g.1 ∧ z = offset f - offset g}

private theorem step (hN : m.lcm n ≠ 0) {x z : ℂ} (hz : z ∈ small m n p r δ)
    (hx : ‖x‖ ≤ 3 * δ) (hy : ‖x + z‖ ≤ 3 * δ) :
    p + x ∈ orbit m n (r + 3 * δ) (r + 3 * δ) p ↔
      p + (x + z) ∈ orbit m n (r + 3 * δ) (r + 3 * δ) p := by
  have hsub (y : ℂ) (h : ‖y‖ ≤ 3 * δ) : closedBall p r ⊆ closedBall (p + y) (r + 3 * δ) := by
    intro a ha
    apply mem_closedBall.mpr
    refine (dist_triangle a p _).trans (add_le_add (mem_closedBall.mp ha) ?_)
    simpa [dist_eq_norm] using h
  obtain ⟨_, ⟨u, b⟩, ⟨i, hf⟩, ⟨v, c⟩, ⟨j, hg⟩, he, rfl⟩ := hz
  change u = v at he
  subst v
  have hu : u ≠ 0 := norm_ne_zero_iff.mp
    ((norm_eq_one_of_pow_eq_one (hf.bounds hN).1 hN).trans_ne one_ne_zero)
  have e := hf.eval_mem_orbit hN (hsub _ hx)
  have e' := hg.eval_mem_orbit hN (hsub _ hy)
  have he : u * (p + (x + (b / u - c / u))) + c = u * (p + x) + b := by
    field_simp
    ring
  dsimp only [offset] at e e' ⊢
  rw [he] at e'
  have heq := (orbit_eq_of_mem e).symm.trans (orbit_eq_of_mem e')
  constructor
  · intro h
    rw [← orbit_eq_of_mem h, heq]
    exact mem_orbit_self ..
  · intro h
    rw [← orbit_eq_of_mem h, ← heq]
    exact mem_orbit_self ..

private theorem in_pair (hN : m.lcm n ≠ 0)
    (hfin : (orbit m n (r + 3 * δ) (r + 3 * δ) p).Finite)
    {v w z : ℂ} (hv : v ∈ small m n p r δ) (hw : w ∈ small m n p r δ)
    (hz : z ∈ small m n p r δ) {a b : ℝ} (he : z = a • v + b • w) :
    z ∈ span ℚ ({v, w} : Set ℂ) := by
  by_contra h
  let P := {x : ℂ | p + x ∈ orbit m n (r + 3 * δ) (r + 3 * δ) p}
  have hi : {x ∈ P | ‖x‖ ≤ ‖v‖ + ‖w‖ + ‖z‖}.Infinite := by
    refine infinite_of_bounded_steps he ?_ ?_ ?_
    · intro k hk i j hkz
      apply h
      have hm : (k : ℚ) • z ∈ span ℚ ({v, w} : Set ℂ) := by
        refine mem_span_pair.mpr ⟨i, j, ?_⟩
        simpa only [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul] using hkz.symm
      simpa only [inv_smul_smul₀ (show (k : ℚ) ≠ 0 by positivity)] using
        (span ℚ ({v, w} : Set ℂ)).smul_mem (k : ℚ)⁻¹ hm
    · simpa [P] using mem_orbit_self m n (r + 3 * δ) (r + 3 * δ) p
    intro u hu x hx hy
    have hu' : u ∈ small m n p r δ := by
      rcases hu with rfl | rfl | rfl
      · exact hv
      · exact hw
      · exact hz
    have hle : ‖v‖ + ‖w‖ + ‖z‖ ≤ 3 * δ := by linarith only [hv.1, hw.1, hz.1]
    exact step hN hu' (hx.trans hle) (hy.trans hle)
  exact (hi.image (add_right_injective p).injOn) (hfin.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1))

/-- The seed-specific rank obstruction. The auxiliary basis may include a vector
outside the shift set if it is contained in a line. -/
theorem small_span (hN : m.lcm n ≠ 0) (hδ : 0 ≤ δ)
    (hfin : (orbit m n (r + 3 * δ) (r + 3 * δ) p).Finite) :
    ∃ v w : ℂ, determinant v w ≠ 0 ∧
      ∀ f ∈ frames m n (closedBall p r), ∀ g ∈ frames m n (closedBall p r),
        f.1 = g.1 → ‖offset f - offset g‖ ≤ δ →
        offset f - offset g ∈ span ℚ ({v, w} : Set ℂ) := by
  let S := small m n p r δ
  suffices ∃ v w : ℂ, determinant v w ≠ 0 ∧ S ⊆ span ℚ ({v, w} : Set ℂ) by
    obtain ⟨v, w, hdet, h⟩ := this
    exact ⟨v, w, hdet, fun f hf g hg he hd ↦ h ⟨hd, f, hf, g, hg, he, rfl⟩⟩
  by_cases hex : ∃ v ∈ S, v ≠ 0
  · obtain ⟨v, hv, hv₀⟩ := hex
    by_cases hpair : ∃ w ∈ S, determinant v w ≠ 0
    · obtain ⟨w, hw, hdet⟩ := hpair
      exact ⟨v, w, hdet, fun _ hz ↦ in_pair hN hfin hv hw hz
        (eq_smul_add_smul_of_determinant_ne_zero hdet)⟩
    have hdet : determinant v (I * v) ≠ 0 := by
      rw [determinant_I_mul]
      exact mul_ne_zero two_ne_zero (normSq_pos.2 hv₀).ne'
    refine ⟨v, I * v, hdet, ?_⟩
    intro z hz
    have hd : determinant v z = 0 := by_contra fun h ↦ hpair ⟨z, hz, h⟩
    have he : z = (determinant z (I * v) / determinant v (I * v)) • v + (0 : ℝ) • (0 : ℂ) := by
      simpa [hd] using eq_smul_add_smul_of_determinant_ne_zero (z := z) hdet
    have h₀ : (0 : ℂ) ∈ S := ⟨by simpa using hδ, (1, 0), ⟨0, .one⟩,
      (1, 0), ⟨0, .one⟩, rfl, (sub_self _).symm⟩
    obtain ⟨a, b, hab⟩ := mem_span_pair.mp (in_pair hN hfin hv h₀ hz he)
    exact mem_span_pair.mpr ⟨a, 0, by simpa using hab⟩
  refine ⟨1, I, by norm_num [determinant], ?_⟩
  intro z hz
  rw [show z = 0 from by_contra fun h ↦ hex ⟨z, hz, h⟩]
  exact zero_mem _

end TDCSG.CriticalRadius.FrameRate

end
