/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks of capacity growth through the public import -/

open TDCSG TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Growth

namespace GrowthSynthesisReview

variable {m n d k : ℕ} {z : ℂ} {S : Set ℂ} {r : ℝ}

/-- The seedwise constants can be replaced by one constant, even after relaxing width. -/
theorem common_constant (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ p ∈ S, Bound m n {p} Tight d) ↔ Bound m n S Carries d := by
  simp only [tight_iff hm hn, fixed_iff hm hn, bound_iff hm hn]

/-- A prescribed seed gives an actual square dimension and rules out every narrower register. -/
theorem mixed_square (hk : 2 ≤ k) (hr : ‖z‖ + 64 * k + 20 ≤ r) :
    Fits (orbit 2 3 r r z) (2 * k ^ 2) (k ^ 2) ∧
      ∀ w < 2 * k ^ 2, ¬Fits (orbit 2 3 r r z) w (k ^ 2) := by
  refine ⟨square (by decide) (by decide) (by decide) hr hk, ?_⟩
  exact fun _ hw hf ↦ hw.not_ge (hf.width (by nlinarith))

/-- One half turn can still give quadratic growth at a real seed. -/
theorem mixed_degree (d : ℕ) :
    Bound 3 2 {0} Tight d ↔ 2 ≤ d := by
  rw [tight_iff (by decide) (by decide), fixed_iff (by decide) (by decide)]
  simp [show Nat.lcm 3 2 = 6 by decide]

/-- Constant bounds characterize exactly the real subsets for two half turns. -/
theorem line_iff (S : Set ℂ) :
    Bound 2 2 S Carries 0 ↔ ∀ p ∈ S, p.im = 0 := by
  rw [bound_iff (by decide) (by decide)]
  simp

/-- The same nonreal seed works at the upper edge and fails at the lower edge. -/
theorem half_window (hz : z.im ≠ 0) (hk : 2 ≤ k) :
    let R := ‖z‖ + 8 * k + 20
    let L := 8 * (k : ℝ) - 2
    Fits (orbit 2 2 R R z) (2 * k) k ∧ ¬Carries (orbit 2 2 L L z) k := by
  exact ⟨Growth.half hz le_rfl hk, fun h ↦ (lt_irrefl _) (GrowthHalf.radius_lt_of_carries hk h)⟩

/-- The two separate crystallographic orders need not share a lattice. -/
theorem incompatible_orders (z : ℂ) :
    Bound 3 3 Set.univ Carries 2 ∧ Bound 4 4 Set.univ Carries 2 ∧
      ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, ∀ k : ℕ, 2 ≤ k → Fits (orbit 3 4 r r z) (2 * k) k := by
  refine ⟨(uniform_iff (by decide) (by decide)).mpr (by decide),
    (uniform_iff (by decide) (by decide)).mpr (by decide), ?_⟩
  obtain ⟨R, hR, h⟩ := eventually_infinite (m := 3) (n := 4) (by decide) (by decide)
    (by decide) z
  exact ⟨R, hR, fun r hr k hk ↦ (fits_iff (h r hr) hk).mpr le_rfl⟩

/-- The radius for all dimensions cannot be uniform in the seed, even for mixed orders. -/
theorem no_common_radius (r : ℝ) :
    ∃ z : ℂ, ¬Carries (orbit 2 5 r r z) 2 ∧
      ∃ R : ℝ, r < R ∧ ∀ k : ℕ, 2 ≤ k → Fits (orbit 2 5 R R z) (2 * k) k := by
  let p : ℂ := ↑(r + 2)
  have hp : p ∉ diskUnion r r := by
    intro h
    have hb := norm_le_of_mem_diskUnion h
    simp only [p, max_self, Complex.norm_real, Real.norm_eq_abs] at hb
    linarith [le_abs_self (r + 2)]
  refine ⟨p, ?_, ?_⟩
  · have hs : orbit 2 5 r r p ⊆ {p} := by
      rintro _ ⟨g, hg, rfl⟩
      exact apply_eq_of_notMem_diskUnion hg hp
    rintro ⟨_, hf⟩
    have hc := (hf.sites le_rfl).trans (Set.encard_mono hs)
    rw [Set.encard_singleton, ← Nat.cast_one (R := ℕ∞), ENat.natCast_le_natCast] at hc
    omega
  obtain ⟨R, _, h⟩ := eventually_infinite (m := 2) (n := 5) (by decide) (by decide)
    (by decide) p
  refine ⟨max (r + 1) R, lt_of_lt_of_le (by linarith) (le_max_left ..), fun k hk ↦ ?_⟩
  exact (fits_iff (h _ (le_max_right ..)) hk).mpr le_rfl

/-- An empty domain hides the failure at every individual seed. -/
theorem empty_exception (z : ℂ) (d : ℕ) :
    Bound 5 2 ∅ Carries 0 ∧ ¬Bound 5 2 {z} Tight d := by
  refine ⟨(bound_iff (by decide) (by decide)).mpr (by simp), ?_⟩
  rw [tight_iff (by decide) (by decide), fixed_iff (by decide) (by decide)]
  exact fun h ↦ (by decide : Nat.lcm 5 2 ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) h.1

#print axioms Growth.grid
#print axioms Growth.square
#print axioms Growth.half
#print axioms Growth.real
#print axioms Growth.eventually_infinite
#print axioms Growth.Bound.tight
#print axioms Growth.bound_iff
#print axioms Growth.tight_iff
#print axioms Growth.fixed_iff
#print axioms Growth.uniform_iff
#print axioms common_constant
#print axioms mixed_square
#print axioms mixed_degree
#print axioms line_iff
#print axioms half_window
#print axioms incompatible_orders
#print axioms no_common_radius
#print axioms empty_exception

end GrowthSynthesisReview
