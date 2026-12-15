/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RotationCentresPrices
public import TDCSG.Family.ApproximateSpinReturn
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Finite tests for persistent rotation and spin returns

For factors of order not dividing twelve, the infimum of two-word prices
equals the critical radius exactly when one critical seed supports the
prescribed loop at every scale. At sextic orders this implies all-phase
placement for every irrational real slope of the rotation field in (0,1).
At seven a placement gap leaves only finitely many nontrivial centres in
one common enlargement.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.RotationCentres

open Set Family Supercritical Sturmian CubicRank

variable {n : ℕ} {r s c : ℝ} {p q u : ℂ}

/-- Infinite orbits of exact centres have critical infimum precisely when
a single critical seed supports the prescribed loop at every scale. -/
theorem orbitRadii_iff (hu : u ≠ 1) :
    IsGLB (orbitRadii n u) (criticalRadius n) ↔
      ∃ p, ∀ ε > 0, FrameChain n (criticalRadius n) ε p p u := by
  rw [exists_chain_iff hu]
  constructor
  · intro h s hs
    obtain ⟨t, ⟨p, hp, hi⟩, -, ht⟩ := h.exists_between hs
    exact ⟨p, mono ht.le hp, hi.mono (orbit_mono _ _ ht.le ht.le _)⟩
  intro h
  refine ⟨?_, fun _ hb ↦ le_of_forall_gt_imp_ge_of_dense fun _ hr ↦ hb (h _ hr)⟩
  rintro _ ⟨_, -, hi⟩
  exact criticalRadius_le (infinite_GG_of_infinite_orbit hi)

/-- Infinitely many centres at every enlargement are equivalent to a persistent
loop. The centres need not be known to share an orbit. -/
theorem infinite_iff_chain (hn : n ≠ 0) (hu : u ^ 12 ≠ 1) :
    (∀ s > criticalRadius n, (sites n s u).Infinite) ↔
      ∃ p, ∀ ε > 0, FrameChain n (criticalRadius n) ε p p u := by
  have hu₁ : u ≠ 1 := fun h ↦ hu (by rw [h, one_pow])
  constructor
  · intro h
    rw [← orbitRadii_iff hu₁]
    have he := (lower_bounds hn hu (le_refl 11)).2.2
    exact ⟨fun _ hr ↦ criticalRadius_le (infinite_GG_of_infinite_orbit hr.choose_spec.2),
      fun _ hb ↦ le_of_forall_gt_imp_ge_of_dense fun _ hr ↦ (he ▸ hb :
        _ ∈ lowerBounds {r | (sites n r u).Infinite}) (h _ hr)⟩
  exact fun h s hs ↦ orbitRadii_subset hn ((exists_chain_iff hu₁).mp h s hs)

/-- The finite two-word test for a critical loop of a prescribed factor. -/
theorem wordPrices_iff (hn : n ≠ 0) (hu : u ^ 12 ≠ 1) (hc : 11 ≤ c) :
    IsGLB (wordPrices n u c) (criticalRadius n) ↔
      ∃ p, ∀ ε > 0, FrameChain n (criticalRadius n) ε p p u := by
  obtain ⟨h₁, h₂, -⟩ := lower_bounds hn hu hc
  exact (isGLB_congr (h₁.trans h₂)).trans (orbitRadii_iff (fun h ↦ hu (by rw [h, one_pow])))

/-- Prescribing either spin phase gives exactly the two-word price test
for its square. The phase is measured on the lifted disk action. -/
theorem spin_iff {z : ℂ} (hn : n ≠ 0) (hu : (z ^ 2) ^ 12 ≠ 1) (hc : 11 ≤ c) :
    IsGLB (wordPrices n (z ^ 2) c) (criticalRadius n) ↔
      ∃ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
        ∀ r > criticalRadius n, HasApproximateSpinReturn n r p z := by
  rw [wordPrices_iff hn hu hc]
  constructor
  · rintro ⟨p, h⟩
    have hi := (h 1 one_pos).infinite_left
    exact ⟨p, hi, (forall_gt_hasApproximateSpinReturn_iff_forall_pos_frameChain hi).mpr h⟩
  rintro ⟨p, hi, h⟩
  exact ⟨p, (forall_gt_hasApproximateSpinReturn_iff_forall_pos_frameChain hi).mp h⟩

/-- In each enlargement one and the same exact centre works for all field
slopes. The two mechanical words may depend on the slope and on the scale. -/
theorem anchored_above (hn : 3 ≤ n) (hd : n.totient = 6) (hu : u ^ 12 ≠ 1)
    (h : ∀ t > criticalRadius n, (sites n t u).Infinite) (hs : criticalRadius n < s) :
    ∃ p ∈ sites n s u, ∀ a, Irrational a → a ∈ Ioo 0 1 →
      (a : ℂ) ∈ cyclotomicField n → Anchored n s p a := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  obtain ⟨p, hp, q, hq, hne, hd'⟩ := close_pair (fun he ↦ hu (by rw [he, one_pow])) (h r hr)
    (div_pos (sub_pos.mpr hrs) (show (0 : ℝ) < 11 by norm_num))
  exact ⟨p, mono hrs.le hp, fun _ ha ha' hk ↦
    (anchored_eleven hn hd hu hp hq hne ha ha' hk).mono (by linarith)⟩

/-- A placement failure supplies a positive lower bound on separation at
one strict enlargement, uniform across factors of order not dividing twelve. -/
theorem separation (hn : 3 ≤ n) (hd : n.totient = 6) (h : ¬ Placement n) :
    ∃ s > criticalRadius n, ∃ ε > 0, ∀ u : ℂ, u ^ 12 ≠ 1 →
      ∀ p ∈ sites n s u, ∀ q ∈ sites n s u, p ≠ q → ε ≤ dist p q := by
  obtain ⟨δ, hδ, gap⟩ := Scale.uniform_gap hn hd h
  refine ⟨criticalRadius n + δ / 2, by linarith, δ / 2, half_pos hδ, ?_⟩
  intro u hu p hp q hq hne
  by_contra! hz
  have hm := Complex.norm_eq_one_of_pow_eq_one (pow_eq_one (by omega) hp) (by omega)
  have hle : ‖1 - u‖ ≤ 2 := by simpa [hm, one_add_one_eq_two] using norm_sub_le (1 : ℂ) u
  exact (gap p).1 (line_of_pair hn hd hu hp hq hne
    ((mul_le_mul_of_nonneg_right hle dist_nonneg).trans (by linarith)) (by linarith))

/-- The same enlargement leaves only finitely many centres per such factor. -/
theorem finite_at_gap (hn : 3 ≤ n) (hd : n.totient = 6) (h : ¬ Placement n) :
    ∃ s > criticalRadius n, ∀ u : ℂ, u ^ 12 ≠ 1 → (sites n s u).Finite := by
  obtain ⟨s, hs, ε, hε, hsep⟩ := separation hn hd h
  refine ⟨s, hs, fun u hu ↦ ?_⟩
  by_contra hi
  obtain ⟨p, hp, q, hq, hne, hd⟩ := close_pair (fun he ↦ hu (by rw [he, one_pow]))
    (show (sites n s u).Infinite from hi) hε
  exact hd.not_ge (hsep u hu p hp q hq hne)

/-- At seven all nontrivial legal rotations have the same set of centres. -/
theorem seven_sites (r : ℝ) :
    {p | ∃ u : ℂ, u ≠ 1 ∧ p ∈ sites 7 r u} = sites 7 r (Letter.factor 7 .a) := by
  have h := isPrimitiveRoot_factor (n := 7) (by decide)
  ext p
  constructor
  · rintro ⟨u, hu, hp⟩
    rwa [← sites_eq_of_prime (by decide) (pow_eq_one (by decide) hp) hu h.pow_eq_one
      (h.ne_one (by decide))]
  exact fun hp ↦ ⟨_, h.ne_one (by decide), hp⟩

/-- At seven a failed placement leaves just finitely many centres in total,
excluding only the identity factor. -/
theorem seven_finite (h : ¬ Placement 7) :
    ∃ s > criticalRadius 7, {p | ∃ u : ℂ, u ≠ 1 ∧ p ∈ sites 7 s u}.Finite := by
  obtain ⟨s, hs, hf⟩ := finite_at_gap (by decide) (by decide) h
  refine ⟨s, hs, ?_⟩
  rw [seven_sites]
  exact hf _ (mt ((isPrimitiveRoot_factor (by decide : 7 ≠ 0)).pow_eq_one_iff_dvd 12).mp
    (by decide))

/-- Infinitely many nonidentity centres above the first radius suffice at seven,
even when the factor is chosen separately for each radius. -/
theorem seven_placement (h : ∀ s > criticalRadius 7,
    ∃ u ≠ (1 : ℂ), (sites 7 s u).Infinite) : Placement 7 := by
  by_contra hno
  obtain ⟨s, hs, hf⟩ := seven_finite hno
  obtain ⟨u, hu, hi⟩ := h s hs
  exact hi (hf.subset fun _ hp ↦ ⟨u, hu, hp⟩)

end TDCSG.CriticalRadius.RotationCentres
