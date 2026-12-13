/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-!
# Integrals of functions determined by moving interval tests

Each endpoint `a` moves to `a + t * D a`, where `D` is a rational-linear map.
A rational-valued function supported in a moving bounded interval and determined by finitely
many such interval tests is integrable at every parameter. Near zero its integral moves by the
same rule as an endpoint.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace TDCSG

/-- The closed interval whose endpoints move by the affine rule given by `D`. -/
def movingIcc (D : ℝ →ₗ[ℚ] ℝ) (t l u : ℝ) : Set ℝ :=
  Icc (l + t * D l) (u + t * D u)

/-- At parameter zero the endpoints of a moving interval are unchanged. -/
@[simp] theorem movingIcc_zero (D : ℝ →ₗ[ℚ] ℝ) (l u : ℝ) :
    movingIcc D 0 l u = Icc l u := by
  simp [movingIcc]

/-- The zero map gives a constant interval. -/
@[simp] theorem movingIcc_zero_map (t l u : ℝ) :
    movingIcc 0 t l u = Icc l u := by
  simp [movingIcc]

/-- Each member of the family is integrable and its integral near zero moves by the endpoint
rule given by `D`. -/
structure HasMovingIntegral (D : ℝ →ₗ[ℚ] ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  integrable (t : ℝ) : Integrable (f t)
  eventually_integral_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
    (∫ x, f t x) = (∫ x, f 0 x) + t * D (∫ x, f 0 x)

variable {D : ℝ →ₗ[ℚ] ℝ}

/-- The zero family has a moving integral. -/
theorem HasMovingIntegral.zero : HasMovingIntegral D (fun _ _ ↦ 0) := by
  exact ⟨fun _ ↦ integrable_zero _ _ _, Eventually.of_forall fun _ ↦ by simp⟩

/-- Pointwise sums preserve the integral rule. -/
theorem HasMovingIntegral.add {f g : ℝ → ℝ → ℝ}
    (hf : HasMovingIntegral D f) (hg : HasMovingIntegral D g) :
    HasMovingIntegral D (fun t x ↦ f t x + g t x) := by
  refine ⟨fun t ↦ (hf.integrable t).add (hg.integrable t), ?_⟩
  filter_upwards [hf.eventually_integral_eq, hg.eventually_integral_eq] with t hft hgt
  rw [integral_add (hf.integrable t) (hg.integrable t),
    integral_add (hf.integrable 0) (hg.integrable 0), hft, hgt, map_add]
  ring

/-- Pointwise differences preserve the integral rule. -/
theorem HasMovingIntegral.sub {f g : ℝ → ℝ → ℝ}
    (hf : HasMovingIntegral D f) (hg : HasMovingIntegral D g) :
    HasMovingIntegral D (fun t x ↦ f t x - g t x) := by
  refine ⟨fun t ↦ (hf.integrable t).sub (hg.integrable t), ?_⟩
  filter_upwards [hf.eventually_integral_eq, hg.eventually_integral_eq] with t hft hgt
  rw [integral_sub (hf.integrable t) (hg.integrable t),
    integral_sub (hf.integrable 0) (hg.integrable 0), hft, hgt, map_sub]
  ring

/-- Finite pointwise sums preserve the integral rule. -/
theorem HasMovingIntegral.sum {ι : Type*} {f : ι → ℝ → ℝ → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, HasMovingIntegral D (f i)) :
    HasMovingIntegral D (fun t x ↦ ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasMovingIntegral.zero (D := D))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The position of a moving endpoint at parameter `t`. -/
noncomputable abbrev moveEndpoint (D : ℝ →ₗ[ℚ] ℝ) (t a : ℝ) : ℝ := a + t * D a

/-- Any fixed comparison of endpoints persists for small parameters. -/
theorem eventually_moveEndpoint_le {a b : ℝ} (h : a ≤ b) :
    ∀ᶠ t in 𝓝 (0 : ℝ), moveEndpoint D t a ≤ moveEndpoint D t b := by
  rcases h.eq_or_lt with rfl | h
  · exact Eventually.of_forall fun _ ↦ le_rfl
  · have hc (x : ℝ) : ContinuousAt (fun t ↦ moveEndpoint D t x) (0 : ℝ) :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact ((hc a).eventually_lt (hc b) (by simpa [moveEndpoint] using h)).mono fun _ ht ↦ ht.le

/-- Near zero, moving two endpoints commutes with taking their maximum and minimum. -/
theorem eventually_moveEndpoint_max_min (a b : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      max (moveEndpoint D t a) (moveEndpoint D t b) = moveEndpoint D t (max a b) ∧
      min (moveEndpoint D t a) (moveEndpoint D t b) = moveEndpoint D t (min a b) := by
  rcases le_total a b with hab | hba
  · filter_upwards [eventually_moveEndpoint_le (D := D) hab] with t ht
    rw [max_eq_right hab, min_eq_left hab, max_eq_right ht, min_eq_left ht]
    exact ⟨rfl, rfl⟩
  · filter_upwards [eventually_moveEndpoint_le (D := D) hba] with t ht
    rw [max_eq_left hba, min_eq_right hba, max_eq_left ht, min_eq_right ht]
    exact ⟨rfl, rfl⟩

private theorem integrable_const_indicator_Icc (a b c : ℝ) :
    Integrable ((Icc a b).indicator (fun _ ↦ c)) :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)

private theorem hasMovingIntegral_Icc {c : ℝ} (hc : ∀ a, D (a * c) = D a * c) (l u : ℝ) :
    HasMovingIntegral D (fun t ↦ (movingIcc D t l u).indicator (fun _ ↦ c)) := by
  have hIntegral (t : ℝ) :
      (∫ x, (movingIcc D t l u).indicator (fun _ ↦ c) x) =
        max (moveEndpoint D t (u - l)) 0 * c := by
    have hsub : moveEndpoint D t u - moveEndpoint D t l = moveEndpoint D t (u - l) := by
      simp only [moveEndpoint, map_sub]
      ring
    rw [movingIcc, integral_indicator_const c measurableSet_Icc, smul_eq_mul, Real.volume_real_Icc,
      hsub]
  refine ⟨fun t ↦ ?_, ?_⟩
  · exact integrable_const_indicator_Icc _ _ c
  · filter_upwards [eventually_moveEndpoint_max_min (D := D) (u - l) 0] with t ht
    have hmax : max (moveEndpoint D t (u - l)) 0 = moveEndpoint D t (max (u - l) 0) := by
      simpa only [moveEndpoint, map_zero, mul_zero, add_zero] using ht.1
    rw [hIntegral, hIntegral, hmax]
    simp only [moveEndpoint, zero_mul, add_zero, hc, add_mul, mul_assoc]

private def intervalCell (D : ℝ →ₗ[ℚ] ℝ) (t l u : ℝ) (P N : List (ℝ × ℝ)) : Set ℝ :=
  {x ∈ movingIcc D t l u |
    (∀ p ∈ P, x ∈ movingIcc D t p.1 p.2) ∧ ∀ p ∈ N, x ∉ movingIcc D t p.1 p.2}

private theorem mem_intervalCell_pos_cons {t l u x : ℝ} {p : ℝ × ℝ} {P N : List (ℝ × ℝ)} :
    x ∈ intervalCell D t l u (p :: P) N ↔
      x ∈ intervalCell D t l u P N ∧ x ∈ movingIcc D t p.1 p.2 := by
  simp only [intervalCell, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
  tauto

private theorem mem_intervalCell_neg_cons {t l u x : ℝ} {p : ℝ × ℝ} {P N : List (ℝ × ℝ)} :
    x ∈ intervalCell D t l u P (p :: N) ↔
      x ∈ intervalCell D t l u P N ∧ x ∉ movingIcc D t p.1 p.2 := by
  simp only [intervalCell, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
  tauto

private theorem intervalCell_pos_cons (D : ℝ →ₗ[ℚ] ℝ) (t l u : ℝ) (p : ℝ × ℝ)
    (P N : List (ℝ × ℝ)) :
    intervalCell D t l u (p :: P) N = intervalCell D t l u P N ∩ movingIcc D t p.1 p.2 :=
  Set.ext fun _ ↦ mem_intervalCell_pos_cons

private theorem exists_intervalCell_eq_Icc (D : ℝ →ₗ[ℚ] ℝ) (t l u : ℝ) (P : List (ℝ × ℝ)) :
    ∃ a b, intervalCell D t l u P [] = Icc a b := by
  induction P with
  | nil =>
    refine ⟨moveEndpoint D t l, moveEndpoint D t u, ?_⟩
    change intervalCell D t l u [] [] = movingIcc D t l u
    simp [intervalCell]
  | cons p P ih =>
    obtain ⟨a, b, hab⟩ := ih
    rw [intervalCell_pos_cons, hab, movingIcc, Icc_inter_Icc]
    exact ⟨_, _, rfl⟩

private theorem exists_eventually_intervalCell_eq_movingIcc (D : ℝ →ₗ[ℚ] ℝ) (l u : ℝ)
    (P : List (ℝ × ℝ)) :
    ∃ a b, ∀ᶠ t in 𝓝 (0 : ℝ), intervalCell D t l u P [] = movingIcc D t a b := by
  induction P with
  | nil => exact ⟨l, u, Eventually.of_forall fun _ ↦ by simp [intervalCell]⟩
  | cons p P ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨max a p.1, min b p.2, ?_⟩
    filter_upwards [hab, eventually_moveEndpoint_max_min (D := D) a p.1,
      eventually_moveEndpoint_max_min (D := D) b p.2] with t hcell hlow hupp
    rw [intervalCell_pos_cons, hcell, movingIcc, movingIcc, Icc_inter_Icc]
    change Icc (max (moveEndpoint D t a) (moveEndpoint D t p.1))
      (min (moveEndpoint D t b) (moveEndpoint D t p.2)) = _
    rw [hlow.1, hupp.2]
    rfl

private theorem hasMovingIntegral_const_indicator_cell {c : ℝ} (hc : ∀ a, D (a * c) = D a * c)
    (l u : ℝ) (P N : List (ℝ × ℝ)) :
    HasMovingIntegral D (fun t ↦ (intervalCell D t l u P N).indicator (fun _ ↦ c)) := by
  classical
  induction N generalizing P with
  | nil =>
    obtain ⟨a, b, hab⟩ := exists_eventually_intervalCell_eq_movingIcc D l u P
    have h₀ := hab.self_of_nhds
    refine ⟨fun t ↦ ?_, ?_⟩
    · obtain ⟨l', u', ht⟩ := exists_intervalCell_eq_Icc D t l u P
      rw [ht]
      exact integrable_const_indicator_Icc l' u' c
    · filter_upwards [hab, (hasMovingIntegral_Icc hc a b).eventually_integral_eq] with t ht ht'
      simpa only [ht, h₀] using ht'
  | cons p N ih =>
    -- Excluding one interval subtracts the part of the cell that lies inside it.
    have hsplit :
        (fun t ↦ (intervalCell D t l u P (p :: N)).indicator (fun _ ↦ c)) =
          fun t x ↦ (intervalCell D t l u P N).indicator (fun _ ↦ c) x -
            (intervalCell D t l u (p :: P) N).indicator (fun _ ↦ c) x := by
      funext t x
      by_cases hx : x ∈ intervalCell D t l u P N <;>
        by_cases hp : x ∈ movingIcc D t p.1 p.2 <;>
        simp [Set.indicator, mem_intervalCell_pos_cons,
          mem_intervalCell_neg_cons, hx, hp]
    rw [hsplit]
    exact (ih P).sub (ih (p :: P))

private theorem hasMovingIntegral_indicator_cell {f : ℝ → ℝ → ℝ} {l u : ℝ}
    (hscale : ∀ t x a, D (a * f t x) = D a * f t x) (P N T : List (ℝ × ℝ))
    (hread : ∀ t x s y, x ∈ intervalCell D t l u P N → y ∈ intervalCell D s l u P N →
      (∀ p ∈ T, x ∈ movingIcc D t p.1 p.2 ↔ y ∈ movingIcc D s p.1 p.2) → f t x = f s y) :
    HasMovingIntegral D (fun t ↦ (intervalCell D t l u P N).indicator (f t)) := by
  classical
  induction T generalizing P N with
  | nil =>
    by_cases h : ∃ t x, x ∈ intervalCell D t l u P N
    · obtain ⟨s, y, hy⟩ := h
      have heq : (fun t ↦ (intervalCell D t l u P N).indicator (f t)) =
          fun t ↦ (intervalCell D t l u P N).indicator (fun _ ↦ f s y) := by
        funext t x
        by_cases hx : x ∈ intervalCell D t l u P N
        · simpa only [indicator_of_mem hx] using hread t x s y hx hy (by simp)
        · simp only [indicator_of_notMem hx]
      rw [heq]
      exact hasMovingIntegral_const_indicator_cell (hscale s y) l u P N
    · have heq : (fun t ↦ (intervalCell D t l u P N).indicator (f t)) = fun _ _ ↦ 0 := by
        funext t x
        exact indicator_of_notMem (fun hx ↦ h ⟨t, x, hx⟩) _
      rw [heq]
      exact HasMovingIntegral.zero
  | cons p T ih =>
    -- Resolve the next test by splitting the cell into its two possible outcomes.
    have hpos :
        HasMovingIntegral D (fun t ↦ (intervalCell D t l u (p :: P) N).indicator (f t)) := by
      apply ih
      intro t x s y hx hy htests
      rw [mem_intervalCell_pos_cons] at hx hy
      apply hread t x s y hx.1 hy.1
      simpa only [List.mem_cons, forall_eq_or_imp] using And.intro (iff_of_true hx.2 hy.2) htests
    have hneg :
        HasMovingIntegral D (fun t ↦ (intervalCell D t l u P (p :: N)).indicator (f t)) := by
      apply ih
      intro t x s y hx hy htests
      rw [mem_intervalCell_neg_cons] at hx hy
      apply hread t x s y hx.1 hy.1
      simpa only [List.mem_cons, forall_eq_or_imp] using And.intro (iff_of_false hx.2 hy.2) htests
    have hsplit : (fun t ↦ (intervalCell D t l u P N).indicator (f t)) =
        fun t x ↦ (intervalCell D t l u (p :: P) N).indicator (f t) x +
          (intervalCell D t l u P (p :: N)).indicator (f t) x := by
      funext t x
      by_cases hx : x ∈ intervalCell D t l u P N <;>
        by_cases hp : x ∈ movingIcc D t p.1 p.2 <;>
        simp [Set.indicator, mem_intervalCell_pos_cons,
          mem_intervalCell_neg_cons, hx, hp]
    rw [hsplit]
    exact hpos.add hneg

private theorem hasMovingIntegral_of_interval_tests_aux {f : ℝ → ℝ → ℝ} {l u : ℝ}
    {S : Set (ℝ × ℝ)} (hS : S.Finite)
    (hsupp : ∀ t x, x ∉ movingIcc D t l u → f t x = 0)
    (hscale : ∀ t x a, D (a * f t x) = D a * f t x)
    (hread : ∀ t x s y,
      (∀ p ∈ S, x ∈ movingIcc D t p.1 p.2 ↔ y ∈ movingIcc D s p.1 p.2) → f t x = f s y) :
    HasMovingIntegral D f := by
  classical
  have h : HasMovingIntegral D (fun t ↦ (intervalCell D t l u [] []).indicator (f t)) := by
    apply hasMovingIntegral_indicator_cell hscale [] [] hS.toFinset.toList
    intro t x s y _ _ htests
    apply hread t x s y
    simpa using htests
  have heq : (fun t ↦ (intervalCell D t l u [] []).indicator (f t)) = f := by
    funext t x
    by_cases hx : x ∈ movingIcc D t l u
    · simp [intervalCell, Set.indicator, hx]
    · simp [intervalCell, Set.indicator, hx, hsupp t x hx]
  exact heq ▸ h

/-- A rational-valued family supported in a moving interval has a moving integral if its
values are determined across parameters by finitely many moving closed interval tests. -/
theorem hasMovingIntegral_of_interval_tests {f : ℝ → ℝ → ℝ} {l u : ℝ}
    {S : Set (ℝ × ℝ)} (hS : S.Finite)
    (hsupp : ∀ t x, x ∉ movingIcc D t l u → f t x = 0)
    (hrat : ∀ t x, ∃ q : ℚ, (q : ℝ) = f t x)
    (hread : ∀ t x s y,
      (∀ p ∈ S, x ∈ movingIcc D t p.1 p.2 ↔ y ∈ movingIcc D s p.1 p.2) → f t x = f s y) :
    HasMovingIntegral D f := by
  refine hasMovingIntegral_of_interval_tests_aux hS hsupp (fun t x a ↦ ?_) hread
  obtain ⟨q, hq⟩ := hrat t x
  rw [← hq, mul_comm a, mul_comm (D a)]
  simpa only [Rat.smul_def] using D.map_smul q a

/-- A function supported in a bounded closed interval and determined by finitely many
closed interval tests is integrable. -/
theorem integrable_of_interval_tests {f : ℝ → ℝ} {l u : ℝ} {S : Set (ℝ × ℝ)}
    (hS : S.Finite) (hsupp : ∀ x ∉ Icc l u, f x = 0)
    (hread : ∀ x y, (∀ p ∈ S, x ∈ Icc p.1 p.2 ↔ y ∈ Icc p.1 p.2) → f x = f y) :
    Integrable f := by
  have h : HasMovingIntegral 0 (fun _ ↦ f) :=
    hasMovingIntegral_of_interval_tests_aux hS
      (fun t x ↦ by simpa using hsupp x)
      (fun _ _ _ ↦ by simp)
      (fun t x s y ↦ by simpa using hread x y)
  exact h.integrable 0

end TDCSG
