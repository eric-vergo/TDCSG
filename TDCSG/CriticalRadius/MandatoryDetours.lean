/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameThreshold
public import TDCSG.CriticalRadius.RaySplit
import TDCSG.ForMathlib.LagDisplacements
import Mathlib.Order.Interval.Set.Nat

/-!
# Detours along a critical switch ray

Keep every state in a smaller disk and those states on the original slices whose
pulled-back centres are visited by the ray and whose offsets belong to a prescribed set.
Translation frames in the smaller disk give paths through this graph. An infinite
component still contains a ray on finitely many parallel slices, since injective
walks have a uniform bound on consecutive states in the smaller disk.
-/

@[expose] public section

namespace TDCSG.CriticalRadius

open Complex Metric Relation Set
open scoped Real

/-- A state allowed on a detour in the smaller disk or at a retained original centre. -/
def detourVertex (p : ℂ) (s : ℝ) (a : ℕ → ℂ) (U : Set ℂ) (v : ℂ × ℂ) : Prop :=
  v.2 ∈ ({leftCenter, rightCenter} : Set ℂ) ∧
    (dist p v.1 ≤ s ∨ v.1 ∈ range a ∧ p - v.1 ∈ U)

/-- A normalized switch between two allowed detour states. -/
def detourStep (n : ℕ) (p : ℂ) (s : ℝ) (a : ℕ → ℂ) (U : Set ℂ) (v w : ℂ × ℂ) : Prop :=
  detourVertex p s a U v ∧ detourVertex p s a U w ∧
    ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (w.1 - v.1) = w.2 - v.2

/-- Lift a frame to a detour ending at a normalized state, keeping the rotation exponent
that recovers the value of the frame at the seed. -/
private theorem exists_detour_state_of_reachableFrame {n : ℕ} {p : ℂ} {s : ℝ}
    {a : ℕ → ℂ} {U : Set ℂ} {x c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hx : dist p x ≤ s) {f : ℂ × ℂ} (hf : ReachableFrame n s (c + (p - x)) f) :
    ∃ (z d : ℂ) (k : ℕ), ReflTransGen (detourStep n p s a U) (x, c) (z, d) ∧
      detourVertex p s a U (z, d) ∧ f.1 = Letter.factor n .a ^ k ∧
      f.1 * (c + (p - x)) + f.2 = d + f.1 * (p - z) := by
  let q := Letter.factor n .a
  induction hf with
  | one => exact ⟨x, c, 0, .refl, ⟨hc, Or.inl hx⟩, (pow_zero _).symm, by simp⟩
  | @step u b e _ he hmem ih =>
    obtain ⟨z, d, k, hreach, hv, hu, heval⟩ := ih
    change u = q ^ k at hu
    change u * (c + (p - x)) + b = d + u * (p - z) at heval
    have hu₀ : u ≠ 0 := hu ▸ pow_ne_zero _ (exp_ne_zero _)
    let w := z + (e - d) / u
    have hstep : u * (w - z) = e - d := by
      unfold w
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hu₀]
    have heq : u * (c + (p - x)) + b = e + u * (p - w) := by
      linear_combination heval + hstep
    have hw : dist p w ≤ s := by
      rw [heq, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        hu, norm_pow, Letter.norm_factor, one_pow, one_mul, ← dist_eq_norm] at hmem
      exact hmem
    have hv' : detourVertex p s a U (w, e) := ⟨he, Or.inl hw⟩
    refine ⟨w, e, k + 1, hreach.tail ⟨hv, hv', k, ?_⟩, hv', ?_, ?_⟩
    · exact hu ▸ hstep
    · change q * u = q ^ (k + 1)
      rw [hu, pow_succ']
    · change q * u * (c + (p - x)) + (e + q * (b - e)) = e + q * u * (p - w)
      linear_combination q * heq

/-- A translation frame between evaluations at two subcritical states connects those
states by a detour through the smaller disk. -/
theorem detour_reach_of_reachableFrame {n : ℕ} {p : ℂ} {s : ℝ} {a : ℕ → ℂ} {U : Set ℂ}
    {x y c d : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) (hx : dist p x ≤ s) (hy : dist p y ≤ s)
    (hf : ReachableFrame n s (c + (p - x)) (1, (d + (p - y)) - (c + (p - x)))) :
    ReflTransGen (detourStep n p s a U) (x, c) (y, d) := by
  obtain ⟨z, e, _, hreach, hv, -, heq⟩ :=
    exists_detour_state_of_reachableFrame (a := a) (U := U) hc hx hf
  refine hreach.tail ⟨hv, ⟨hd, Or.inl hy⟩, 0, ?_⟩
  simp only [one_mul, add_sub_cancel] at heq
  simp only [pow_zero, one_mul]
  linear_combination -heq

/-- For a fixed subcritical radius the bound on a consecutive block in the smaller disk
is uniform over all switch rays and phases. -/
theorem exists_uniform_bounded_gap_dist_gt {n : ℕ} {s : ℝ} (hs : s < criticalRadius n) :
    ∃ B : ℕ, ∀ {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}, IsSwitchRay n r p a c →
      ∀ j, ∃ k ≤ B, s < dist p (a (j + k)) := by
  let : Finite (GG n n s s) := finite_GG_of_lt_criticalRadius hs
  let C : Set ℂ := {leftCenter, rightCenter}
  have hC : C.Finite := (finite_singleton rightCenter).insert leftCenter
  let B := C.ncard * Nat.card (GG n n s s)
  refine ⟨B, fun {r p a c} h j ↦ ?_⟩
  by_contra! hsmall
  let E (i : ℕ) := c i + (p - a i)
  let O := orbit n n s s (E j)
  obtain ⟨hO, hcard⟩ := encard_le_coe_iff_finite_ncard_le.mp (encard_orbit_le_card n n s s (E j))
  have heval (k : ℕ) (hk : k ≤ B) : E (j + k) ∈ O := by
    induction k with
    | zero => exact mem_orbit_self _ _ _ _ _
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      obtain ⟨l, hl⟩ := h.step (j + k)
      exact (orbit_eq_of_mem (ih hk')).subset
        (CosetWalk.switch_eval_mem_orbit (h.center (j + k)) (h.center (j + k + 1))
          (hsmall k hk') (hsmall (k + 1) hk) hl)
  have hinj : Function.Injective fun k : ℕ ↦ (c (j + k), E (j + k)) := by
    intro k l hkl
    obtain ⟨hc, he⟩ := Prod.mk.inj hkl
    unfold E at he
    rw [hc] at he
    exact Nat.add_left_cancel (h.injective (Prod.ext (sub_right_inj.mp (add_left_cancel he)) hc))
  have hle : (Iic B).ncard ≤ (C ×ˢ O).ncard :=
    ncard_le_ncard_of_injOn _ (fun k hk ↦ ⟨h.center _, heval k hk⟩) hinj.injOn (hC.prod hO)
  rw [ncard_Iic_nat, ncard_prod] at hle
  exact (Nat.not_succ_le_self B) (hle.trans (Nat.mul_le_mul_left _ hcard))

/-- An injective switch ray cannot spend arbitrarily many consecutive steps in a
subcritical disk. Each such block evaluates into a single finite orbit. -/
theorem IsSwitchRay.exists_bounded_gap_dist_gt {n : ℕ} {r s : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) (hs : s < criticalRadius n) :
    ∃ B : ℕ, ∀ j, ∃ k ≤ B, s < dist p (a (j + k)) := by
  obtain ⟨B, hB⟩ := exists_uniform_bounded_gap_dist_gt hs
  exact ⟨B, hB h⟩

/-- Finite heights outside one subcritical disk already imply finite heights on the
entire ray, since the displacements at each bounded lag form a finite set. -/
theorem IsSwitchRay.finite_heights_of_finite_heights_outside {n : ℕ} (hn : n ≠ 0)
    {r s : ℝ} {p V : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n r p a c)
    (hs : s < criticalRadius n) {T : Set ℝ} (hT : T.Finite)
    (hout : ∀ i, s < dist p (a i) → ((a i - p) / V).im ∈ T) :
    (range fun i ↦ ((a i - p) / V).im).Finite := by
  obtain ⟨B, hB⟩ := h.exists_bounded_gap_dist_gt hs
  have hD : (⋃ k ∈ Iic B, lagDisplacements a k).Finite :=
    (finite_Iic B).biUnion fun k _ ↦
      finite_lagDisplacements (finite_range_switch_displacement hn h.center h.step) k
  refine (hT.image2 (fun z d ↦ z - (d / V).im) hD).subset ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨k, hk, hi⟩ := hB i
  refine ⟨_, hout _ hi, a (i + k) - a i, mem_iUnion₂.mpr ⟨k, hk, mem_range_self i⟩, ?_⟩
  simp only [← sub_im, ← sub_div, sub_sub_sub_cancel_left]

/-- An infinite detour component from the initial state of a critical ray
gives another such ray. Its centres outside the smaller disk belong to the original
range and have offsets in the prescribed set. -/
theorem IsSwitchRay.exists_detour_ray {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} {s : ℝ} {U : Set ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hs : s < criticalRadius n)
    (hu : {v | ReflTransGen (detourStep n p s a U) (a 0, c 0) v}.Infinite) :
    ∃ a' c' : ℕ → ℂ, IsSwitchRay n (criticalRadius n) p a' c' ∧
      (a' 0, c' 0) = (a 0, c 0) ∧ (range a').Infinite ∧
      ∀ i, dist p (a' i) ≤ s ∨ a' i ∈ range a ∧ p - a' i ∈ U := by
  obtain ⟨f, hf₀, hinj, hstep⟩ := SwitchWalk.exists_injective_walk
    (fun v ↦ (SwitchWalk.finite_targets hn v).subset fun _ hw ↦ ⟨hw.2.1.1, hw.2.2⟩) hu
  let a' (i : ℕ) := (f i).1
  let c' (i : ℕ) := (f i).2
  have hcenter (i : ℕ) : c' i ∈ ({leftCenter, rightCenter} : Set ℂ) := (hstep i).1.1
  have hkeep (i : ℕ) : dist p (a' i) ≤ s ∨ a' i ∈ range a ∧ p - a' i ∈ U := (hstep i).1.2
  have hactive (i : ℕ) : dist p (a' i) ≤ criticalRadius n := by
    rcases hkeep i with hi | ⟨⟨j, hj⟩, -⟩
    · exact hi.trans hs.le
    · exact hj ▸ h.active j
  have h' : IsSwitchRay n (criticalRadius n) p a' c' :=
    ⟨hinj, hcenter, hactive, fun i ↦ (hstep i).2.2⟩
  refine ⟨a', c', h', hf₀, ?_, hkeep⟩
  · intro hfin
    refine infinite_range_of_injective hinj ((hfin.prod
      ((finite_singleton rightCenter).insert leftCenter)).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, hcenter i⟩

/-- An infinite detour component from the initial state of a critical parallel slice ray
gives another such ray. Its centres outside the smaller disk belong to the original
range and have offsets in the prescribed set. -/
theorem IsSwitchRay.exists_switch_ray_of_infinite_detour_reach {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} {a c : ℕ → ℂ} {s : ℝ} {U : Set ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (hs : s < criticalRadius n)
    (hu : {v | ReflTransGen (detourStep n p s a U) (a 0, c 0) v}.Infinite) :
    ∃ a' c' : ℕ → ℂ, IsSwitchRay n (criticalRadius n) p a' c' ∧
      (a' 0, c' 0) = (a 0, c 0) ∧ (range a').Infinite ∧
      (range fun i ↦ ((a' i - p) / V).im).Finite ∧
      ∀ i, dist p (a' i) ≤ s ∨ a' i ∈ range a ∧ p - a' i ∈ U := by
  obtain ⟨a', c', h', hzero, hinf, hkeep⟩ := h.exists_detour_ray hn hs hu
  refine ⟨a', c', h', hzero, hinf, h'.finite_heights_of_finite_heights_outside hn hs hf ?_, hkeep⟩
  intro i hi
  obtain ⟨⟨j, hj⟩, -⟩ := (hkeep i).resolve_left hi.not_ge
  exact ⟨j, congrArg (fun z ↦ ((z - p) / V).im) hj⟩

end TDCSG.CriticalRadius
