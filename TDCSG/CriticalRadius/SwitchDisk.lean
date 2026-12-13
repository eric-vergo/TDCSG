/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PreferredSwitch
public import TDCSG.Family.FrameReturnTube
import TDCSG.ForMathlib.RecurrentWalk

/-!
# A disk of limits along one normalized switch walk

An active frame pulls a physical disk centre back to a vertex of the switch graph.
For translation frames ending at `y` from `p`, the pulled-back centre is `c + p - y`.
Independent small shifts give a disk of limits of these centres. A single walk visits
a dense sample of them in every tail.
-/

public section

open Complex Metric Relation Set TDCSG.Family
open scoped Real

namespace TDCSG.CriticalRadius

open CosetWalk (DiskCenter)
open SwitchWalk (restrictedAdj)

variable {n : ℕ} {R s t : ℝ} {p c : ℂ}

/-- Switching between two active disks can be reversed at the same phase. -/
theorem SwitchWalk.restrictedAdj_symm (n : ℕ) (s : ℝ) (p : ℂ) (S : Set ℂ) :
    Std.Symm (restrictedAdj n s p S) := by
  constructor
  rintro u v ⟨hu, hv, k, hk⟩
  refine ⟨hv, hu, k, ?_⟩
  rw [← neg_sub v.1, mul_neg, hk, neg_sub]

/-- A reachable frame sends a reachable pulled-back centre to its physical label.
The allowed set must contain the initial centre and all centres active at radius `t`. -/
theorem ReachableFrame.exists_switch_vertex {f : ℂ × ℂ} (hf : ReachableFrame n t p f)
    (hc : c ∈ DiskCenter) (hp : dist p c ≤ s) (ht : t ≤ s)
    {S : Set ℂ} (hcS : c ∈ S) (hS : closedBall p t ⊆ S) :
    ∃ (k : ℕ) (a d : ℂ), f.1 = Letter.factor n .a ^ k ∧ f.1 * a + f.2 = d ∧
      (a ∈ S ∧ dist p a ≤ s ∧ d ∈ DiskCenter) ∧
      ReflTransGen (restrictedAdj n s p S) (c, c) (a, d) := by
  induction hf with
  | one =>
    exact ⟨0, c, c, (pow_zero _).symm, by simp, ⟨hcS, hp, hc⟩, .refl⟩
  | @step u b d _ hd hmem ih =>
    obtain ⟨k, a', d', hk, ha', hv, hpath⟩ := ih
    change u = Letter.factor n .a ^ k at hk
    change u * a' + b = d' at ha'
    have hu : ‖u‖ = 1 := by rw [hk, norm_pow, Letter.norm_factor, one_pow]
    -- Composing with the rotation about d preserves the preimage a of d.
    let a := (d - b) / u
    have ha : u * a + b = d := by
      have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
      dsimp only [a]
      rw [mul_div_cancel₀ _ hu₀, sub_add_cancel]
    have hpa : dist p a ≤ t := by
      have hdist : dist (u * p + b) d = dist p a := by
        rw [← ha, dist_add_right, dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul, dist_eq_norm]
      exact hdist ▸ mem_closedBall.mp hmem
    have hw : a ∈ S ∧ dist p a ≤ s ∧ d ∈ DiskCenter :=
      ⟨hS (mem_closedBall'.mpr hpa), hpa.trans ht, hd⟩
    refine ⟨k + 1, a, d, by dsimp only; rw [hk, pow_succ'], ?_, hw, hpath.tail ⟨hv, hw, k, ?_⟩⟩
    · dsimp only
      linear_combination Letter.factor n .a * ha
    · change Letter.factor n .a ^ k * (a - a') = d - d'
      rw [← hk]
      linear_combination ha - ha'

/-- Pulling back a physical disk centre by an active frame gives a reachable switch
vertex whenever the seed is strictly inside that pulled-back disk. -/
theorem ReachableFrame.exists_pow_and_switch_path {f : ℂ × ℂ} (hf : ReachableFrame n t p f)
    (hc : c ∈ DiskCenter) (hp : dist p c < s) (ht : t < s) :
    ∃ k : ℕ, f.1 = Letter.factor n .a ^ k ∧
      ∀ d ∈ DiskCenter, ∀ a : ℂ, f.1 * a + f.2 = d → dist p a < s →
        ReflTransGen (restrictedAdj n s p (ball p s)) (c, c) (a, d) := by
  obtain ⟨k, a, d, hk, ha, hv, hpath⟩ := hf.exists_switch_vertex hc hp.le ht.le
    (mem_ball'.mpr hp) (closedBall_subset_ball ht)
  refine ⟨k, hk, fun e he a' ha' hpa' ↦ hpath.tail
    ⟨hv, ⟨mem_ball'.mpr hpa', hpa'.le, he⟩, k, ?_⟩⟩
  change Letter.factor n .a ^ k * (a' - a) = e - d
  rw [← hk]
  linear_combination ha' - ha

/-- A translation endpoint in the original physical disk unfolds to a path ending
at the same label with the opposite displacement. -/
theorem switch_path_of_mem_frameEndpoints {y : ℂ} (hn : n ≠ 0) (hc : c ∈ DiskCenter)
    (hp : dist p c < s) (ht : t < s) (hy : y ∈ frameEndpoints n t p 1) (hd : dist y c < s) :
    ReflTransGen (restrictedAdj n s p (ball p s)) (c, c) (c + p - y, c) := by
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hy
  obtain ⟨_, _, hpath⟩ := hf.exists_pow_and_switch_path hc hp ht
  refine hpath c hc _ (by dsimp only; ring) ?_
  rwa [dist_comm, show dist (c + p - y) p = dist y c by
    simpa only [add_sub_cancel_left] using dist_sub_left (c + p) y c]

/-- With independent small shifts at every larger radius, the reachable switch
centres at the initial label approximate a disk of radius equal to the increase. -/
theorem closedBall_subset_closure_switch_centers (hn : n ≠ 0)
    (hb : ∀ t > R, HasSmallFrameBasis n t p) (hc : c ∈ DiskCenter)
    (hp : dist p c ≤ R) (hs : R < s) :
    closedBall c (s - R) ⊆ closure
      {a : ℂ | ReflTransGen (restrictedAdj n s p (ball p s)) (c, c) (a, c)} := by
  rw [← closure_ball c (sub_pos.mpr hs).ne']
  refine closure_minimal ?_ isClosed_closure
  intro a ha
  obtain ⟨t, ht, hts⟩ := exists_between (lt_sub_iff_add_lt.mp (mem_ball.mp ha))
  let T (y : ℂ) := c + p - y
  have hd : dist (T a) p = dist a c := by
    simpa only [T, add_sub_cancel_left] using dist_sub_left (c + p) a c
  have hmem : T a ∈ closure (frameEndpoints n t p 1) :=
    ball_subset_closure_frameEndpoints_of_forall_gt_hasSmallFrameBasis hb
      (mem_ball.mpr (hd.trans_lt (lt_sub_iff_add_lt.mpr ht)))
  have hc' : T a ∈ ball c s := by
    refine mem_ball.mpr ((dist_triangle (T a) p c).trans_lt ?_)
    rw [hd]
    exact (add_le_add_right hp _).trans_lt (ht.trans hts)
  have hmap : MapsTo T (ball c s ∩ frameEndpoints n t p 1)
      {a : ℂ | ReflTransGen (restrictedAdj n s p (ball p s)) (c, c) (a, c)} :=
    fun _ hy ↦ switch_path_of_mem_frameEndpoints hn hc (hp.trans_lt hs) hts hy.2
      (mem_ball.mp hy.1)
  simpa only [T, sub_sub_cancel] using
    hmap.closure (by unfold T; fun_prop) (isOpen_ball.inter_closure ⟨hc', hmem⟩)

/-- When independent small shifts exist at every larger radius, one normalized
switch walk stays strictly active and approximates the full disk of the radius
increase in every tail, even using only visits to the initial physical label.
The walk may repeat vertices. -/
theorem exists_switch_walk_of_forall_gt_hasSmallFrameBasis (hn : n ≠ 0)
    (hb : ∀ t > R, HasSmallFrameBasis n t p)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hp : dist p c ≤ R) (hs : R < s) :
    ∃ a d : ℕ → ℂ, a 0 = c ∧ d 0 = c ∧
      (∀ i, d i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) < s) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = d (i + 1) - d i) ∧
      ∀ m : ℕ, closedBall c (s - R) ⊆ closure (a '' {i | m ≤ i ∧ d i = c}) := by
  let E := restrictedAdj n s p (ball p s)
  have : Std.Symm E := SwitchWalk.restrictedAdj_symm n s p (ball p s)
  have hpc : dist p c < s := hp.trans_lt hs
  have hloop : E (c, c) (c, c) :=
    ⟨⟨mem_ball'.mpr hpc, hpc.le, hc⟩, ⟨mem_ball'.mpr hpc, hpc.le, hc⟩, 0, by simp⟩
  obtain ⟨D, hD, hsub, hd⟩ := TopologicalSpace.exists_countable_dense_subset
    {a : ℂ | ReflTransGen E (c, c) (a, c)}
  obtain ⟨v, hv, he, hvis⟩ := exists_recurrent_walk hloop (hD.image fun a ↦ (a, c))
    (by rintro _ ⟨a, ha, rfl⟩; exact hsub ha)
  refine ⟨fun i ↦ (v i).1, fun i ↦ (v i).2, congrArg Prod.fst hv, congrArg Prod.snd hv,
    fun i ↦ (he i).1.2.2, fun i ↦ mem_ball'.mp (he i).1.1, fun i ↦ (he i).2.2, fun m ↦ ?_⟩
  refine (closedBall_subset_closure_switch_centers hn hb hc hp hs).trans
    ((closure_minimal hd isClosed_closure).trans (closure_mono ?_))
  intro a ha
  obtain ⟨i, hi, heq⟩ := hvis m (a, c) (mem_image_of_mem _ ha)
  exact ⟨i, ⟨hi, congrArg Prod.snd heq⟩, congrArg Prod.fst heq⟩

end TDCSG.CriticalRadius
