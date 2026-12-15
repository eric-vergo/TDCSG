/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.FiniteFreedomBall
public import TDCSG.Physics.FiniteFreedomPacking
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cost of simultaneous free-word separation

The substitutions in `distinguish` may vary with the finite list. A fixed
block budget fails on large balls even if we can choose the substitution and
a fixed number of test sites afresh and compare all spin inputs there.
-/

@[expose] public noncomputable section

open Set Filter Equiv Metric TDCSG.Family TDCSG.Physics.SpinMask
open TDCSG.Walls.MixedSpelling TDCSG.Supercritical

namespace TDCSG.Physics.SpinWrap

variable {m n k D : ℕ} {r q : ℝ} {σ : Type*} [Fintype σ]

private theorem spelling (m n : ℕ) (r : ℝ) (u : Bool → Word)
    (hu : ∀ i, (u i).length ≤ D) (g : FreeGroup Bool) :
    ∃ w : Word, w.length ≤ g.toWord.length * D ∧
      (eval m n r w).1 = FreeGroup.lift (fun i ↦ (eval m n r (u i)).1) g ∧
      (eval m n r w).2 = FreeGroup.lift (fun i ↦ (eval m n r (u i)).2) g := by
  suffices ∀ l : List (Bool × Bool), ∃ w : Word, w.length ≤ l.length * D ∧
      (eval m n r w).1 = FreeGroup.lift (fun i ↦ (eval m n r (u i)).1) (FreeGroup.mk l) ∧
      (eval m n r w).2 = FreeGroup.lift (fun i ↦ (eval m n r (u i)).2) (FreeGroup.mk l) by
    simpa only [FreeGroup.mk_toWord] using this g.toWord
  intro l
  simp only [FreeGroup.lift_mk]
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons b l ih =>
    obtain ⟨w, hw, h₁, h₂⟩ := ih
    obtain ⟨i, b⟩ := b
    refine ⟨(if b then u i else undo (u i)) ++ w, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul, add_comm _ D]
      exact Nat.add_le_add (by cases b <;> simpa [undo] using hu i) hw
    · cases b <;> simp [h₁]
    · cases b <;> simp [h₂]

private theorem on_ball (m n : ℕ) (r : ℝ) (k : ℕ) (u : Bool → Word)
    (hu : ∀ i, (u i).length ≤ D) :
    ∃ w : ↥(freeBall k) → Word, (∀ g, (w g).length ≤ k * D) ∧
      (∀ g, (eval m n r (w g)).1 = FreeGroup.lift (fun i ↦ (eval m n r (u i)).1) g.val) ∧
      ∀ g, (eval m n r (w g)).2 = FreeGroup.lift (fun i ↦ (eval m n r (u i)).2) g.val := by
  choose w hw h₁ h₂ using fun g : ↥(freeBall k) ↦ spelling m n r u hu g.val
  exact ⟨w, fun g ↦ (hw g).trans (Nat.mul_le_mul_right D (mem_freeBall.mp g.property)), h₁, h₂⟩

private theorem ball_size (k : ℕ) :
    (Fintype.card ↥(freeBall k) : ℝ) = 2 * 3 ^ k - 1 := by
  rw [Fintype.card_coe, eq_sub_iff_add_eq]
  exact_mod_cast freeBall_card k

/-- Separating the free ball by simultaneous planar observations. -/
theorem free_ball_cost (hP : 3 ≤ m.lcm n) (hr : 0 < r)
    (x : σ → ℂ) (u : Bool → Word) (hu : ∀ i, (u i).length ≤ D)
    (hinj : InjOn (fun g j ↦ FreeGroup.lift (fun i ↦ (eval m n r (u i)).1) g (x j))
      {g | g.toWord.length ≤ k}) :
    2 * (3 : ℝ) ^ k - 1 ≤
      ((m.lcm n : ℝ) * siteBound (m.lcm n) (r + 1) (k * D)) ^ Fintype.card σ := by
  obtain ⟨w, hw, h₁, _⟩ := on_ball m n r k u hu
  rw [← ball_size]
  refine endpoint_bound hP hr x w hw ?_
  intro g h he
  exact Subtype.ext (hinj (mem_freeBall.mp g.property) (mem_freeBall.mp h.property)
    (by simpa only [h₁] using he))

/-- Even comparing the action on all spinors at all the probes leaves an
exponential requirement on the spelling budget at any fixed probe count. -/
theorem spin_ball_cost (hP : 3 ≤ m.lcm n) (hr : 0 < r)
    (x : σ → ℂ) (u : Bool → Word) (hu : ∀ i, (u i).length ≤ D)
    (hinj : InjOn (fun g j v ↦ FreeGroup.lift (fun i ↦ (eval m n r (u i)).2) g
      (frame (x j) v)) {g | g.toWord.length ≤ k}) :
    2 * (3 : ℝ) ^ k - 1 ≤
      (2 * (m.lcm n : ℝ) * siteBound (m.lcm n) (r + 1) (k * D)) ^ Fintype.card σ := by
  obtain ⟨w, hw, _, h₂⟩ := on_ball m n r k u hu
  rw [← ball_size]
  refine fibre_bound hP hr x w hw ?_
  intro g h he
  exact Subtype.ext (hinj (mem_freeBall.mp g.property) (mem_freeBall.mp h.property)
    (by simpa only [h₂] using he))

/-- For the stronger conclusion of `distinguish` the dependence on the
physical radius and the slope label both disappear. -/
theorem distinguish_cost (hP : 3 ≤ m.lcm n) (hr : 0 < r) (hq : 0 ≤ q)
    (u : Bool → Word) (hu : ∀ i, (u i).length ≤ D) (X : FreeGroup Bool ↪ ℂ)
    (hx : ∀ g, X g ∈ ball 0 q)
    (hf : ∀ g : FreeGroup Bool, g.toWord.length ≤ k → ∀ v,
      FreeGroup.lift (fun i ↦ (eval m n r (u i)).2) g (frame (X 1) v) = frame (X g) v) :
    2 * (3 : ℝ) ^ k - 1 ≤ siteBound (m.lcm n) q (k * D) := by
  obtain ⟨w, hw, _, h₂⟩ := on_ball m n r k u hu
  rw [← ball_size]
  refine matching_bound hP hr hq (X 1) w hw (fun g ↦ X g)
    (fun g ↦ by simpa using (mem_ball.mp (hx g)).le)
    (X.injective.comp Subtype.val_injective) ?_
  intro g v
  rw [h₂, hf g (mem_freeBall.mp g.property)]

/-- No bounded substitution budget can suffice, even with a new choice of
probes for each radius of the free ball. -/
theorem eventual_collision (hP : 3 ≤ m.lcm n) (hr : 0 < r) (D : ℕ)
    (σ : Type*) [Finite σ] :
    ∀ᶠ k : ℕ in atTop, ∀ (x : σ → ℂ) (u : Bool → Word), (∀ i, (u i).length ≤ D) →
      ¬InjOn (fun g j v ↦ FreeGroup.lift (fun i ↦ (eval m n r (u i)).2) g
        (frame (x j) v)) {g | g.toWord.length ≤ k} := by
  let := Fintype.ofFinite σ
  let e := (m.lcm n).totient - 2
  let c := 2 * (m.lcm n : ℝ) * (1 + 4 * (r + 1)) ^ 2 * (4 * D + 1 : ℝ) ^ e
  let t := Fintype.card σ
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt (e * t)
    (by norm_num : (1 : ℝ) < 3)).const_mul (c ^ t)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds zero_lt_one)]
    with k hk hlt x u hu hinj
  have hcost := spin_ball_cost hP hr x u hu hinj
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : c ^ t * (k : ℝ) ^ (e * t) < 3 ^ k := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hlt
    exact hlt
  refine hsmall.not_ge ?_
  calc
    (3 : ℝ) ^ k ≤ 2 * 3 ^ k - 1 := by linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 3)]
    _ ≤ _ := hcost
    _ ≤ (2 * (m.lcm n : ℝ) * ((1 + 4 * (r + 1)) ^ 2 *
          (4 * ((k * D : ℕ) : ℝ) + 1) ^ e)) ^ t := by
      exact pow_le_pow_left₀ (by unfold siteBound; positivity)
        (mul_le_mul_of_nonneg_left (siteBound_le hP (by positivity : 0 ≤ r + 1) _)
          (by positivity)) _
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow, Nat.cast_mul]
      dsimp only [c, e]
      rw [mul_assoc _ ((4 * (D : ℝ) + 1) ^ _) _, ← mul_pow (4 * (D : ℝ) + 1),
        mul_assoc (2 * _) ((1 + 4 * (r + 1)) ^ 2) _]
      gcongr
      nlinarith

/-- A fixed substitution has no free orbit, even on the full moving-frame
input-output functions at finitely many prescribed sites. -/
theorem no_free_fibres {τ : Type*} [Finite τ] (hP : 3 ≤ m.lcm n) (hr : 0 < r)
    (x : τ → ℂ) (u : Bool → Word) :
    ¬ Function.Injective (fun g j v ↦ FreeGroup.lift (fun i ↦ (eval m n r (u i)).2) g
      (frame (x j) v)) := by
  obtain ⟨k, hk⟩ := (eventual_collision hP hr (max (u false).length (u true).length) τ).exists
  exact fun h ↦ hk x u (by intro i; cases i <;> simp) h.injOn

/-- In particular, one plane seed cannot carry a free orbit. -/
theorem no_free_orbit (hP : 3 ≤ m.lcm n) (hr : 0 < r) (x : ℂ) (u : Bool → Word) :
    ¬ Function.Injective (fun g ↦ FreeGroup.lift (fun i ↦ (eval m n r (u i)).1) g x) := by
  intro hinj
  apply no_free_fibres hP hr (fun _ : Unit ↦ x) u
  intro g h he
  apply hinj
  have hu : ∀ i, (u i).length ≤ max (u false).length (u true).length := by
    intro i; cases i <;> simp
  obtain ⟨w, _, h₁, h₂⟩ := spelling m n r u hu g
  obtain ⟨z, _, h₃, h₄⟩ := spelling m n r u hu h
  have he' := congrArg Prod.fst (congrFun (congrFun he ()) 0)
  dsimp only at he' ⊢
  rw [← h₂, ← h₄, eval_fst, eval_fst, h₁, h₃] at he'
  exact he'

end TDCSG.Physics.SpinWrap
