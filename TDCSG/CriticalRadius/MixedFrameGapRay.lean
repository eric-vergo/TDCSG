/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ProjectionHeightThreshold
import TDCSG.CriticalRadius.SwitchWalk

/-!
# Active affine frame rays

Every edge is a legal disk turn. Restricting to a consecutive block and changing the
starting frame replays the block at any radius enclosing its pulled-back tests.
-/

@[expose] public section

open Complex Metric Polynomial Relation Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ProjectionHeight

/-- The pulled-back centre of a disk in the coordinates of a frame. -/
noncomputable def pullbackCenter (f : ℂ × ℂ) (c : ℂ) : ℂ := (c - f.2) / f.1

/-- An active forward turn in a frame path. -/
private def FrameEdge (m n : ℕ) (A : Set ℂ) (f g : ℂ × ℂ) : Prop :=
  ∃ j c, Turn m n j c ∧ pullbackCenter f c ∈ A ∧
    g = (Letter.factor j .a * f.1, c + Letter.factor j .a * (f.2 - c))

/-- An injective sequence of affine frames joined by active disk turns. -/
structure ActiveFrameRay (m n : ℕ) (p : ℂ) (r : ℝ) where
  frame : ℕ → ℂ × ℂ
  order : ℕ → ℕ
  center : ℕ → ℂ
  injective : Function.Injective frame
  pow_eq_one : ∀ i, (frame i).1 ^ m.lcm n = 1
  turn : ∀ i, Turn m n (order i) (center i)
  active : ∀ i, pullbackCenter (frame i) (center i) ∈ closedBall p r
  step : ∀ i, frame (i + 1) = (Letter.factor (order i) .a * (frame i).1,
    center i + Letter.factor (order i) .a * ((frame i).2 - center i))

/-- The source test of each edge, in seed coordinates. -/
noncomputable def ActiveFrameRay.test {m n : ℕ} {p : ℂ} {r : ℝ}
    (a : ActiveFrameRay m n p r) (i : ℕ) : ℂ := pullbackCenter (a.frame i) (a.center i)

private theorem finite_frameEdge {m n : ℕ} {A : Set ℂ} (f : ℂ × ℂ) :
    {g | FrameEdge m n A f g}.Finite := by
  refine ((finite_singleton
    (Letter.factor n .a * f.1, rightCenter + Letter.factor n .a * (f.2 - rightCenter))).insert
    (Letter.factor m .a * f.1, leftCenter + Letter.factor m .a * (f.2 - leftCenter))).subset ?_
  rintro _ ⟨j, c, h, _, rfl⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem reachable_iff_mem_frames {m n : ℕ} {A : Set ℂ} {f : ℂ × ℂ} :
    ReflTransGen (FrameEdge m n A) (1, 0) f ↔ f ∈ frames m n A := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .one⟩
    | tail _ hedge ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, c, ht, ha, rfl⟩ := hedge
      exact ⟨i + 1, .step hi ht ha⟩
  · rintro ⟨i, h⟩
    induction h with
    | one => exact .refl
    | step _ ht ha ih => exact ih.tail ⟨_, _, ht, ha, rfl⟩

/-- The first infinite-orbit radius supplies an infinite injective active frame ray. -/
theorem exists_activeFrameRay_firstRadius {m n : ℕ} (h : Admissible m n) :
    ∃ p : ℂ, Nonempty (ActiveFrameRay m n p (firstRadius m n)) := by
  have hN : m.lcm n ≠ 0 := by have := three_le_lcm h; omega
  obtain ⟨p, _, hp⟩ := hasInfinite_firstRadius h
  let A := closedBall p (firstRadius m n)
  have hinfinite : {f | ReflTransGen (FrameEdge m n A) (1, 0) f}.Infinite := by
    intro hfin
    apply hp
    rw [← image_frames_eq_orbit hN]
    exact (hfin.subset fun _ hf ↦ reachable_iff_mem_frames.mpr hf).image _
  obtain ⟨f, hzero, hinj, hstep⟩ := SwitchWalk.exists_injective_walk finite_frameEdge hinfinite
  have hreach (i : ℕ) : f i ∈ frames m n A := by
    apply reachable_iff_mem_frames.mp
    rw [← hzero]
    induction i with
    | zero => exact .refl
    | succ i ih => exact ih.tail (hstep i)
  choose j c ht ha he using hstep
  exact ⟨p, ⟨⟨f, j, c, hinj, fun i ↦ by
    obtain ⟨l, hl⟩ := hreach i
    exact (hl.bounds hN).1, ht, ha, he⟩⟩⟩

private noncomputable def rebase (g f : ℂ × ℂ) : ℂ × ℂ :=
  (f.1 / g.1, f.2 - (f.1 / g.1) * g.2)

private theorem rebase_injective {g : ℂ × ℂ} (hg : g.1 ≠ 0) :
    Function.Injective (rebase g) := by
  intro f f' he
  have h := congrArg Prod.fst he
  change f.1 / g.1 = f'.1 / g.1 at h
  have h₁ := (div_left_inj₀ hg).mp h
  have h₂ := congrArg Prod.snd he
  change f.2 - (f.1 / g.1) * g.2 = f'.2 - (f'.1 / g.1) * g.2 at h₂
  rw [h] at h₂
  exact Prod.ext h₁ (sub_left_inj.mp h₂)

private theorem rebase_step (g f : ℂ × ℂ) (q c : ℂ) :
    rebase g (q * f.1, c + q * (f.2 - c)) =
      (q * (rebase g f).1, c + q * ((rebase g f).2 - c)) := by
  simp only [rebase, ← mul_div_assoc]
  congr 1
  ring

/-- Among every `k + 1` consecutive tests on the ray there is one at least as far
from the seed as the `k`th frame threshold. -/
theorem ActiveFrameRay.exists_mem_block_threshold_le_dist {m n k : ℕ} (h : Admissible m n)
    {p : ℂ} {r : ℝ} (a : ActiveFrameRay m n p r) (s : ℕ) :
    ∃ i ∈ Ico s (s + (k + 1)), threshold m n k ≤ dist p (a.test i) := by
  classical
  by_contra! hsmall
  have hN : m.lcm n ≠ 0 := by have := three_le_lcm h; omega
  have hnorm (i : ℕ) : ‖(a.frame i).1‖ = 1 := norm_eq_one_of_pow_eq_one (a.pow_eq_one i) hN
  have hne (i : ℕ) : (a.frame i).1 ≠ 0 := by
    intro he
    simpa [he] using hnorm i
  let W := Finset.Ico s (s + (k + 1))
  have hW : W.Nonempty := Finset.nonempty_Ico.2 (by omega)
  let ρ := W.sup' hW fun i ↦ dist p (a.test i)
  have hρ : ρ < threshold m n k :=
    (Finset.sup'_lt_iff hW).2 fun i hi ↦ hsmall i (Finset.mem_Ico.mp hi)
  let x := (a.frame s).1 * p + (a.frame s).2
  have htest (i : ℕ) (hi : i ∈ W) :
      pullbackCenter (rebase (a.frame s) (a.frame i)) (a.center i) ∈ closedBall x ρ := by
    have hu : ‖(rebase (a.frame s) (a.frame i)).1‖ = 1 := by
      simp [rebase, hnorm]
    have he : (rebase (a.frame s) (a.frame i)).1 * x +
        (rebase (a.frame s) (a.frame i)).2 = (a.frame i).1 * p + (a.frame i).2 := by
      dsimp only [rebase, x]
      field_simp [hne s]
      ring
    rw [pullbackCenter, mem_closedBall, dist_comm, ← dist_affine_eq_dist_pullback hu, he,
      dist_affine_eq_dist_pullback (hnorm i)]
    exact Finset.le_sup' (fun j ↦ dist p (a.test j)) hi
  have hpath (i : ℕ) (hi : i ≤ k + 1) :
      Path m n (closedBall x ρ) i (rebase (a.frame s) (a.frame (s + i))) := by
    induction i with
    | zero => simpa [rebase, hne s] using (Path.one (m := m) (n := n) (A := closedBall x ρ))
    | succ i ih =>
      change Path m n (closedBall x ρ) (i + 1) (rebase (a.frame s) (a.frame (s + i + 1)))
      rw [a.step (s + i), rebase_step]
      exact .step (ih (by omega)) (a.turn (s + i))
        (htest (s + i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  apply hρ.not_ge ((isLeast_threshold h k).2 ⟨x, ?_⟩)
  apply (le_encard_iff_exists_fin_injective _ _).2
  exact ⟨fun i ↦ rebase (a.frame s) (a.frame (s + i)),
    fun i ↦ ⟨i, hpath i (by omega)⟩,
    fun i j he ↦ Fin.ext (Nat.add_left_cancel (a.injective (rebase_injective (hne s) he)))⟩

namespace ActiveFrameRay

variable {m n : ℕ} {p : ℂ} {r : ℝ} (a : ActiveFrameRay m n p r)

private theorem mul_test (hN : m.lcm n ≠ 0) (i : ℕ) :
    (a.frame i).1 * a.test i = a.center i - (a.frame i).2 := by
  have hn := norm_eq_one_of_pow_eq_one (a.pow_eq_one i) hN
  have hne : (a.frame i).1 ≠ 0 := by
    intro he
    simp [he] at hn
  dsimp [test, pullbackCenter]
  field_simp

private theorem center_mem (i : ℕ) : a.center i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
  rcases a.turn i with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

/-- A window of length `L` bounds all conjugates of the differences of its tests by `2L`. -/
theorem cyclotomicSize_test_sub (hN : m.lcm n ≠ 0) {s L i j : ℕ}
    (hi : s ≤ i) (hi' : i ≤ s + L) (hj : s ≤ j) (hj' : j ≤ s + L) :
    CyclotomicSize (m.lcm n) (2 * L) (a.test i - a.test j) := by
  refine cyclotomicSize_sub_of_switch hN a.center_mem (fun k ↦ ?_) hi hi' hj hj'
  let : NeZero (m.lcm n) := ⟨hN⟩
  obtain ⟨j, _, hj⟩ := (isPrimitiveRoot_factor hN).eq_pow_of_pow_eq_one (a.pow_eq_one (k + 1))
  refine ⟨j, ?_⟩
  change Letter.factor (m.lcm n) .a ^ j * (a.test (k + 1) - a.test k) = _
  rw [hj, mul_sub, a.mul_test hN (k + 1)]
  have h₁ := congrArg Prod.fst (a.step k)
  have h₂ := congrArg Prod.snd (a.step k)
  dsimp only at h₁ h₂
  rw [h₁, mul_assoc, a.mul_test hN k, h₂]
  ring

/-- Each pulled-back test can occur at most twice the number of possible slopes. -/
theorem encard_le_mul_of_mapsTo_test (hN : m.lcm n ≠ 0) {S : Set ℕ} {V : Set ℂ}
    (hV : MapsTo a.test S V) : S.encard ≤ ((2 * (m.lcm n) : ℕ) : ℕ∞) * V.encard := by
  let Q : Set ℂ := nthRootsFinset (m.lcm n) (1 : ℂ)
  let D : Set ℂ := {leftCenter, rightCenter}
  let e (i : ℕ) := (a.test i, (a.frame i).1, a.center i)
  have he : Function.Injective e := by
    intro i j h
    have ht := congrArg Prod.fst h
    have hu := congrArg (fun x : ℂ × ℂ × ℂ ↦ x.2.1) h
    have hc := congrArg (fun x : ℂ × ℂ × ℂ ↦ x.2.2) h
    change a.test i = a.test j at ht
    change (a.frame i).1 = (a.frame j).1 at hu
    change a.center i = a.center j at hc
    have hm := a.mul_test hN i
    rw [ht, hu, hc, a.mul_test hN j] at hm
    exact a.injective (Prod.ext hu (sub_right_inj.mp hm.symm))
  have hQ : Q.encard = (m.lcm n : ℕ∞) := by
    rw [show Q = (nthRootsFinset (m.lcm n) (1 : ℂ) : Set ℂ) from rfl,
      encard_coe_eq_coe_finsetCard, (isPrimitiveRoot_factor hN).card_nthRootsFinset]
  have hD : D.encard = 2 := encard_pair (by norm_num [leftCenter, rightCenter])
  calc
    S.encard ≤ (V ×ˢ (Q ×ˢ D)).encard := encard_le_encard_of_injOn
      (fun i hi ↦ ⟨hV hi, (mem_nthRootsFinset (Nat.pos_of_ne_zero hN) _).2 (a.pow_eq_one i),
        a.center_mem i⟩) he.injOn
    _ = _ := by rw [encard_prod, encard_prod, hQ, hD, Nat.cast_mul, Nat.cast_ofNat]; ac_rfl

end ActiveFrameRay

end TDCSG.CriticalRadius.ProjectionHeight

end
