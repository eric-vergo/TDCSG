/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ThinWallBasic
public import TDCSG.Walls.ThinWallBarrier
import TDCSG.CriticalRadius.ChordReach
import TDCSG.Family.FiveFrameReturn

/-! # Two golden coordinates in a rotating frame at order five -/

@[expose] public noncomputable section

open Set Metric TDCSG.Five TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.ThinWall

local notation "ζ" => Five.zeta

private def val (p : ℤ × ℤ) : ℝ := p.1 + p.2 * φ

private lemma table (k : ℕ) :
    ∃ p : ℤ × ℤ, |p.1| ≤ 2 ∧ |p.2| ≤ 2 ∧ 2 * (ζ ^ k).re = val p := by
  rw [← zeta_pow_mod]
  have h := Nat.mod_lt k (by decide : 0 < 5)
  interval_cases k % 5
  · exact ⟨(2, 0), by norm_num, by norm_num, by norm_num [val]⟩
  · refine ⟨(-1, 1), by norm_num, by norm_num, ?_⟩
    norm_num [val, re_zeta]
    ring
  · refine ⟨(0, -1), by norm_num, by norm_num, ?_⟩
    norm_num [val, re_zeta_sq]
    ring
  · refine ⟨(0, -1), by norm_num, by norm_num, ?_⟩
    norm_num [val, re_zeta_pow_three]
    ring
  · refine ⟨(-1, 1), by norm_num, by norm_num, ?_⟩
    norm_num [val, re_zeta_pow_four]
    ring

private lemma factor (l : Letter) : ∃ k : ℕ, ζ ^ k * l.factor 5 = 1 := by
  have h : ζ * ζ ^ 4 = 1 := by rw [← pow_succ', zeta_pow_five]
  cases l
  · exact ⟨1, by simpa [Letter.factor, exp_rotationAngle_five] using h⟩
  · exact ⟨4, by rw [Letter.factor, mul_comm]; exact h⟩
  · exact ⟨1, by simpa [Letter.factor, exp_rotationAngle_five] using h⟩
  · exact ⟨4, by rw [Letter.factor, mul_comm]; exact h⟩

private lemma move (l : Letter) (r : ℝ) (x : ℂ) (j : Fin 5) :
    ∃ k : Fin 5, ∃ u v : ℕ, ζ ^ k.val * l.perm 5 r x = ζ ^ j.val * x + (ζ ^ u - ζ ^ v) := by
  by_cases hx : x ∈ closedBall l.center r
  · obtain ⟨d, hd⟩ := factor l
    let k : Fin 5 := ⟨(j.val + d) % 5, Nat.mod_lt _ (by decide)⟩
    have hk : ζ ^ k.val * l.factor 5 = ζ ^ j.val := by
      dsimp [k]
      rw [zeta_pow_mod, pow_add, mul_assoc, hd, mul_one]
    refine ⟨k, ?_⟩
    rw [Letter.perm_apply_of_mem hx, Letter.glob, mul_add, ← mul_assoc, hk]
    rcases show l.center = -1 ∨ l.center = 1 from by cases l <;> simp [Letter.center,
      leftCenter, rightCenter] with h | h
    · exact ⟨j.val, k.val, by rw [h]; ring⟩
    · exact ⟨k.val, j.val, by rw [h]; ring⟩
  · refine ⟨j, 0, 0, ?_⟩
    rw [sub_self, add_zero]
    congr 1
    cases l
    · exact diskRotation_of_notMem hx
    · rw [Letter.perm, Equiv.Perm.inv_eq_iff_eq, permA_apply, genA]
      exact (diskRotation_of_notMem hx).symm
    · exact diskRotation_of_notMem hx
    · rw [Letter.perm, Equiv.Perm.inv_eq_iff_eq, permB_apply, genB]
      exact (diskRotation_of_notMem hx).symm

/-- One of five normal projections, normalized for the integral trace table. -/
def proj (k : Fin 5) (x : ℂ) : ℝ := 2 * (ζ ^ k.val * x).re

private def axis (i : Fin 2) (j : Fin 5) : Fin 5 :=
  ⟨(i.val + j.val) % 5, Nat.mod_lt _ (by decide)⟩

private lemma proj_axis (i : Fin 2) (j : Fin 5) (x : ℂ) :
    proj (axis i j) x = 2 * (ζ ^ i.val * (ζ ^ j.val * x)).re := by
  simp only [proj, axis, zeta_pow_mod, pow_add, mul_assoc]

private lemma inj (j : Fin 5) :
    Function.Injective fun x ↦ fun i : Fin 2 ↦ proj (axis i j) x := by
  intro x y h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [proj_axis, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
    mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)] at h₀ h₁
  apply mul_left_cancel₀ (pow_ne_zero j.val (isPrimitiveRoot_zeta.ne_zero (by decide)))
  apply Complex.ext h₀
  rw [Complex.mul_re ζ, Complex.mul_re ζ, h₀, sub_right_inj] at h₁
  exact mul_left_cancel₀ Family.five_zeta_im_ne_zero h₁

private def Tracks (x y : ℂ) (j : Fin 5) (p : Fin 2 → ℤ × ℤ) : Prop :=
  ∀ i, proj (axis i j) y = proj (axis i 0) x + val (p i)

private lemma Tracks.step {x y : ℂ} {j : Fin 5} {p : Fin 2 → ℤ × ℤ} (h : Tracks x y j p)
    (l : Letter) (r : ℝ) :
    ∃ k q, Tracks x (l.perm 5 r y) k q ∧
      ∀ i, |(q i).1 - (p i).1| ≤ 4 ∧ |(q i).2 - (p i).2| ≤ 4 := by
  obtain ⟨k, u, v, he⟩ := move l r y j
  choose a ha ha' ea using fun i : Fin 2 ↦ table (i.val + u)
  choose b hb hb' eb using fun i : Fin 2 ↦ table (i.val + v)
  refine ⟨k, fun i ↦ p i + a i - b i, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [proj_axis, he, mul_add, mul_sub, ← pow_add, ← pow_add, Complex.add_re, Complex.sub_re,
      mul_add, mul_sub, ea, eb, ← proj_axis, h]
    simp only [val, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Int.cast_sub, Int.cast_add]
    ring
  · have h₁ := abs_le.mp (ha i)
    have h₂ := abs_le.mp (hb i)
    have h₃ := abs_le.mp (ha' i)
    have h₄ := abs_le.mp (hb' i)
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, abs_le]
    omega

private lemma tracks_orbit {x y : ℂ} {s : ℝ} (hy : y ∈ orbit 5 5 s s x) :
    ∃ j p, Tracks x y j p := by
  obtain ⟨g, hg, rfl⟩ := hy
  obtain ⟨w, hw⟩ := exists_applyWord_eq hg
  rw [← hw]
  clear hw
  suffices ∀ z j p, Tracks x z j p → ∃ k q, Tracks x (applyWord 5 s w z) k q by
    exact this x 0 (fun _ ↦ (0, 0)) fun i ↦ by simp [val]
  induction w with
  | nil => exact fun _ j p h ↦ ⟨j, p, h⟩
  | cons l w ih =>
    intro z j p h
    obtain ⟨k, q, hq, -⟩ := h.step l s
    exact ih _ _ _ hq

/-- A finite box of labels, containing any chosen start and closed under small
steps whose destination is not forbidden on the shifted real axis. -/
def Traps (B : Set ℝ) (t : ℝ) : Prop :=
  ∀ p : ℤ × ℤ, ∃ Q : Set (ℤ × ℤ), Q.Finite ∧ p ∈ Q ∧
    ∀ a ∈ Q, ∀ b : ℤ × ℤ, |b.1 - a.1| ≤ 4 → |b.2 - a.2| ≤ 4 →
      t + (b.1 + b.2 * φ) ∉ B → b ∈ Q

/-- A single forbidden set of heights is tested at all five orientations. -/
def walls (B : Set ℝ) : Set ℂ := ⋃ j, proj j ⁻¹' B

/-- Every endpoint in any radius belongs to one of finitely many rotating boxes. -/
theorem finite_components {x y : ℂ} {s : ℝ} {B : Set ℝ}
    (hb : ∀ j, Traps B (proj j x)) (hy : y ∈ orbit 5 5 s s x) :
    (⋃ r : ℝ, component 5 r (walls B) y).Finite := by
  obtain ⟨j, p, hp⟩ := tracks_orbit hy
  choose Q hQ hpQ hstep using fun i ↦ hb (axis i 0) (p i)
  let A := {q : Fin 2 → ℤ × ℤ | ∀ i, q i ∈ Q i}
  let f (q : Fin 2 → ℤ × ℤ) (i : Fin 2) := proj (axis i 0) x + val (q i)
  have hf := (Finite.pi' hQ).image f
  refine (finite_iUnion (fun k ↦ hf.preimage (inj k).injOn)).subset ?_
  intro z hz
  obtain ⟨r, w, hw, rfl⟩ := mem_iUnion.mp hz
  suffices ∀ a j p, Tracks x a j p → p ∈ A → Safe 5 r (walls B) a w →
      ∃ k q, Tracks x (applyWord 5 r w a) k q ∧ q ∈ A by
    obtain ⟨k, q, hq, hA⟩ := this y j p hp hpQ hw
    exact mem_iUnion.mpr ⟨k, q, hA, (funext hq).symm⟩
  clear hw hz
  induction w with
  | nil => exact fun _ k q hq hA _ ↦ ⟨k, q, hq, hA⟩
  | cons l w ih =>
    intro a j p h hA hw
    obtain ⟨k, q, hq, hk⟩ := h.step l r
    refine ih _ _ _ hq (fun i ↦ hstep i _ (hA i) _ (hk i).1 (hk i).2 ?_) hw.tail
    intro he
    exact hw.tail.start (mem_iUnion.mpr ⟨axis i k, by rw [mem_preimage, hq]; exact he⟩)

end TDCSG.ThinWall
