/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent downstream tests for planar sweeps -/

open Set TDCSG.Tensor.CrossingPower
open TDCSG.Tensor.CrossingPower.CutSynthesis

namespace TDCSG.OrbitSweepReview

#check @TDCSG.Tensor.SweepRamsey.triples
#check @OrbitSweep.exists_sweep
#check @Sweep.take
#check @Sweep.injective
#check @Sweep.movable
#check @MovableTable.at_center

/-- A homogeneous block can be selected beyond a prescribed bound with prescribed gaps. -/
theorem spacedTriples {α : Type*} [Finite α] (f : ℕ → ℕ → ℕ → α) (length bound gap : ℕ) :
    ∃ (g : Fin length → ℕ) (a : α),
      (∀ i, bound ≤ g i) ∧ (∀ i j, i < j → g i + gap < g j) ∧
      ∀ i j k, i < j → j < k → f (g i) (g j) (g k) = a := by
  let index (k : ℕ) := bound + (gap + 1) * k
  obtain ⟨g, a, hg, hcolor⟩ := TDCSG.Tensor.SweepRamsey.triples
    (fun i j k ↦ f (index i) (index j) (index k)) length
  refine ⟨index ∘ g, a, fun i ↦ Nat.le_add_right _ _, fun i j hij ↦ ?_, hcolor⟩
  have h := Nat.mul_le_mul_left (gap + 1) (Nat.succ_le_of_lt (hg hij))
  simp only [Nat.mul_succ] at h
  simp only [Function.comp_apply, index]
  omega

theorem emptySweep : Sweep (Fin.elim0 ∘ Prod.fst) Fin.elim0 Fin.elim0 :=
  ⟨(fun i ↦ i.elim0), (fun k ↦ k.elim0)⟩

theorem noEmptyMenu (z : Fin 0 × Site → ℂ) (T : Fin (2 * 0) → Word 0) :
    ¬ MovableTable z T := by
  intro hm
  let v : Word 0 := Fin.elim0
  have hr : Realizable z v := by
    refine ⟨0, 0, v, ?_⟩
    ext ⟨j, _⟩
    exact j.elim0
  obtain ⟨i, _⟩ := (hm.at_center.2 v).mp hr
  exact i.elim0

private def vertical : Set ℂ := {z | z.re = 0}

private theorem infinite_vertical : vertical.Infinite := by
  let emb (n : ℕ) : ℂ := ⟨0, n⟩
  apply (Set.infinite_range_of_injective (f := emb) ?_).mono
  · rintro _ ⟨_, rfl⟩
    rfl
  · intro a b h
    have hz : (a : ℝ) = b := congrArg Complex.im h
    exact_mod_cast hz

theorem noVerticalSweep {n : ℕ} (hn : 0 < n) (p : Fin n × Bool → ℂ) (a h : Fin n → ℝ)
    (hp : ∀ i, p i ∈ vertical) : ¬ Sweep p a h := by
  intro hs
  let i : Fin n := ⟨0, hn⟩
  exact (hs.right i).ne ((hp (i, true)).trans (hp (i, false)).symm)

/-- A real multiplier can leave the entire source on a vertical line. -/
theorem realMultiplierObstruction (r : ℝ) {c : ℂ} (hc : c ∈ vertical) :
    ¬ ∃ (p : Fin 1 × Bool → ℂ) (a h : Fin 1 → ℝ), Sweep p a h ∧
      ∀ i, p i ∈ vertical ∪ (fun z ↦ c + (r : ℂ) * (z - c)) '' vertical := by
  rintro ⟨p, a, h, hs, hp⟩
  refine noVerticalSweep one_pos p a h (fun i ↦ ?_) hs
  rcases hp i with hi | ⟨z, hz, he⟩
  · exact hi
  · rw [← he]
    change c.re = 0 at hc
    change z.re = 0 at hz
    simp [vertical, Complex.mul_re, hc, hz]

/-- Keeping every imaginary coordinate zero makes the first nontrivial exchange impossible. -/
theorem noHorizontalSweep (p : Fin 2 × Bool → ℂ) (a h : Fin 2 → ℝ)
    (hp : ∀ i, (p i).im = 0) : ¬ Sweep p a h := by
  intro hs
  have h₀ := hs.split 1 0
  have h₁ := hs.split 1 1
  have hlt : (0 : Fin 2) < 1 := by decide
  simp only [hlt, lt_self_iff_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    hp, zero_add] at h₀ h₁
  have hr₀ := hs.right 0
  have hr₁ := hs.right 1
  rcases le_total 0 (a 1) with ha | ha
  · exact (h₀.1.trans h₀.2).not_ge (mul_le_mul_of_nonneg_left hr₀.le ha)
  · exact (h₁.1.trans h₁.2).not_ge (mul_le_mul_of_nonpos_left hr₁.le ha)

private def rescale (r : ℝ) (t z : ℂ) : ℂ := (r : ℂ) * z + t

/-- Positive scaling and complex translation transport all affine cuts together. -/
theorem affineSweep {n : ℕ} {p : Fin n × Bool → ℂ} {a h : Fin n → ℝ}
    (hs : Sweep p a h) {r : ℝ} (hr : 0 < r) (t : ℂ) :
    Sweep (rescale r t ∘ p) a (fun k ↦ r * h k + (t.im + a k * t.re)) := by
  have hre (z : ℂ) : (rescale r t z).re = r * z.re + t.re := by
    simp [rescale, Complex.mul_re]
  have him (z : ℂ) : (rescale r t z).im = r * z.im + t.im := by
    simp [rescale, Complex.mul_im]
  have hproj (k : Fin n) (z : ℂ) : (rescale r t z).im + a k * (rescale r t z).re =
      r * (z.im + a k * z.re) + (t.im + a k * t.re) := by
    rw [hre, him]
    ring
  constructor
  · intro i
    simp only [Function.comp_apply, hre]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hs.right i) hr) _
  · intro k i
    simp only [Function.comp_apply, hproj]
    exact ⟨add_lt_add_left (mul_lt_mul_of_pos_left (hs.split k i).1 hr) _,
      add_lt_add_left (mul_lt_mul_of_pos_left (hs.split k i).2 hr) _⟩

private def multiplier : ℂ := ⟨2, 3⟩

private def center : ℂ := ⟨0, 5⟩

private def support : Set ℂ := vertical ∪ (fun z ↦ center + multiplier * (z - center)) '' vertical

theorem multiplierNormSq : Complex.normSq multiplier = 13 := by
  norm_num [multiplier, Complex.normSq_apply]

theorem commonCenter : center ∈ vertical ∩ (fun z ↦ center + multiplier * (z - center)) '' vertical :=
  ⟨rfl, ⟨center, rfl, by simp⟩⟩

/-- Two intersecting line copies already carry every menu, including after an affine change. -/
theorem affineSameMenu {m : ℕ} (hm : 0 < m) (e : Fin m × Bool ≃ Fin (2 * m))
    (v : Word m) {r : ℝ} (hr : 0 < r) (t : ℂ) :
    ∃ (z : Fin m × Site → ℂ),
      (∀ i, z i ∈ support) ∧
      MovableTable z (fun k ↦ walk e v k.val) ∧
      MovableTable (rescale r t ∘ z) (fun k ↦ walk e v k.val) := by
  obtain ⟨p, a, h, hs, hp⟩ := OrbitSweep.exists_sweep (c := center) infinite_vertical
    (u := multiplier) (by norm_num [multiplier]) (2 * m)
  exact ⟨p ∘ linkLabel e v, fun i ↦ hp (linkLabel e v i), hs.movable hm e v,
    (affineSweep hs hr t).movable hm e v⟩

/-- A repeated row stays on the physical menu while the double flip remains excluded. -/
theorem repeatedRow :
    ∃ (z : Fin 2 × Site → ℂ), (∀ i, z i ∈ support) ∧
      MovableTable z (fun k ↦ walk (consecutive 2) (fun j ↦ decide (j = 0)) k.val) ∧
      Realizable z (fun j ↦ decide (j = 0)) ∧ ¬ Realizable z (fun j ↦ decide (j = 1)) := by
  let v : Word 2 := fun j ↦ decide (j = 0)
  let w : Word 2 := fun j ↦ decide (j = 1)
  obtain ⟨z, hz, hm, _⟩ := affineSameMenu (by decide) (consecutive 2) v (r := 1) one_pos 0
  have hmenu := hm.at_center.2
  have hrepeat : walk (consecutive 2) v 2 = v := by decide
  have hmissing : ∀ k : Fin (2 * 2), w ≠ walk (consecutive 2) v k.val := by decide
  refine ⟨z, hz, hm, (hmenu v).mpr ⟨2, hrepeat.symm⟩, fun hw ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hmenu w).mp hw
  exact hmissing k hk

#print axioms TDCSG.Tensor.SweepRamsey.triples
#print axioms OrbitSweep.exists_sweep
#print axioms Sweep.movable
#print axioms spacedTriples
#print axioms noEmptyMenu
#print axioms noVerticalSweep
#print axioms realMultiplierObstruction
#print axioms noHorizontalSweep
#print axioms affineSameMenu
#print axioms repeatedRow

end TDCSG.OrbitSweepReview
