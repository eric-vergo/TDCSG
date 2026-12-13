/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameChain
public import TDCSG.Family.FrameLineChord
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.Family.SpinReturnChord

/-!
# Chords and labels from frame chains

If the product of the linear factors around a closed chain has nontrivial twelfth
power, there are algebraic and split chords after increasing the radius by the
jump tolerance. Otherwise the twelfth powers give consistent labels on each chain
class. A label is unchanged by a jump and transforms by the twelfth power of a
frame's linear factor.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R r δ : ℝ} {x α : ℂ}

/-- A closed chain whose factor is not a twelfth root of unity produces both kinds
of chords with a radius increase as small as the jump tolerance. -/
theorem FrameChain.hasAlgebraicChord_and_hasSplitChord
    (h : FrameChain n R δ x x α) (hα : α ^ 12 ≠ 1) (hδ : 0 < δ) (hr : δ ≤ r - R) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  by_cases hb : ∀ y, (orbit n n R R y).Infinite → HasSmallFrameBasis n R y
  · have hx := h.infinite_left
    have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hx⟩
    have hi := irrational_two_mul_re_of_pow_eq_one_of_pow_twelve_ne_one hn h.pow_eq_one hα
    obtain ⟨η, ⟨hη, hηδ⟩, h'⟩ := h.exists_lt hδ
    have hRt := (lt_add_of_pos_right R hη).le
    exact hasAlgebraicChord_and_exists_hasSplitChord_of_mem_closure_frameEndpoints
      (hx.mono (orbit_mono n n hRt hRt x)) (h'.mem_closure_frameEndpoints_le hb hη le_rfl)
      hi (by linarith)
  · push Not at hb
    obtain ⟨y, hy, hy'⟩ := hb
    exact hasAlgebraicChord_and_hasSplitChord_of_not_hasSmallFrameBasis hy hy' (by linarith)

/-- The `k`th power of the factor around each closed chain is one precisely when
these powers transport a consistent labelling by `n`th roots of unity. -/
theorem forall_frameChain_pow_eq_one_iff_exists_label (k : ℕ) :
    (∀ x α, FrameChain n R δ x x α → α ^ k = 1) ↔
      ∃ f : ℂ → ℂ, (∀ x, f x ^ n = 1) ∧
        ∀ x y α, FrameChain n R δ x y α → f y = α ^ k * f x := by
  classical
  constructor
  · intro h
    -- Choose a single representative for the entire class of each infinite seed.
    let C (x z : ℂ) := ∃ β, FrameChain n R δ z x β
    let rep (x : ℂ) := Classical.epsilon (C x)
    have hrep {x y β : ℂ} (hxy : FrameChain n R δ x y β) : rep x = rep y := by
      have he : C x = C y := by
        funext z
        apply propext
        constructor
        · rintro ⟨γ, hz⟩
          exact ⟨_, hz.trans hxy⟩
        · rintro ⟨γ, hz⟩
          exact ⟨_, hz.trans hxy.symm⟩
      exact congrArg Classical.epsilon he
    -- Choose one path from this representative, and use the trivial label off the seeds.
    have hex (x : ℂ) : ∃ β : ℂ, β ^ n = 1 ∧
        ((orbit n n R R x).Infinite → FrameChain n R δ (rep x) x β) := by
      by_cases hx : (orbit n n R R x).Infinite
      · have hx' : C x (rep x) :=
          Classical.epsilon_spec (show ∃ z, C x z from ⟨x, 1, FrameChain.refl hx⟩)
        obtain ⟨β, hβ⟩ := hx'
        exact ⟨β, hβ.pow_eq_one, fun _ ↦ hβ⟩
      · exact ⟨1, one_pow _, fun h ↦ (hx h).elim⟩
    choose β hβ hpath using hex
    refine ⟨fun x ↦ β x ^ k, fun x ↦ ?_, fun x y α hxy ↦ ?_⟩
    · rw [← pow_mul, pow_mul', hβ, one_pow]
    · have hx := hpath x hxy.infinite_left
      have hy := hpath y hxy.infinite_right
      rw [← hrep hxy] at hy
      have hcycle := h _ _ ((hx.trans hxy).trans hy.symm)
      rw [mul_pow, inv_pow, mul_pow] at hcycle
      have hne : β y ^ k ≠ 0 := by
        intro hzero
        simp [hzero] at hcycle
      exact (inv_mul_eq_one₀ hne).mp hcycle
  · rintro ⟨f, hf, h⟩ x α hxx
    have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hxx.infinite_left⟩
    have hx : f x ≠ 0 := by
      intro hx
      simpa [hx, hn] using hf x
    apply mul_right_cancel₀ hx
    rw [one_mul]
    exact (h x x α hxx).symm

/-- Transporting labels along every chain is equivalent to transporting them along
individual frames and keeping them constant across short jumps. -/
theorem frameChain_label_iff (k : ℕ) (f : ℂ → ℂ) :
    (∀ x y α, FrameChain n R δ x y α → f y = α ^ k * f x) ↔
      (∀ x y α, (orbit n n R R x).Infinite → y ∈ frameEndpoints n R x α → f y = α ^ k * f x) ∧
      ∀ x y, (orbit n n R R x).Infinite → (orbit n n R R y).Infinite →
        dist x y < δ → f x = f y := by
  constructor
  · intro he
    refine ⟨fun x y α hx hy ↦ he x y α (.frame hx hy), fun x y hx hy hd ↦ ?_⟩
    simpa only [one_pow, one_mul] using (he x y 1 (.jump hx hy hd)).symm
  · rintro ⟨hf, hj⟩ x y α h
    induction h with
    | refl => rw [one_pow, one_mul]
    | frame hx hy => exact hf _ _ _ hx hy
    | jump hx hy hd => rw [one_pow, one_mul, hj _ _ hx hy hd]
    | trans _ _ ih ih' => rw [ih', ih, mul_pow, mul_assoc]

/-- If at least one kind of chord is absent at `r`, the infinite seeds at `R`
have labels that agree at distances below `r - R`. A frame multiplies its seed's label
by the twelfth power of its linear factor. -/
theorem exists_frame_label_of_not_chords (hr : R < r)
    (h : ¬ (HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε)) :
    ∃ f : ℂ → ℂ, (∀ x, f x ^ n = 1) ∧
      (∀ x y α, (orbit n n R R x).Infinite → y ∈ frameEndpoints n R x α → f y = α ^ 12 * f x) ∧
      ∀ x y, (orbit n n R R x).Infinite → (orbit n n R R y).Infinite →
        dist x y < r - R → f x = f y := by
  have hc (x α : ℂ) (hx : FrameChain n R (r - R) x x α) : α ^ 12 = 1 := by
    by_contra hα
    exact h (hx.hasAlgebraicChord_and_hasSplitChord hα (sub_pos.mpr hr) le_rfl)
  obtain ⟨f, hf, he⟩ := (forall_frameChain_pow_eq_one_iff_exists_label 12).mp hc
  exact ⟨f, hf, (frameChain_label_iff 12 f).mp he⟩

/-- Two points in a connected set of infinite seeds admit a chain with trivial factor
for every positive jump tolerance. -/
theorem FrameChain.of_isPreconnected {S : Set ℂ} {y : ℂ} (hS : IsPreconnected S)
    (hi : ∀ z ∈ S, (orbit n n R R z).Infinite) (hx : x ∈ S) (hy : y ∈ S) (hδ : 0 < δ) :
    FrameChain n R δ x y 1 := by
  let A := {z | FrameChain n R δ x z 1}
  have hstep : closure (thickening (δ / 2) A) ∩ S ⊆ A := by
    rintro z ⟨hz, hzS⟩
    obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz _ (half_pos hδ)
    obtain ⟨p, hp, hwp⟩ := mem_thickening_iff.mp hw
    have hdist : dist p z < δ := by
      rw [dist_comm]
      linarith [dist_triangle z w p]
    change FrameChain n R δ x p 1 at hp
    change FrameChain n R δ x z 1
    simpa only [one_mul] using hp.trans (.jump hp.infinite_right (hi z hzS) hdist)
  have hsub := self_subset_thickening (half_pos hδ) A
  have hall : S ⊆ thickening (δ / 2) A := hS.subset_of_closure_inter_subset
    isOpen_thickening ⟨x, hx, hsub (FrameChain.refl (hi x hx))⟩ (hstep.trans hsub)
  exact hstep ⟨subset_closure (hall hy), hy⟩

/-- A frame whose factor has nontrivial twelfth power gives chords at all larger
radii if its endpoints are in a connected set of infinite seeds. -/
theorem hasAlgebraicChord_and_hasSplitChord_of_isPreconnected_frame
    {S : Set ℂ} {y : ℂ} (hr : R < r) (hS : IsPreconnected S)
    (hi : ∀ z ∈ S, (orbit n n R R z).Infinite) (hx : x ∈ S) (hy : y ∈ S)
    (hf : y ∈ frameEndpoints n R x α) (hα : α ^ 12 ≠ 1) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  have hback := FrameChain.of_isPreconnected hS hi hy hx (sub_pos.mpr hr)
  have h := (FrameChain.frame (hi x hx) hf).trans hback
  rw [one_mul] at h
  exact h.hasAlgebraicChord_and_hasSplitChord hα (sub_pos.mpr hr) le_rfl

/-- For orders at least seven except twelve, a single active turn with both endpoints
in a connected set of infinite seeds gives chords at every larger radius. -/
theorem hasAlgebraicChord_and_hasSplitChord_of_isPreconnected_turn
    {S : Set ℂ} {l : Letter} (hn : 7 ≤ n) (hne : n ≠ 12) (hr : R < r)
    (hS : IsPreconnected S) (hi : ∀ z ∈ S, (orbit n n R R z).Infinite)
    (hx : x ∈ S) (ha : x ∈ closedBall l.center R) (hy : l.glob n x ∈ S) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  refine hasAlgebraicChord_and_hasSplitChord_of_isPreconnected_frame (α := l.factor n)
    hr hS hi hx hy ⟨[l], ⟨ha, ha, trivial⟩, fun z ↦ ?_⟩ ?_
  · rw [globalWord, globalWord, Letter.glob, Letter.glob]
    ring
  · have hprim : IsPrimitiveRoot (l.factor n) n := by
      have hp := isPrimitiveRoot_factor (n := n) (by omega)
      have hinv : IsPrimitiveRoot (Letter.aInv.factor n) n := by
        simpa only [Letter.factor, Complex.exp_neg, inv_inv] using hp.inv
      cases l <;> first | exact hp | exact hinv
    intro he
    obtain ⟨k, hk⟩ := hprim.dvd_of_pow_eq_one 12 he
    have hk' : k < 2 := Nat.lt_of_mul_lt_mul_left (show n * k < n * 2 by omega)
    interval_cases k <;> simp_all

end TDCSG.Family

end
