/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.OrbitCrossing
public import TDCSG.Supercritical.FiveEndpoint

/-!
# Rank and geometric controls for the orbit crossing
-/

@[expose] public section

open Metric Real
open TDCSG.Supercritical

namespace TDCSG.Tensor.OrbitCrossing

open Laminar

noncomputable section

open Classical in
private theorem term_rank_pos (c : Bool) (U : Set (Bool × Bool)) :
    0 < CrossingExample.reading (CrossingExample.term c) U := by
  let : DecidableEq (Bool × Bool) := fun x y ↦ Classical.propDecidable (x = y)
  let f : Bool × Bool → Bool := fun x ↦ x.1 && !c
  have hf : CrossingExample.term c f ≠ 0 := by
    cases c <;> simp [CrossingExample.term, CrossingExample.pair, f]
  have hm : merge U (fun x : U ↦ f x) (fun x : ↥Uᶜ ↦ f x) = f := by
    funext x
    by_cases hx : x ∈ U <;> simp [merge, hx]
  unfold CrossingExample.reading
  rw [Matrix.rank_eq_finrank_span_cols, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨(flatten (CrossingExample.term c) U).col (fun x ↦ f x),
    Submodule.subset_span (Set.mem_range_self _)⟩, ?_⟩
  exact fun he ↦ hf (by
    have hz := congrFun (congrArg Subtype.val he) (fun x : U ↦ f x)
    change CrossingExample.term c (merge U (fun x : U ↦ f x) (fun x : ↥Uᶜ ↦ f x)) = 0 at hz
    rwa [hm] at hz)

/-- The best simultaneous recovery factor for these two summands is exactly one half. -/
theorem Realization.recovery_iff {R : Setoid ℂ} {z : Bool × Bool → ℂ} {t h : Bool → ℝ}
    (H : Realization R z t h) (ρ : ℝ) :
    Recovery (bits R z) CrossingExample.term (fun c ↦ above z (t c) (h c)) ρ ↔
      ρ ≤ 1 / 2 := by
  classical
  simp_rw [H.tensor_eq, H.cuts]
  constructor
  · rintro ⟨j, hj⟩
    have hr :
        (CrossingExample.reading (CrossingExample.term j) (CrossingExample.cut j) : ℝ) ≤ 1 := by
      exact_mod_cast CrossingExample.term_rank j
    have hjj :
        ρ * (CrossingExample.reading CrossingExample.target (CrossingExample.cut j) : ℝ) ≤
        (Fintype.card Bool : ℝ) *
          (CrossingExample.reading (CrossingExample.term j) (CrossingExample.cut j) : ℝ) := hj j
    rw [CrossingExample.target_rank, Fintype.card_bool] at hjj
    norm_num at hjj
    linarith
  · intro hρ
    refine ⟨false, fun c ↦ ?_⟩
    change ρ * (CrossingExample.reading CrossingExample.target (CrossingExample.cut c) : ℝ) ≤
      (Fintype.card Bool : ℝ) *
        (CrossingExample.reading (CrossingExample.term false) (CrossingExample.cut c) : ℝ)
    rw [CrossingExample.target_rank, Fintype.card_bool]
    have hr :
        (1 : ℝ) ≤ CrossingExample.reading (CrossingExample.term false) (CrossingExample.cut c) := by
      exact_mod_cast term_rank_pos false (CrossingExample.cut c)
    norm_num only [Nat.cast_ofNat]
    linarith

private theorem proj_affine (t : ℝ) (p v : ℂ) (s : ℝ) :
    proj t (p + (s : ℂ) * v) = proj t p + s * proj t v := by
  simp only [proj, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Collinear placements cannot realize both cuts, regardless of the two axes and offsets. -/
theorem not_cuts_of_collinear (p v : ℂ) (s : Bool × Bool → ℝ) (t h : Bool → ℝ) :
    ¬ ∀ c, above (fun x ↦ p + (s x : ℂ) * v) (t c) (h c) = CrossingExample.cut c := by
  intro hc
  have ht (c : Bool) {x y : Bool × Bool} (hx : x ∈ CrossingExample.cut c)
      (hy : y ∉ CrossingExample.cut c) : 0 < (s x - s y) * proj (t c) v := by
    rw [← hc] at hx hy
    change h c < proj (t c) (p + (s x : ℂ) * v) at hx
    change ¬ h c < proj (t c) (p + (s y : ℂ) * v) at hy
    rw [proj_affine] at hx hy
    linarith [le_of_not_gt hy]
  have h₁ := mul_pos_iff.mp (ht false (x := (false, false)) (y := (false, true)) rfl
    (by simp [CrossingExample.cut]))
  have h₂ := mul_pos_iff.mp (ht true (x := (false, false)) (y := (false, true)) rfl
    (by simp [CrossingExample.cut]))
  have h₃ := mul_pos_iff.mp (ht false (x := (true, false)) (y := (true, true)) rfl
    (by simp [CrossingExample.cut]))
  have h₄ := mul_pos_iff.mp (ht true (x := (true, true)) (y := (true, false)) rfl
    (by simp [CrossingExample.cut]))
  rcases h₁ with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
    rcases h₂ with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;>
    rcases h₃ with ⟨h₃, h₃'⟩ | ⟨h₃, h₃'⟩ <;>
    rcases h₄ with ⟨h₄, h₄'⟩ | ⟨h₄, h₄'⟩ <;> linarith

/-- Parallel cuts give a nested control for the same orbit tensor. -/
theorem parallel_recovery {R : Setoid ℂ} {z : Bool × Bool → ℂ} {t h : Bool → ℝ}
    (H : Realization R z t h) {C J : Type*} [Fintype J] [Nonempty J]
    (T : J → (Bool × Bool → Bool) → ℂ) (angle : ℝ) (height : C → ℝ) {ε : ℝ}
    (he : mass (bits R z - ∑ j, T j) ≤ ε ^ 2 * mass (bits R z)) :
    Recovery (bits R z) T (fun c ↦ above z angle (height c)) (1 - ε ^ 2) := by
  rw [H.tensor_eq] at he ⊢
  refine recovery_shared Prod.fst (fun _ ↦ Bool) T ?_ he
  intro a b
  rcases le_total (height a) (height b) with hab | hba
  · exact Or.inr (Or.inl fun _ hx ↦ hab.trans_lt hx)
  · exact Or.inl fun _ hx ↦ hba.trans_lt hx

/-- The fivefold necklace radius admits the obstruction with two distinct dense closed orbits. -/
theorem five_dense_realization :
    let r := necklaceRadius 5
    ∃ a b, Realization (strict 5 r) (sample 5 a b) axis offset ∧
      Realization (closed 5 r) (sample 5 a b) axis offset ∧
      ∀ x, closure (orbit 5 5 r r (sample 5 a b x)) = closedUnion r := by
  dsimp only
  have hr : 0 < necklaceRadius 5 := by linarith [two_lt_necklaceRadius_five]
  obtain ⟨b, hb, hstrict, hclosed⟩ := exists_realization (n := 5) (a := necklaceRadius 5 / 2)
    (l := 0) (u := necklaceRadius 5) (by decide) (by positivity) (by linarith) le_rfl le_rfl hr
  refine ⟨_, b, hstrict, hclosed, fun x ↦ ?_⟩
  have hmem : sample 5 (necklaceRadius 5 / 2) b x ∈ closedUnion (necklaceRadius 5) := by
    left
    change dist _ leftCenter ≤ _
    rw [sample_dist_left]
    rcases x with ⟨_ | _, _⟩
    · simpa [abs_of_pos (half_pos hr)] using (half_lt_self hr).le
    · simpa [abs_of_pos hb.1] using hb.2.le
  exact (denseOrbit_iff_closure_eq hmem).mp (allDense_necklaceRadius_five.2 _ hmem)

end

end TDCSG.Tensor.OrbitCrossing
