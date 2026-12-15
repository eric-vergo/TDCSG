/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SigmoidSweepFibre

/-!
# Joint density from one-point irrational access

Freeing coordinates successively gives joint forward density for distinct
finite configurations once each single seed can reach an irrational turn.
-/

public section

open Set

namespace TDCSG.Smoothing

/-- Every point can reach a noncentral irrational turn at one of the centers. -/
def IrrationalAccess (f g : ℝ → ℝ) : Prop :=
  ∀ p : ℂ, ∃ l : List Bool,
    let q := forwardWord f g l p
    (q ≠ 0 ∧ Irrational (f ‖q‖)) ∨ (q ≠ 1 ∧ Irrational (g ‖q - 1‖))

namespace SigmoidSweep

variable {ι : Type*} {K : Set (ι → ℂ)} {f : ℝ → ℝ}
    {s R h : ℝ} {n : ℕ}

local notation "G" => logisticTurns (· ^ 2) s n R h

private def freeOn (K : Set (ι → ℂ)) (S : Finset ι) : Set (ι → ℂ) :=
  {y | ∀ x : ι → ℂ, (∀ i ∉ S, x i = y i) → x ∈ K}

private theorem isClosed_freeOn (hK : IsClosed K) (S : Finset ι) : IsClosed (freeOn K S) := by
  classical
  let M (x y : ι → ℂ) (i : ι) := if i ∈ S then x i else y i
  have hM (x) : Continuous (M x) := continuous_pi fun i ↦ by
    by_cases hi : i ∈ S
    · simpa only [M, hi, ite_true] using
        (continuous_const : Continuous fun (_ : ι → ℂ) ↦ x i)
    · simpa only [M, hi, ite_false] using continuous_apply i
  have he : freeOn K S = ⋂ x : ι → ℂ, (M x) ⁻¹' K := by
    ext y
    simp only [mem_iInter, mem_preimage, freeOn, mem_ofPred_eq]
    refine ⟨fun h x ↦ h _ (fun i hi ↦ by simp [M, hi]), fun h x he ↦ ?_⟩
    convert h x using 1
    funext i
    by_cases hi : i ∈ S <;> simp [M, hi, he]
  rw [he]
  exact isClosed_iInter fun x ↦ hK.preimage (hM x)

private theorem mapsTo_freeOn {c : ℂ} {f : ℝ → ℝ}
    (hT : MapsTo (fun y i ↦ twist c f (y i)) K K) (S : Finset ι) :
    MapsTo (fun y i ↦ twist c f (y i)) (freeOn K S) (freeOn K S) := by
  intro y hy x hx
  have hm : (fun i ↦ twist c (-f) (x i)) ∈ K := by
    apply hy
    intro i hi
    rw [hx i hi, twist_neg_twist]
  convert hT hm using 1
  funext i
  simpa only [neg_neg] using (twist_neg_twist c (-f) (x i)).symm

private theorem exists_fibre_of_access [Finite ι] [DecidableEq ι] (hK : IsClosed K)
    (hL : MapsTo (fun y i ↦ twist 0 f (y i)) K K)
    (hT : MapsTo (fun y i ↦ twist 1 G (y i)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (ha : IrrationalAccess f G) {z : ι → ℂ} (hz : z ∈ K) (hd : Function.Injective z)
    (i : ι) :
    ∃ y : ι → ℂ, Function.Injective y ∧ ∀ p : ℂ, Function.update y i p ∈ K := by
  have hforward (l : List Bool) (z : ι → ℂ) (hz : z ∈ K) (hd : Function.Injective z) :
      (fun j ↦ forwardWord f G l (z j)) ∈ K ∧
        Function.Injective (fun j ↦ forwardWord f G l (z j)) := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨hz, hd⟩
    | append_singleton l b ih =>
      cases b
      · simpa only [forwardWord_append, forwardWord, Function.comp_def] using
          And.intro (hL ih.1) ((twist_injective 0 f).comp ih.2)
      · simpa only [forwardWord_append, forwardWord, Function.comp_def] using
          And.intro (hT ih.1) ((twist_injective 1 G).comp ih.2)
  obtain ⟨l, hl⟩ := ha (z i)
  let q := fun j ↦ forwardWord f G l (z j)
  obtain ⟨hq, hdq⟩ := hforward l z hz hd
  obtain ⟨x, hx, hdx, hix, hleft⟩ :
      ∃ x ∈ K, Function.Injective x ∧ x i ≠ 0 ∧ Irrational (f ‖x i‖) := by
    rcases hl with h | h
    · exact ⟨q, hq, hdq, h.1, h.2⟩
    · exact exists_left_irrational_of_right hK hT hcf hif hq hdq h.1 h.2
  exact exists_fibre_of_left_irrational hK hL hT hcf hif hs hn hh hx hdx hix hleft

/-- A closed invariant set containing a distinct configuration fills the
entire product if each single seed has irrational access. -/
theorem eq_univ_of_irrationalAccess [Finite ι] (hK : IsClosed K)
    (hL : MapsTo (fun y i ↦ twist 0 f (y i)) K K)
    (hT : MapsTo (fun y i ↦ twist 1 G (y i)) K K)
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (ha : IrrationalAccess f G) {z : ι → ℂ} (hz : z ∈ K) (hd : Function.Injective z) :
    K = univ := by
  classical
  let := Fintype.ofFinite ι
  have hfull (S : Finset ι) : ∃ y ∈ freeOn K S, Function.Injective y := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨z, fun x hx ↦ (show x = z from funext fun i ↦ hx i (by simp)) ▸ hz, hd⟩
    | insert i S _ ih =>
      obtain ⟨y, hy, hdy⟩ := ih
      obtain ⟨w, hdw, hw⟩ := exists_fibre_of_access (isClosed_freeOn hK S) (mapsTo_freeOn hL S)
        (mapsTo_freeOn hT S) hcf hif hs hn hh ha hy hdy i
      refine ⟨w, ?_, hdw⟩
      intro x hx
      apply hw (x i)
      intro j hj
      by_cases hj' : j = i
      · simp [hj']
      · simpa [hj'] using hx j (by simp [hj, hj'])
  obtain ⟨y, hy, _⟩ := hfull Finset.univ
  exact eq_univ_of_forall fun x ↦ hy x (by simp)

end SigmoidSweep

/-- Common forward words from any finite distinct configuration are dense
when the right profile is squared-radius logistic and each single seed can
reach a noncentral irrational turn at either center. -/
theorem denseRange_forwardWord_logistic_of_irrationalAccess {ι : Type*} [Finite ι]
    {z : ι → ℂ} {f : ℝ → ℝ} (hcf : Continuous f) (hif : InjOn f (Ioi 0))
    {s R h : ℝ} {n : ℕ} (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (ha : IrrationalAccess f (logisticTurns (· ^ 2) s n R h)) (hd : Function.Injective z) :
    DenseRange (fun l i ↦ forwardWord f (logisticTurns (· ^ 2) s n R h) l (z i)) := by
  classical
  let g := logisticTurns (· ^ 2) s n R h
  let K := closure (range (fun l i ↦ forwardWord f g l (z i)))
  have hcg : Continuous g := continuous_logisticTurns (continuous_id.pow 2) hn _ _ _
  have hL : MapsTo (fun y i ↦ twist 0 f (y i)) K K := by
    refine MapsTo.closure ?_
      (continuous_pi fun i ↦ (continuous_twist hcf 0).comp (continuous_apply i))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [false], funext fun i ↦ forwardWord_append _ _ _ _ _⟩
  have hT : MapsTo (fun y i ↦ twist 1 g (y i)) K K := by
    refine MapsTo.closure ?_
      (continuous_pi fun i ↦ (continuous_twist hcg 1).comp (continuous_apply i))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [true], funext fun i ↦ forwardWord_append _ _ _ _ _⟩
  have hz : z ∈ K := subset_closure ⟨[], rfl⟩
  exact dense_iff_closure_eq.mpr
    (SigmoidSweep.eq_univ_of_irrationalAccess isClosed_closure hL hT hcf hif hs hn hh ha hz hd)

end TDCSG.Smoothing
