/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PairedPlaneFoldBasic
import TDCSG.Walls.FiniteErrors

/-!
# A Borel decoder of a noisy pair

Enumerate pairs of inverse words and the two orientations. At the first test
returning to the Borel fold image, read the residual from the inverse fold.
Independent orbit separation and swap exclusion give the same result for
every successful test.
-/

@[expose] public section

open Metric MeasureTheory Set TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- `true` reverses the order of a two-site observation. -/
def hybridOrder : Bool → ℂ × ℂ → ℂ × ℂ
  | false => id
  | true => Prod.swap

@[simp] theorem hybridOrder_hybridOrder (b : Bool) (p : ℂ × ℂ) :
    hybridOrder b (hybridOrder b p) = p := by
  cases b <;> rfl

private theorem measurable_hybridOrder (b : Bool) : Measurable (hybridOrder b) := by
  cases b
  · exact measurable_id
  · exact measurable_swap

private theorem measurable_letterPerm (r : ℝ) (l : Letter) : Measurable (l.perm 5 r) := by
  classical
  have he : (⇑(l.perm 5 r)) = (closedBall l.center r).piecewise (l.glob 5) id := by
    funext z
    by_cases hz : z ∈ closedBall l.center r
    · rw [piecewise_eq_of_mem _ _ _ hz, Letter.perm_apply_of_mem hz]
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      have hfix : diskPerm 5 l.center r z = z := diskRotation_of_notMem hz
      cases l
      · exact hfix
      · exact Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm
      · exact hfix
      · exact Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm
  rw [he]
  have hc : Continuous (l.glob 5) := by unfold Letter.glob; fun_prop
  exact Measurable.piecewise isClosed_closedBall.measurableSet hc.measurable measurable_id

/-- The actual action of a finite disk word is a Borel map. -/
theorem measurable_applyWord (r : ℝ) (w : List Letter) : Measurable (applyWord 5 r w) := by
  induction w with
  | nil => exact measurable_id
  | cons l w ih => exact ih.comp (measurable_letterPerm r l)

namespace PairPlaneFoldData

variable {k B : ℕ} {r : ℝ} {F : ℂ → ℂ × ℂ}

/-- The residual and orientation agree whenever both ordered site-orbit comparisons hold. -/
theorem residual_order_eq_of_mem_orbits (h : PairPlaneFoldData k r B F)
    {x y : ℂ} {b c : Bool}
    (h₁ : (hybridOrder c (F y)).1 ∈ orbit 5 5 r r (hybridOrder b (F x)).1)
    (h₂ : (hybridOrder c (F y)).2 ∈ orbit 5 5 r r (hybridOrder b (F x)).2) :
    (planeResidual k x, b) = (planeResidual k y, c) := by
  cases b <;> cases c
  · exact Prod.ext (h.residual_eq_of_mem_orbits x y h₁ h₂) rfl
  · exact (h.not_swapped_orbits x y h₁ h₂).elim
  · exact (h.not_swapped_orbits x y h₂ h₁).elim
  · exact Prod.ext (h.residual_eq_of_mem_orbits x y h₂ h₁) rfl

/-- One Borel decoder recovers the residual and orientation after any two disk permutations.
The permutations act on the entries of the possibly reversed input pair. -/
theorem exists_hybridPairDecoder (h : PairPlaneFoldData k r B F) :
    ∃ D : ℂ × ℂ → ℂ × Bool, Measurable D ∧
      ∀ (x : ℂ) (g₁ g₂ : GG 5 5 r r) (b : Bool),
        D (g₁.val (hybridOrder b (F x)).1, g₂.val (hybridOrder b (F x)).2) =
          (planeResidual k x, b) := by
  classical
  have : Finite Letter := Finite.of_surjective (fun i : Fin 4 ↦ ![Letter.a, .aInv, .b, .bInv] i)
    (fun l ↦ by cases l; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
  have : Nonempty (Bool × List Letter × List Letter) := ⟨(false, [], [])⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Bool × List Letter × List Letter)
  let pull (c : Bool × List Letter × List Letter) (z : ℂ × ℂ) :=
    hybridOrder c.1 (applyWord 5 r c.2.1 z.1, applyWord 5 r c.2.2 z.2)
  have hpull (c : Bool × List Letter × List Letter) : Measurable (pull c) :=
    (measurable_hybridOrder c.1).comp
      (((measurable_applyWord r c.2.1).comp measurable_fst).prodMk
        ((measurable_applyWord r c.2.2).comp measurable_snd))
  let U (n : ℕ) := pull (e n) ⁻¹' range F
  have hU (n : ℕ) : MeasurableSet (U n) :=
    h.embedding.measurableSet_range.preimage (hpull (e n))
  let T := ⋃ n, U n
  have hT : MeasurableSet T := MeasurableSet.iUnion hU
  have hex (z : T) : ∃ n, (z : ℂ × ℂ) ∈ U n := mem_iUnion.mp z.2
  obtain ⟨back, hback, hbackF⟩ :=
    h.embedding.exists_measurable_extend (measurable_planeResidual k) (fun _ ↦ ⟨0⟩)
  let decodeAt (n : ℕ) (z : ℂ × ℂ) := (back (pull (e n) z), (e n).1)
  let decode (z : T) := decodeAt (Nat.find (hex z)) z
  have hdecodeAt (n : ℕ) : Measurable (decodeAt n) :=
    (hback.comp (hpull (e n))).prodMk measurable_const
  have hdecode : Measurable decode := Measurable.find
    (f := fun n (z : T) ↦ decodeAt n z) (p := fun n (z : T) ↦ (z : ℂ × ℂ) ∈ U n)
    (fun n ↦ (hdecodeAt n).comp measurable_subtype_coe)
    (fun n ↦ (hU n).preimage measurable_subtype_coe) hex
  obtain ⟨D, hD, hDT⟩ := (MeasurableEmbedding.subtype_coe hT).exists_measurable_extend hdecode
    (fun _ ↦ ⟨(0, false)⟩)
  refine ⟨D, hD, fun x g₁ g₂ b ↦ ?_⟩
  let z := (g₁.val (hybridOrder b (F x)).1, g₂.val (hybridOrder b (F x)).2)
  obtain ⟨w₁, hw₁⟩ := FiniteErrors.exists_wordPerm_eq g₁⁻¹
  obtain ⟨w₂, hw₂⟩ := FiniteErrors.exists_wordPerm_eq g₂⁻¹
  have inv₁ (p : ℂ) : applyWord 5 r w₁ (g₁.val p) = p := by
    rw [← FiniteErrors.wordPerm_apply, hw₁]
    exact g₁.val.symm_apply_apply p
  have inv₂ (p : ℂ) : applyWord 5 r w₂ (g₂.val p) = p := by
    rw [← FiniteErrors.wordPerm_apply, hw₂]
    exact g₂.val.symm_apply_apply p
  have hz : z ∈ T := by
    obtain ⟨n, hn⟩ := he (b, w₁, w₂)
    refine mem_iUnion.mpr ⟨n, x, ?_⟩
    simp only [hn, pull, z, inv₁, inv₂]
    exact (hybridOrder_hybridOrder b (F x)).symm
  let zT : T := ⟨z, hz⟩
  let n := Nat.find (hex zT)
  obtain ⟨y, hy⟩ : pull (e n) z ∈ range F := Nat.find_spec (hex zT)
  have hy' : (applyWord 5 r (e n).2.1 z.1, applyWord 5 r (e n).2.2 z.2) =
      hybridOrder (e n).1 (F y) := by
    rw [hy]
    exact (hybridOrder_hybridOrder _ _).symm
  have h₁ : (hybridOrder (e n).1 (F y)).1 ∈ orbit 5 5 r r (hybridOrder b (F x)).1 :=
    congrArg Prod.fst hy' ▸ applyWord_mem_orbit _ ⟨g₁.val, g₁.property, rfl⟩
  have h₂ : (hybridOrder (e n).1 (F y)).2 ∈ orbit 5 5 r r (hybridOrder b (F x)).2 :=
    congrArg Prod.snd hy' ▸ applyWord_mem_orbit _ ⟨g₂.val, g₂.property, rfl⟩
  have hD_z : D z = (back (pull (e n) z), (e n).1) := congrFun hDT zT
  rw [hD_z, ← hy, show back (F y) = planeResidual k y from congrFun hbackF y]
  exact (h.residual_order_eq_of_mem_orbits h₁ h₂).symm

/-- The Penrose address cannot be recovered from the two sites after an arbitrary common word. -/
theorem not_exists_hybridAddressDecoder (h : PairPlaneFoldData k r B F) :
    ¬ ∃ D : ℂ × ℂ → ℂ, ∀ (x : ℂ) (g : GG 5 5 r r),
      D (g.val (F x).1, g.val (F x).2) = planeAddress k x := by
  rintro ⟨D, hD⟩
  have hnontrivial := (penroseSide_infinite k).nontrivial
  obtain ⟨p, hp, q, hq, hpq⟩ := hnontrivial
  have hr : planeResidual k p = planeResidual k q := by
    rw [planeResidual_eq_zero hp, planeResidual_eq_zero hq]
  obtain ⟨g, hg₁, hg₂⟩ := (h.diagonal_orbit_iff p q).mpr hr
  have hsame := hD p g
  rw [hg₁, hg₂, planeAddress_eq_self hp] at hsame
  apply hpq
  have hq' : D (F q) = q := by
    simpa [planeAddress_eq_self hq] using hD q 1
  exact hsame.symm.trans hq'

end PairPlaneFoldData

end TDCSG.Five.Label

end
