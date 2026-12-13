/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.JointNoise
public import TDCSG.Walls.FoldCodeGeometry

/-!
# Joint correction in physical Penrose charts

* `exists_physical_iff` realizes the joint code at 125 distinct bulk sites,
  with valid charts on every tiling side, the joint equations and recovery
  of every outer product, iff the positive radius is below the necklace bound.
* `exists_jointKL_iff` gives the same threshold using only the joint equations
  for the fixed code and sites anywhere in the closed disk union.
-/

@[expose] public section

open Metric TDCSG.Physics.Code TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.Five.Joint

open FoldCode FoldKnillLaflamme Label

noncomputable section

variable {r : ℝ} {P : Fin 25 → ℂ}

/-- A copy of the point alphabet at each of the five weight-two addresses. -/
def bulk (P : Fin 25 → ℂ) (t : Triple) : ℂ :=
  2 * proj (addressLabel t.1) + (1 + P (index t.2))

/-- The original three-register amplitudes on bulk sites, extended by zero. -/
def physical (P : Fin 25 → ℂ) (x : Symbol → ℂ) : ℂ → ℂ :=
  Function.extend (bulk P) (state x) 0

/-- Read one diagonal address block through its chart and apply the word for that address. -/
def physicalBranch (P : Fin 25 → ℂ) (i : Symbol) (g : GG 5 5 r r) (x : Symbol → ℂ) :
    affectedSupport r P → ℂ :=
  wordAmplitude P g fun t ↦ physical P x (unfoldChart (addressLabel i) (P t))

/-- The matrix on physical disk sites after both errors. -/
def output (P : Fin 25 → ℂ) (g : Symbol → GG 5 5 r r) (x y : Symbol → ℂ) :
    affectedSupport r P → affectedSupport r P → ℂ :=
  Patch.Correctable.erase (fun i ↦ physicalBranch P i (g i) x)
    (fun i ↦ physicalBranch P i (g i) y)

/-- The chosen charts send all five copies to the same alphabet. -/
theorem fold_bulk (P : Fin 25 → ℂ) (t : Triple) :
    foldChart (addressLabel t.1) (bulk P t) = P (index t.2) := by
  rw [foldChart, bulk, add_sub_cancel_left, weight_addressLabel]
  push_cast
  ring

theorem bulk_valid (hm : ∀ i, P i ∈ ball leftCenter r) (k : ℕ) (t : Triple) :
    FoldValid k r (addressLabel t.1) (bulk P t) := by
  refine ⟨Or.inl (weight_addressLabel _), ?_, ?_⟩
  · rw [proj_addressLabel]
    exact (shallow_neighbor k t.1).1
  · rw [bulk, add_sub_cancel_left, add_comm]
    simpa [dist_eq_norm, leftCenter] using (mem_ball.mp (hm (index t.2))).le

theorem point_injective (hs : CommonSyndrome (r := r) P 0) : Function.Injective P :=
  fun i j h ↦ ((hs 1 1 i j).mp h).1

/-- Even with overlapping charts, the chosen copies are disjoint. -/
theorem bulk_injective (hs : CommonSyndrome (r := r) P 0)
    {p : ℂ} (hp : ∀ t, P t ∈ ball p (1 / 2)) : Function.Injective (bulk P) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  by_cases hab : a = b
  · subst b
    exact Prod.ext rfl (index.injective (point_injective hs (add_left_cancel (add_left_cancel h))))
  simp only [bulk, proj_addressLabel] at h
  have he : 2 * (dir a - dir b) = P (index t) - P (index s) := by linear_combination h
  have hn := dist_triangle_right (P (index t)) (P (index s)) p
  rw [dist_eq_norm, ← he, norm_mul, Complex.norm_ofNat] at hn
  linarith [dir_separation hab, mem_ball.mp (hp (index s)), mem_ball.mp (hp (index t))]

theorem point_counts (hs : CommonSyndrome (r := r) P 0) (hi : Function.Injective (bulk P)) :
    (Set.range (bulk P)).ncard = 125 ∧ (Set.range P).ncard = 25 := by
  rw [Set.ncard_range_of_injective hi, Set.ncard_range_of_injective (point_injective hs)]
  simp [Nat.card_eq_fintype_card, Triple, Pair, Symbol]

theorem physicalBranch_eq (hi : Function.Injective (bulk P)) (i : Symbol)
    (g : GG 5 5 r r) (x : Symbol → ℂ) :
    physicalBranch P i g x = branch P i g x := by
  have hu (t : Fin 25) : unfoldChart (addressLabel i) (P t) = bulk P (i, index.symm t) := by
    have he : foldChart (addressLabel i) (bulk P (i, index.symm t)) = P t :=
      (fold_bulk P (i, index.symm t)).trans (congrArg P (index.apply_symm_apply t))
    exact (congrArg (unfoldChart (addressLabel i)) he.symm).trans (unfoldChart_foldChart ..)
  unfold physicalBranch branch
  congr 1
  funext t
  rw [hu]
  exact hi.extend_apply _ _ _

/-- No permutation or erased-address input is supplied to the decoder. -/
theorem recover_output (hs : CommonSyndrome (r := r) P 0) (hi : Function.Injective (bulk P))
    (g : Symbol → GG 5 5 r r) (x y : Symbol → ℂ) (b c : Symbol) :
    decode hs (output P g x y) b c = x b * conj (y c) := by
  simp only [output, physicalBranch_eq hi]
  exact recover hs g x y b c

/-- A placement with valid charts, distinct sites, joint equations and exact recovery. -/
def PhysicalCode (r : ℝ) (P : Fin 25 → ℂ) : Prop :=
  (∀ i, P i ∈ ball leftCenter r) ∧ Function.Injective (bulk P) ∧
    (Set.range (bulk P)).ncard = 125 ∧ (Set.range P).ncard = 25 ∧
    (∀ k t, FoldValid k r (addressLabel t.1) (bulk P t) ∧
      foldChart (addressLabel t.1) (bulk P t) = P (index t.2)) ∧
    JointKL (r := r) P ∧ ∃ hs : CommonSyndrome (r := r) P 0,
      ∀ (g : Symbol → GG 5 5 r r) (x y : Symbol → ℂ) (b c : Symbol),
        decode hs (output P g x y) b c = x b * conj (y c)

/-- The physical code exists exactly below the necklace radius, at positive radii. -/
theorem exists_physical_iff (hr : 0 < r) :
    (∃ P, PhysicalCode r P) ↔ r < necklaceRadius 5 := by
  constructor
  · rintro ⟨P, hm, -, -, -, -, hkl, -⟩
    exact lt_of_jointKL hr (fun i ↦ Or.inl (ball_subset_closedBall (hm i))) hkl
  · intro hlt
    obtain ⟨p, P, hm, he⟩ := exists_small_common_syndrome hr hlt 25
    have hs : CommonSyndrome (r := r) P 0 := by
      intro g h i j
      rw [he g h i j, he g h 0 0, and_iff_right rfl]
    have hi := bulk_injective hs (p := p) fun i ↦ (hm i).2
    obtain ⟨hb, hp⟩ := point_counts hs hi
    exact ⟨P, fun i ↦ (hm i).1, hi, hb, hp,
      fun k t ↦ ⟨bulk_valid (fun i ↦ (hm i).1) k t, fold_bulk P t⟩, jointKL hs,
      hs, recover_output hs hi⟩

/-- The same threshold already follows from the joint equations alone, even if the
sites can lie anywhere in the closed disk union. -/
theorem exists_jointKL_iff (hr : 0 < r) :
    (∃ P : Fin 25 → ℂ, (∀ i, P i ∈ closedUnion r) ∧ JointKL (r := r) P) ↔
      r < necklaceRadius 5 := by
  constructor
  · rintro ⟨P, hm, hkl⟩
    exact lt_of_jointKL hr hm hkl
  · intro hlt
    obtain ⟨P, hm, -, -, -, -, hkl, -⟩ := (exists_physical_iff hr).mpr hlt
    exact ⟨P, fun i ↦ Or.inl (ball_subset_closedBall (hm i)), hkl⟩

end

end TDCSG.Five.Joint

end
