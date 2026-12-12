/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TDCSG.CriticalRadius.SwitchWalk
import TDCSG.ForMathlib.BoundedLifts

/-!
# Coset separation for bounded transverse offsets

Suppose a subgroup of the complex plane has auxiliary real coordinates in positive
dimension. Assume its image is dense in the product of the complex plane and the
auxiliary space, and its integer height is proper jointly with the product coordinates.
Each bounded window in the product contains only finitely many points from the
intersection with a subgroup whose integer height is proper in the complex plane.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius

/-- If the transverse space has positive dimension, a subgroup with a physically proper
integer height meets each jointly bounded window of a jointly dense, jointly proper
subgroup in finitely many points. -/
theorem finite_inter_transverse_ball_of_proper_height
    (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (hk : 0 < k) (w : H →+ (Fin k → ℝ))
    (hdense : DenseRange (fun z : H ↦ ((z : ℂ), w z)))
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    (D : AddSubgroup ℂ) (g : D →+ ℤ)
    (hgproper : ∀ (L : ℤ) (R : ℝ), {z : D | |g z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (R : ℝ) : {z : H | (z : ℂ) ∈ D ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite := by
  by_contra hinfinite
  let J := D.comap H.subtype
  let F := H.subtype.prod w
  have hdenseJ : Dense (J.map F : Set (ℂ × (Fin k → ℝ))) := by
    refine J.dense_map_of_infinite_bounded F h hdense (fun L S ↦ ?_) ⟨R, ?_⟩
    · change {z : H | |h z| ≤ L ∧ max ‖(z : ℂ)‖ ‖w z‖ ≤ S}.Finite
      simpa only [max_le_iff] using hproper L S
    · change {z : H | (z : ℂ) ∈ D ∧ max ‖(z : ℂ)‖ ‖w z‖ ≤ R}.Infinite
      simpa only [Set.Infinite, max_le_iff] using hinfinite
  let ι : J →+ D := (H.subtype.comp J.subtype).codRestrict D fun z ↦ z.property
  have hι : Function.Injective ι := fun _ _ hz ↦
    Subtype.ext (Subtype.ext (congrArg (fun d : D ↦ (d : ℂ)) hz))
  let γ := g.comp ι
  let f := F.comp J.subtype
  have hγproper (L : ℤ) (S : ℝ) :
      {z : J | |γ z| ≤ L ∧ ‖((z : H) : ℂ)‖ ≤ S}.Finite :=
    (hgproper L S).preimage hι.injOn
  have hunbounded (L : ℤ) : ∃ z : J, ‖f z‖ ≤ R ∧ L < |γ z| := by
    by_contra! hbound
    refine hinfinite (((hγproper L R).image J.subtype).subset ?_)
    rintro z ⟨hz, hphys, hw⟩
    exact ⟨⟨z, hz⟩, ⟨hbound ⟨z, hz⟩ (max_le_iff.2 ⟨hphys, hw⟩), hphys⟩, rfl⟩
  obtain ⟨n, hn, C, hC⟩ := f.exists_uniformly_bounded_multiples γ ⟨R, hunbounded⟩
  let S : Set J := {z | γ z = 0 ∧ ‖((z : H) : ℂ)‖ ≤ |(n : ℝ)| + C}
  have hS : S.Finite :=
    (hγproper 0 _).subset fun z hz ↦ ⟨by simp [hz.1], hz.2⟩
  obtain ⟨M, hM⟩ := (hS.image fun z : J ↦ ‖w (z : H)‖).bddAbove
  have hbound (z : J) (hz : ‖((z : H) : ℂ)‖ < 1) : ‖w (z : H)‖ ≤ M + C := by
    obtain ⟨u, hu, hu'⟩ := hC (γ z)
    obtain ⟨huphys, huw⟩ : ‖((u : H) : ℂ)‖ ≤ C ∧ ‖w (u : H)‖ ≤ C := max_le_iff.1 hu'
    -- Subtraction leaves a point in the finite, physically bounded height kernel.
    let s := n • z - u
    have hs : s ∈ S := by
      refine ⟨by simp [s, hu, mul_comm], ?_⟩
      change ‖n • ((z : H) : ℂ) - ((u : H) : ℂ)‖ ≤ _
      refine (norm_sub_le _ _).trans (add_le_add ?_ huphys)
      rw [norm_zsmul ℝ, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hz.le
    have hn' : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    calc
      ‖w (z : H)‖ ≤ |(n : ℝ)| * ‖w (z : H)‖ := le_mul_of_one_le_left (norm_nonneg _) hn'
      _ = ‖n • w (z : H)‖ := by rw [norm_zsmul ℝ, Real.norm_eq_abs]
      _ = ‖w (s : H) + w (u : H)‖ := by simp [s]
      _ ≤ M + C := (norm_add_le _ _).trans (add_le_add (hM ⟨s, hs, rfl⟩) huw)
  let U : Set (ℂ × (Fin k → ℝ)) := {v | ‖v.1‖ < 1 ∧ M + C < ‖v.2‖}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  let v : Fin k → ℝ := fun _ ↦ max 0 (M + C) + 1
  have hv : (0, v) ∈ U := by
    refine ⟨by simp, ?_⟩
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm v ⟨0, hk⟩)
    change M + C < ‖max 0 (M + C) + 1‖
    rw [Real.norm_of_nonneg (by positivity)]
    exact (le_max_right ..).trans_lt (lt_add_one _)
  obtain ⟨_, hx, hxU⟩ := hdenseJ.exists_mem_open hU ⟨_, hv⟩
  obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.1 hx
  exact hxU.2.not_ge (hbound ⟨z, hz⟩ hxU.1)

/-- The intersection of a bounded sequence with any translate of a subgroup with a
physically proper integer height is finite if the sequence has a finite coset cover
with bounded transverse offsets in a positive-dimensional transverse space. -/
theorem finite_range_inter_coset_of_transverse_cover
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (hk : 0 < k)
    (w : H →+ (Fin k → ℝ)) (B : ℝ)
    (hdense : DenseRange (fun z : H ↦ ((z : ℂ), w z)))
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    (D : AddSubgroup ℂ) (g : D →+ ℤ)
    (hgproper : ∀ (L : ℤ) (R : ℝ), {z : D | |g z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {a : ℕ → ℂ} (hbounded : Bornology.IsBounded (range a))
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (t : ℂ) : (range a ∩ {x : ℂ | x - t ∈ D}).Finite := by
  obtain ⟨R, hR⟩ := hbounded.exists_norm_le
  have hfin := finite_inter_transverse_ball_of_proper_height
    H h hk w hdense hproper D g hgproper (max (R + R) (B + B))
  let S (b : ℂ) : Set ℂ :=
    {x | x ∈ range a ∧ x - t ∈ D ∧ ∃ z : H, x = b + (z : ℂ) ∧ ‖w z‖ ≤ B}
  have hS (b : ℂ) : (S b).Finite := by
    by_cases hnonempty : (S b).Nonempty
    · obtain ⟨x₀, hx₀, ht₀, z₀, hz₀, hw₀⟩ := hnonempty
      refine (hfin.image fun d : H ↦ x₀ + (d : ℂ)).subset ?_
      rintro x ⟨hx, ht, z, hz, hw⟩
      have he : ((z - z₀ : H) : ℂ) = x - x₀ := by
        rw [AddSubgroup.coe_sub, hz, hz₀]
        abel
      refine ⟨z - z₀, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [he, ← sub_sub_sub_cancel_right x x₀ t]
        exact D.sub_mem ht ht₀
      · rw [he]
        exact (norm_sub_le _ _).trans ((add_le_add (hR x hx) (hR x₀ hx₀)).trans (le_max_left ..))
      · rw [map_sub]
        exact (norm_sub_le _ _).trans ((add_le_add hw hw₀).trans (le_max_right ..))
      · change x₀ + ((z - z₀ : H) : ℂ) = x
        rw [he, add_sub_cancel]
    · rw [not_nonempty_iff_eq_empty.mp hnonempty]
      exact finite_empty
  refine (A.finite_toSet.biUnion fun b _ ↦ hS b).subset ?_
  rintro x ⟨⟨i, rfl⟩, ht⟩
  obtain ⟨b, hb, z, hz, hw⟩ := hcoset i
  exact mem_iUnion₂.2 ⟨b, hb, mem_range_self i, ht, z, hz, hw⟩

/-- A bounded sequence with infinite range and a finite coset cover with bounded
transverse offsets visits infinitely many cosets of every subgroup with a physically
proper integer height when the transverse space has positive dimension. -/
theorem infinite_coset_range_of_transverse_cover
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (hk : 0 < k)
    (w : H →+ (Fin k → ℝ)) (B : ℝ)
    (hdense : DenseRange (fun z : H ↦ ((z : ℂ), w z)))
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    (D : AddSubgroup ℂ) (g : D →+ ℤ)
    (hgproper : ∀ (L : ℤ) (R : ℝ), {z : D | |g z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {a : ℕ → ℂ} (hbounded : Bornology.IsBounded (range a)) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B) :
    (range fun i ↦ (a i : ℂ ⧸ D)).Infinite := by
  apply (infinite_coset_range_iff_not_finite_cover D a).2
  rintro ⟨T, hT⟩
  refine hinf ((T.finite_toSet.biUnion fun t _ ↦
    finite_range_inter_coset_of_transverse_cover
      A H h hk w B hdense hproper D g hgproper hbounded hcoset t).subset ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨t, ht, z, hz⟩ := hT i
  refine mem_iUnion₂.2 ⟨t, ht, mem_range_self i, ?_⟩
  change a i - t ∈ D
  simpa only [hz, add_sub_cancel_left] using z.2

end TDCSG.CriticalRadius
