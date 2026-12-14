/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CosetWalk
import Mathlib.Topology.GDelta.Basic

/-!
# Height bounds for walks on compact sets with empty interior

In a dense group with a proper integer height, every bounded jump size gives
a uniform bound for the number of distinct vertices of a walk. The bound is
uniform in the starting point and requires no invariance of the compact set.
-/

@[expose] public section

open Metric Set

namespace TDCSG.CriticalRadius.PlanarRank

/-- Uniform size bound, allowing repetitions and arbitrary starting points. -/
def Uniform (K D : Set ℂ) : Prop :=
  ∃ B : ℕ, ∀ x : ℕ → ℂ, range x ⊆ K → (∀ i, x (i + 1) - x i ∈ D) →
    (range x).Finite ∧ (range x).ncard ≤ B

variable {K D : Set ℂ} {H : AddSubgroup ℂ}

/-- Only finitely many elements have bounded height and bounded physical size. -/
def ProperHeight (h : H →+ ℤ) : Prop :=
  ∀ (J : ℤ) (R : ℝ), {z : H | |h z| ≤ J ∧ ‖(z : ℂ)‖ ≤ R}.Finite

theorem ProperHeight.neg {h : H →+ ℤ} (hp : ProperHeight h) : ProperHeight (-h) :=
  fun J R ↦ by simpa using hp J R

private theorem holes (hc : IsCompact K) (hi : interior K = ∅)
    (hd : Dense (H : Set ℂ)) {h : H →+ ℤ} (hp : ProperHeight h) (F : Set H) (hf : F.Finite) :
    ∃ B : ℤ, ∀ x ∈ K, ∃ g : H, 0 < h g ∧ h g ≤ B ∧ ‖(g : ℂ)‖ < 1 ∧
      ∀ b ∈ F, x + g + (b : ℂ) ∉ K := by
  let : Finite F := hf
  let e (b : F) := Homeomorph.addRight ((b : H) : ℂ)
  let T := ⋃ b, e b ⁻¹' K
  have ht : IsClosed T :=
    isClosed_iUnion_of_finite fun b ↦ hc.isClosed.preimage (e b).continuous
  have hn : IsNowhereDense T := .iUnion fun b ↦ by
    rw [(hc.isClosed.preimage (e b).continuous).isNowhereDense_iff,
      ← (e b).preimage_interior, hi, preimage_empty]
  let U (g : {g : H // 0 < h g ∧ ‖(g : ℂ)‖ < 1}) :=
    (Homeomorph.addRight ((g : H) : ℂ)) ⁻¹' Tᶜ
  have hu (g) : IsOpen (U g) := ht.isOpen_compl.preimage (Homeomorph.addRight _).continuous
  have hcover : K ⊆ ⋃ g, U g := by
    intro x _
    have hne : (ball x 1 \ T).Nonempty := by
      by_contra! he
      have : x ∈ interior T :=
        interior_maximal (sdiff_eq_empty.mp he) isOpen_ball (mem_ball_self zero_lt_one)
      rw [ht.isNowhereDense_iff.mp hn] at this
      exact this
    obtain ⟨y, hy⟩ := hne
    obtain ⟨ε, hε, he⟩ := isOpen_iff.mp (isOpen_ball.sdiff ht) y hy
    have hd' : DenseRange H.subtype := by simpa [DenseRange] using hd
    obtain ⟨g, hg, hg'⟩ :=
      CosetWalk.exists_large_height_near h H.subtype hd' hp (y - x) hε 1
    have hx : x + (g : ℂ) ∈ ball x 1 \ T := by
      apply he
      rw [mem_ball, dist_eq_norm, add_comm, add_sub_assoc, ← neg_sub y x, ← sub_eq_add_neg]
      rw [dist_eq_norm] at hg
      exact hg
    exact mem_iUnion.mpr ⟨⟨g, by omega, by simpa [dist_eq_norm] using hx.1⟩, hx.2⟩
  obtain ⟨A, ha⟩ := hc.elim_finite_subcover U hu hcover
  obtain ⟨B, hb⟩ := (A.finite_toSet.image (fun g ↦ h g.val)).bddAbove
  refine ⟨B, fun x hx ↦ ?_⟩
  obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp (ha hx)
  exact ⟨g, g.2.1, hb (mem_image_of_mem _ hg), g.2.2, fun b hb hk ↦
    hxg (mem_iUnion.mpr ⟨⟨b, hb⟩, hk⟩)⟩

private theorem upper (hc : IsCompact K) (hi : interior K = ∅)
    (hd : Dense (H : Set ℂ)) {h : H →+ ℤ} (hp : ProperHeight h) (J : ℤ) :
    ∃ B : ℤ, ∀ x : ℂ, ∀ y : ℕ → H, y 0 = 0 → (∀ i, x + (y i : ℂ) ∈ K) →
      (∀ i, |h (y (i + 1) - y i)| ≤ J) → ∀ i, h (y i) ≤ B := by
  obtain ⟨R, hr⟩ := hc.bddAbove_image continuous_norm.continuousOn
  obtain ⟨B, hb⟩ := holes hc hi hd hp _ (hp J (R + R + 1))
  refine ⟨B, fun x y hz hy hs i ↦ ?_⟩
  have hx : x ∈ K := by simpa [hz] using hy 0
  obtain ⟨g, hg, hgB, hgn, hmiss⟩ := hb x hx
  suffices h (y i) < h g from this.le.trans hgB
  induction i with
  | zero => simpa [hz]
  | succ i ih =>
    by_contra! he
    have hJ := hs i
    rw [map_sub, abs_le] at hJ
    apply hmiss (y (i + 1) - g)
    · refine ⟨by rw [map_sub, abs_le]; omega, ?_⟩
      rw [AddSubgroup.coe_sub]
      have hnorm : ‖(y (i + 1) : ℂ)‖ ≤ R + R := by
        simpa using (norm_sub_le (x + (y (i + 1) : ℂ)) x).trans
          (add_le_add (hr (mem_image_of_mem _ (hy _))) (hr (mem_image_of_mem _ hx)))
      exact (norm_sub_le ..).trans (add_le_add hnorm hgn.le)
    · simpa [add_assoc] using hy (i + 1)

/-- A finite step set inside a dense group with a proper integer height
has uniformly bounded walks on every compact set with empty interior. -/
theorem uniform_of_height (hc : IsCompact K) (hi : interior K = ∅)
    (hd : Dense (H : Set ℂ)) {h : H →+ ℤ} (hp : ProperHeight h)
    (hf : D.Finite) (hs : D ⊆ H) : Uniform K D := by
  obtain ⟨R, hr⟩ := hc.bddAbove_image continuous_norm.continuousOn
  obtain ⟨J, hj⟩ := ((hf.preimage H.subtype_injective.injOn).image (fun z ↦ |h z|)).bddAbove
  obtain ⟨A, ha⟩ := upper hc hi hd hp J
  obtain ⟨B, hb⟩ := upper hc hi hd hp.neg J
  let F := {z : H | |h z| ≤ max A B ∧ ‖(z : ℂ)‖ ≤ R + R}
  have hf' : F.Finite := hp _ _
  refine ⟨F.ncard, fun x hx hx' ↦ ?_⟩
  have hm (i : ℕ) : x i - x 0 ∈ H := by
    induction i with
    | zero => simp
    | succ i ih => simpa using H.add_mem (hs (hx' i)) ih
  let y (i : ℕ) : H := ⟨_, hm i⟩
  have hz : y 0 = 0 := Subtype.ext (sub_self _)
  have hy (i : ℕ) : x 0 + (y i : ℂ) ∈ K := by simpa [y] using hx (mem_range_self i)
  have hj' (i : ℕ) : |h (y (i + 1) - y i)| ≤ J := by
    apply hj
    refine ⟨_, ?_, rfl⟩
    change x (i + 1) - x 0 - (x i - x 0) ∈ D
    simpa using hx' i
  have h₁ := ha _ _ hz hy hj'
  have h₂ := hb _ _ hz hy (by simpa only [AddMonoidHom.neg_apply, abs_neg] using hj')
  have hsub : range x ⊆ (fun z : H ↦ x 0 + (z : ℂ)) '' F := by
    rintro _ ⟨i, rfl⟩
    refine ⟨y i, ⟨?_, ?_⟩, by simp [y]⟩
    · have := h₁ i
      have := h₂ i
      rw [AddMonoidHom.neg_apply] at this
      rw [abs_le]
      omega
    · exact (norm_sub_le ..).trans (add_le_add (hr (mem_image_of_mem _ (hx (mem_range_self i))))
        (hr (mem_image_of_mem _ (hx (mem_range_self 0)))))
  exact ⟨(hf'.image _).subset hsub, (ncard_le_ncard hsub (hf'.image _)).trans
    (ncard_image_le hf')⟩

end TDCSG.CriticalRadius.PlanarRank

end
