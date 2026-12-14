/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PermutationKL
public import TDCSG.Walls.PairInfinite
public import TDCSG.Walls.SpinKLBasic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Phase-free disk errors on one register

A common syndrome is the exact condition on point kets. Arbitrary
square-summable columns are allowed in the obstruction at order ten
from radius forty on.
-/

@[expose] public noncomputable section

open Set Metric TDCSG.Supercritical TDCSG.InfiniteErasure
  TDCSG.InfiniteErasure.SingleExcitation
open scoped InnerProductSpace lp

namespace TDCSG.PermutationKL

variable {m n : ℕ} {r : ℝ} {ι : Type*} {C : ι → SpinKL.Site}

/-- No erasure and no site phase. The allowed sites are the union of
the two closed disks, with one complex amplitude per site. -/
def ExistsCode (ι : Type*) (m n : ℕ) (r : ℝ) : Prop :=
  ∃ C : ι → SpinKL.Site, SpinKL.Supported (closedUnion r) C ∧ KL (GG m n r r) C

theorem error_ket (g : Equiv.Perm ℂ) (x : ℂ) : error g (ket x) = ket (g x) :=
  error_single g x 1

private theorem entry_iff (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    (if P then (1 : ℂ) else 0) = (if R then 1 else 0) * (if Q then 1 else 0) ↔
      (P ↔ Q ∧ R) := by
  split_ifs <;> simp_all

/-- For any injective alphabet of point kets the Hilbert-space equations
are equivalent to the common syndrome rule, including for infinite alphabets. -/
theorem kl_ket_iff (f : ι ↪ ℂ) :
    KL (GG m n r r) (fun i ↦ ket (f i)) ↔ SyndromeSet m n r (range f) := by
  classical
  rw [kl_iff_pairwise]
  constructor
  · rintro ⟨_, h⟩ g k _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨a, rfl⟩
    obtain ⟨z, hz⟩ := h g k
    have hz' : z = if g.val (f a) = k.val (f a) then 1 else 0 := by
      simpa only [error_ket, inner_ket, ↓reduceIte, mul_one] using (hz a a).symm
    have hij := hz i j
    rw [error_ket, error_ket, inner_ket, inner_ket, hz'] at hij
    exact (entry_iff _ _ _).mp hij
  · intro hs
    refine ⟨DiskExcitation.ket_orthonormal _ f.injective, fun g k ↦ ?_⟩
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨0, fun i ↦ isEmptyElim i⟩
    | inr h =>
      obtain ⟨a⟩ := h
      refine ⟨if g.val (f a) = k.val (f a) then 1 else 0, fun i j ↦ ?_⟩
      have hc := hs g k _ (mem_range_self i) _ (mem_range_self j) _ (mem_range_self a)
      rw [error_ket, error_ket, inner_ket, inner_ket, entry_iff]
      exact hc

/-- Below the universal infinitude threshold a syndrome ball suffices for
every alphabet admitting an injection into the plane. -/
theorem existsCode_of_lt_superRadius (h : Admissible m n) (hr : 0 < r)
    (ht : r < superRadius m n) (e : ι ↪ ℂ) : ExistsCode ι m n r := by
  obtain ⟨z, δ, hδ, hb, hs⟩ := (exists_syndrome_ball_iff h hr).mpr ht
  let b : ℂ ≃ₜ ball z δ :=
    Homeomorph.unitBall.trans (OpenPartialHomeomorph.unitBallBall z δ hδ).toHomeomorphSourceTarget
  let f := (e.trans b.toEquiv.toEmbedding).trans (Function.Embedding.subtype _)
  have hf : range f ⊆ ball z δ := by
    rintro _ ⟨i, rfl⟩
    exact (b (e i)).property
  refine ⟨fun i ↦ ket (f i), SpinKL.supported_ket ((hf.trans hb).trans
    (openUnion_subset_closedUnion r)), (kl_ket_iff f).mpr ?_⟩
  exact fun g k x hx y hy w hw ↦ hs g k x (hf hx) y (hf hy) w (hf hw)

/-- The positive range below two at order ten, including continuum many labels. -/
theorem existsCode_ten (hr : 0 < r) (ht : r < 2) (e : ι ↪ ℂ) : ExistsCode ι 10 10 r :=
  existsCode_of_lt_superRadius (by unfold Admissible; decide) hr (by rwa [superRadius_ten]) e

/-- At order ten the infinite-suborbit argument applies to the whole closed
union from radius forty, regardless of support size. -/
theorem not_kl_ten [Nontrivial ι] (hr : 40 ≤ r) (hs : SpinKL.Supported (closedUnion r) C) :
    ¬ KL (GG 10 10 r r) C :=
  not_kl_of_infinite_suborbits hs fun _ hq _ hp ↦ PairFrame.infinite_suborbit_ten hr hp hq

theorem not_existsCode_ten (ι : Type*) [Nontrivial ι] (hr : 40 ≤ r) :
    ¬ ExistsCode ι 10 10 r := by
  rintro ⟨_, hs, h⟩
  exact not_kl_ten hr hs h

end TDCSG.PermutationKL
