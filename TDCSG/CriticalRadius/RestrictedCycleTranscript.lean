/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RestrictedCyclePolicy
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Mixed transcripts compared three tests at a time

Every triple of pulled-back tests can use its own registration in the convex
hull of a model. Helly's theorem turns these local matches into a single
enclosing disk. No common registration or exact infinite path is required.
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.RestrictedCycle

open ProjectionHeight

/-- Match up to three tests by one plane isometry, chosen anew for each triple. -/
def Matches (A : Finset ℂ) (B : Set ℂ) (ε : ℝ) : Prop :=
  ∀ I ⊆ A, I.card ≤ 3 →
    ∃ f : ℂ ≃ᵢ ℂ, ∀ x ∈ I, ∃ y ∈ convexHull ℝ B, dist (f x) y ≤ ε

/-- Arbitrarily many distinct mixed frames obtained from finite sets of tests
matching the model to arbitrary accuracy. -/
def Transcripts (m n : ℕ) (B : Set ℂ) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ A : Finset ℂ, ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n A).encard ∧
    Matches A B ε

variable {m n k : ℕ} {A : Finset ℂ} {B : Set ℂ} {p : ℂ} {r ε : ℝ}

/-- Triple registration costs only the given pointwise tolerance in the radius. -/
theorem Matches.enclose (h : Matches A B ε) (hs : B ⊆ closedBall p r) :
    ∃ q : ℂ, (A : Set ℂ) ⊆ closedBall q (r + ε) := by
  have hh : convexHull ℝ B ⊆ closedBall p r := convexHull_min hs (convex_closedBall _ _)
  have hthree (I : Finset ℂ) (hi : I ⊆ A) (hc : I.card ≤ Module.finrank ℝ ℂ + 1) :
      (⋂ x ∈ I, closedBall x (r + ε)).Nonempty := by
    obtain ⟨f, hf⟩ := h I hi (by simpa only [Complex.finrank_real_complex] using hc)
    refine ⟨f.symm p, mem_iInter₂.mpr fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hf x hx
    rw [mem_closedBall, ← f.dist_eq, f.apply_symm_apply, dist_comm, add_comm]
    exact (dist_triangle _ y _).trans (add_le_add hxy (mem_closedBall.mp (hh hy)))
  obtain ⟨q, hq⟩ := Convex.helly_theorem' (𝕜 := ℝ) (s := A)
    (F := fun x ↦ closedBall x (r + ε)) (fun _ _ ↦ convex_closedBall _ _) hthree
  exact ⟨q, fun x hx ↦ mem_closedBall_comm.mp (mem_iInter₂.mp hq x hx)⟩

/-- A single transcript bounds the corresponding finite threshold. -/
theorem Matches.threshold_le (h : Matches A B ε) (had : Admissible m n)
    (hf : ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n A).encard) (hs : B ⊆ closedBall p r) :
    threshold m n k ≤ r + ε := by
  obtain ⟨q, hq⟩ := h.enclose hs
  exact (isLeast_threshold had k).2 ⟨q, hf.trans (encard_le_encard (frames_mono hq))⟩

/-- The first radius is at most every enclosing radius of a matching model. -/
theorem Transcripts.first_le (h : Transcripts m n B) (had : Admissible m n)
    (hs : B ⊆ closedBall p r) : firstRadius m n ≤ r := by
  rw [firstRadius_eq_iSup_threshold had]
  apply ciSup_le
  intro k
  by_contra! he
  obtain ⟨_, hf, ht⟩ := h k ((threshold m n k - r) / 2) (by linarith)
  linarith only [ht.threshold_le had hf hs, he]

/-- Exact unbounded frame data always supply finite transcripts by pruning. -/
theorem transcripts_of_frames (had : Admissible m n) (hf : (frames m n B).Infinite) :
    Transcripts m n B := by
  intro k ε hε
  have hn : m.lcm n ≠ 0 := by have := three_le_lcm had; omega
  obtain ⟨F, A, _, hF, _, ha, _, hp⟩ := short_support (A := B) hn (k + 1)
    (by rw [hf.encard_eq]; exact le_top)
  have hs : (F : Set (ℂ × ℂ)) ⊆ frames m n A := by
    intro f h
    obtain ⟨i, _, hi⟩ := hp f h
    exact ⟨i, hi⟩
  refine ⟨A, ?_, fun _ hi _ ↦ ⟨IsometryEquiv.refl _, fun x hx ↦
    ⟨x, subset_convexHull ℝ B (ha (hi hx)), by change dist x x ≤ ε; simpa using hε.le⟩⟩⟩
  simpa only [encard_coe_eq_coe_finsetCard, hF] using encard_le_encard hs

/-- At criticality the center of the model and the squared first radius
belong to the coefficient field. The physical seeds may vary with the transcript. -/
theorem Cover.first_of_transcripts {ι : Type*} [Finite ι] {K : IntermediateField ℚ ℂ}
    {S : ι → Set ℂ} {i : ι} (h : Cover K S) (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K)
    (had : Admissible m n) (hc : IsCompact (S i)) (ht : Transcripts m n (S i))
    (hs : S i ⊆ closedBall p (firstRadius m n)) :
    p ∈ K ∧ (firstRadius m n : ℂ) ^ 2 ∈ K := by
  refine h.disk hconj hc (zero_lt_one.trans (one_lt_firstRadius had)) hs ⟨⟨p, hs⟩, ?_⟩
  rintro t ⟨q, hq⟩
  exact ht.first_le had hq

end TDCSG.CriticalRadius.RestrictedCycle

end
