/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DirectionClass
public import TDCSG.CriticalRadius.SegmentTrap
import TDCSG.CriticalRadius.SegmentDecomposition

/-!
# Labelled segments in one direction class

Each orbit closure splits into singletons and minimal strict sets supported
on segments. Uniqueness gives a common frame label on all the pieces.
Closedness of each label fibre on a finite cover by orbit closures gives
uniform local constancy on their union.
-/

public section

open Metric Polynomial Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r h : ℝ} {K : Set ℂ} {p V : ℂ} {f : ℂ → ℂ}

private theorem exists_parallel_segments_biUnion {ι : Type} {S : Set ι} {A : ι → Set ℂ}
    (hS : S.Finite)
    (h : ∀ i ∈ S, ∃ T : Finset (ℂ × ℂ), A i = (⋃ e ∈ T, segment ℝ e.1 e.2) ∧
      ∀ e ∈ T, ((e.2 - e.1) / (f e.1 * V)).im = 0) :
    ∃ T : Finset (ℂ × ℂ), (⋃ i ∈ S, A i) = (⋃ e ∈ T, segment ℝ e.1 e.2) ∧
      ∀ e ∈ T, ((e.2 - e.1) / (f e.1 * V)).im = 0 := by
  classical
  choose! T he hpar using h
  refine ⟨hS.toFinset.biUnion T, ?_, ?_⟩
  · ext z
    simp only [mem_iUnion, Finset.mem_biUnion, Finite.mem_toFinset]
    constructor
    · rintro ⟨i, hi, hz⟩
      obtain ⟨e, he', hz'⟩ := mem_iUnion₂.mp ((he i hi).subset hz)
      exact ⟨e, ⟨i, hi, he'⟩, hz'⟩
    · rintro ⟨e, ⟨i, hi, he'⟩, hz⟩
      exact ⟨i, hi, (he i hi).symm.subset (mem_iUnion₂.mpr ⟨e, he', hz⟩)⟩
  · intro e he'
    obtain ⟨i, hi, hi'⟩ := Finset.mem_biUnion.mp he'
    exact hpar i (hS.mem_toFinset.mp hi) e hi'

private theorem exists_parallel_segments_closure_orbit (hp : (orbit n n r r p).Infinite)
    (hb : ¬ HasSmallFrameBasis n r p)
    (hdir : ∀ x ∈ closure (orbit n n r r p), HasShiftDirection n r x (f x * V)) :
    ∃ T : Finset (ℂ × ℂ), closure (orbit n n r r p) = (⋃ e ∈ T, segment ℝ e.1 e.2) ∧
      ∀ e ∈ T, ((e.2 - e.1) / (f e.1 * V)).im = 0 := by
  classical
  obtain ⟨S, hS, hs⟩ := exists_minimalStrictSet_decomposition_of_not_hasSmallFrameBasis hp hb
  rw [hS]
  refine exists_parallel_segments_biUnion (A := id) S.finite_toSet fun L hL ↦ ?_
  rcases hs L hL with h | ⟨h, hline⟩
  · refine ⟨h.finite.toFinset.image fun x ↦ (x, x), ?_, ?_⟩
    · ext z
      simp [segment_same]
    · intro e he
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
      simp
  have hsub : L ⊆ closure (orbit n n r r p) :=
    fun _ hx ↦ hS.symm.subset (mem_iUnion₂.mpr ⟨L, hL, hx⟩)
  obtain ⟨T, hT⟩ := h.exists_segmentUnion_of_coveredByLines hline
  refine ⟨T, hT, fun e he ↦ ?_⟩
  have hseg : segment ℝ e.1 e.2 ⊆ L :=
    fun _ hx ↦ hT.symm.subset (mem_iUnion₂.mpr ⟨e, he, hx⟩)
  exact h.im_div_eq_zero_of_segment hline
    (hdir _ (hsub (hseg (left_mem_segment ℝ _ _)))) hseg

private theorem uniform_of_closed_fibres (hK : IsCompact K) (T : Finset ℂ)
    (hT : ∀ x ∈ K, f x ∈ T) (hclosed : ∀ α, IsClosed (K ∩ {x | f x = α})) :
    ∃ ε > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < ε → f x = f y := by
  classical
  let W (α : ℂ) := (⋃ β ∈ T.erase α, K ∩ {x | f x = β})ᶜ
  have hopen (α : ℂ) : IsOpen (W α) :=
    (isClosed_biUnion_finset fun β _ ↦ hclosed β).isOpen_compl
  have hcover : K ⊆ ⋃ α, W α := by
    intro x _
    refine mem_iUnion.mpr ⟨f x, fun h ↦ ?_⟩
    obtain ⟨β, hβ, -, he⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_erase.mp hβ).1 (Eq.symm he)
  have hlabel {x α : ℂ} (hx : x ∈ K) (hw : x ∈ W α) : f x = α := by
    by_contra hne
    exact hw (mem_iUnion₂.mpr ⟨f x, Finset.mem_erase.mpr ⟨hne, hT x hx⟩, hx, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric hK hopen hcover
  refine ⟨ε, hε, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨α, hα⟩ := hball y hy
  exact (hlabel hx (hα hxy)).trans (hlabel hy (hα (mem_ball_self hε))).symm

/-- At a transcendental critical radius, a set in one direction class which
contains each of its orbit closures and is covered by finitely many of them
is a union of labelled segments. -/
theorem exists_isLabelledSegmentUnion (htr : Transcendental ℚ (criticalRadius n))
    (hK : K ⊆ directionClass n V h)
    (hfin : ∃ F : Set ℂ, F.Finite ∧ F ⊆ K ∧
      K = ⋃ x ∈ F, closure (orbit n n (criticalRadius n) (criticalRadius n) x))
    (hinv : ∀ x ∈ K, closure (orbit n n (criticalRadius n) (criticalRadius n) x) ⊆ K) :
    ∃ f, IsLabelledSegmentUnion n (criticalRadius n) K f V := by
  classical
  have hlabel : ∀ x ∈ K, ∃ α, InDirectionClass n V h x α := fun _ hx ↦ hK hx
  choose! f hf using hlabel
  obtain ⟨F, hF, hsub, he⟩ := hfin
  refine ⟨f, ?_, ?_, fun x hx ↦ (hf x hx).pow, ?_⟩
  · rw [he]
    refine exists_parallel_segments_biUnion hF fun x hx ↦ ?_
    have hxl := hf x (hsub hx)
    exact exists_parallel_segments_closure_orbit hxl.infinite hxl.dir.not_hasSmallFrameBasis
      (fun y hy ↦ (hf y (hinv x (hsub hx) hy)).dir)
  · have hclosed : IsClosed K := by
      rw [he]
      exact hF.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hc : IsCompact K :=
      (isCompact_setOf_infinite_orbit n (criticalRadius n)).of_isClosed_subset
        hclosed (fun x hx ↦ (hf x hx).infinite)
    refine uniform_of_closed_fibres hc (nthRootsFinset n 1) (fun x hx ↦ ?_) fun α ↦ ?_
    · exact (mem_nthRootsFinset (Nat.pos_of_ne_zero (hf x hx).order_ne_zero) _).mpr (hf x hx).pow
    have heq : K ∩ {x | f x = α} = K ∩ {x | InDirectionClass n V h x α} := by
      ext x
      exact ⟨fun ⟨hx, he'⟩ ↦ ⟨hx, (show f x = α from he') ▸ hf x hx⟩,
        fun ⟨hx, hx'⟩ ↦ ⟨hx, (hf x hx).unique htr hx'⟩⟩
    rw [heq, he, iUnion₂_inter]
    exact hF.isClosed_biUnion fun x hx ↦ isClosed_closure_orbit_inter_inDirectionClass htr
      (fun y hy ↦ (hf y (hinv x (hsub hx) hy)).dir.not_hasSmallFrameBasis) (hK (hsub hx)) α
  · intro x hx β y hy
    have hyK := hinv x hx (subset_closure (frameEndpoints_subset_orbit (hf x hx).order_ne_zero hy))
    exact ⟨hyK, (hf y hyK).unique htr ((hf x hx).transport hy)⟩

end TDCSG.CriticalRadius

end
