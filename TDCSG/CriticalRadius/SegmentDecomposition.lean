/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ShiftLines
import TDCSG.Family.FrameReturnTube

/-!
# Decomposition of orbit closures covered by lines

An infinite strict orbit dense in a set covered by finitely many lines must
meet every minimal strict subset. Indeed, such a subset contains a segment,
and the segment contains a relatively open part of the ambient set. Thus the
strict orbit closure is itself minimal. Splitting the full orbit at boundary
contacts gives finitely many such closures and finitely many singletons.
-/

public section

open Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {x : ℂ}

/-- The closure of an infinite strict orbit covered by finitely many lines is
a minimal strict set. -/
theorem isMinimalStrictSet_closure_strictOrbit_of_coveredByLines
    (hx : (strictOrbit n r x).Infinite) (hline : CoveredByLines (closure (strictOrbit n r x))) :
    IsMinimalStrictSet n r (closure (strictOrbit n r x)) := by
  have hfull := hx.mono (strictOrbit_subset_orbit n r x)
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit hfull⟩
  have hcompact := isCompact_setOf_infinite_orbit n r
  have hinf : closure (strictOrbit n r x) ⊆ {y | (orbit n n r r y).Infinite} := by
    refine closure_minimal ?_ hcompact.isClosed
    intro y hy
    change (orbit n n r r y).Infinite
    rwa [orbit_eq_of_mem (strictOrbit_subset_orbit n r x hy)]
  have hinv : ∀ y ∈ closure (strictOrbit n r x), strictOrbit n r y ⊆ closure (strictOrbit n r x) :=
    fun _ hy ↦ strictOrbit_subset_of_mem_closure hn
      (fun _ hz ↦ (strictOrbit_eq_of_mem hz).subset) hy
  obtain ⟨K, hsub, hK⟩ := exists_minimalStrictSet_subset
    (hcompact.of_isClosed_subset isClosed_closure hinf) (fun _ hy ↦ hinf hy) hinv
    ⟨x, subset_closure (mem_strictOrbit_self _ _ _), hx⟩
  have hcover : CoveredByLines K := by
    obtain ⟨T, hT⟩ := hline
    exact ⟨T, fun y hy ↦ hT y (hsub hy)⟩
  obtain ⟨p, q, hpq, hseg⟩ := hK.exists_segment_of_coveredByLines hcover
  obtain ⟨U, hU, hne, hpatch⟩ := hline.exists_segment_patch hpq (hseg.trans hsub)
  obtain ⟨y, hy, hyU⟩ := closure_nonempty_iff.mp (hne.mono hU.closure_inter)
  have hyK := hseg (hpatch ⟨subset_closure hy, hyU⟩)
  have hxK := hK.invariant y hyK (mem_strictOrbit_comm.mp hy)
  rwa [hK.dense x hxK hx]

private theorem exists_finite_strictOrbit_cover (hn : n ≠ 0) (r : ℝ) (x : ℂ) :
    ∃ S : Finset ℂ, (↑S : Set ℂ) ⊆ orbit n n r r x ∧
      orbit n n r r x = ⋃ y ∈ S, strictOrbit n r y := by
  classical
  by_cases h : Disjoint (orbit n n r r x) (diskBoundary r)
  · exact ⟨{x}, by simpa using mem_orbit_self n n r r x,
      by simpa using (strictOrbit_eq_orbit_of_disjoint_diskBoundary hn h).symm⟩
  obtain ⟨z, hz, hzb⟩ := not_disjoint_iff.mp h
  rw [← orbit_eq_of_mem hz]
  have hfin := finite_orbit_inter_diskBoundary_unconditional n r z
  exact ⟨hfin.toFinset, by simp,
    by simpa using orbit_eq_iUnion_strictOrbit hn hzb⟩

/-- A new point of the full orbit closure must come from an infinite strict
orbit. In the absence of independent small shifts its strict component is
minimal. -/
theorem exists_minimalStrictSet_of_mem_closure_orbit_of_notMem_orbit {y : ℂ}
    (hx : (orbit n n r r x).Infinite) (hb : ¬ HasSmallFrameBasis n r x)
    (hy : y ∈ closure (orbit n n r r x)) (hny : y ∉ orbit n n r r x) :
    ∃ K ⊆ closure (orbit n n r r x), IsMinimalStrictSet n r K ∧ y ∈ K := by
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨S, hS, he⟩ := exists_finite_strictOrbit_cover hn r x
  rw [he, S.closure_biUnion] at hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
  have hsub := (strictOrbit_subset_orbit n r z).trans (orbit_eq_of_mem (hS hz)).subset
  have hi : (strictOrbit n r z).Infinite := fun hf ↦
    hny (hsub (hf.isClosed.closure_eq.subset hyz))
  obtain ⟨L, hL⟩ := coveredByLines_closure_orbit_of_not_hasSmallFrameBasis hx hb
  exact ⟨_, closure_mono hsub, isMinimalStrictSet_closure_strictOrbit_of_coveredByLines hi
    ⟨L, fun w hw ↦ hL w (closure_mono hsub hw)⟩, hyz⟩

/-- Without independent small shifts the full orbit closure is a finite union
of singletons and minimal strict sets covered by finitely many lines. -/
theorem exists_minimalStrictSet_decomposition_of_not_hasSmallFrameBasis
    (hx : (orbit n n r r x).Infinite) (hb : ¬ HasSmallFrameBasis n r x) :
    ∃ T : Finset (Set ℂ), closure (orbit n n r r x) = (⋃ K ∈ T, K) ∧
      ∀ K ∈ T, K.Subsingleton ∨ IsMinimalStrictSet n r K ∧ CoveredByLines K := by
  classical
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨L, hL⟩ := coveredByLines_closure_orbit_of_not_hasSmallFrameBasis hx hb
  obtain ⟨S, hS, he⟩ := exists_finite_strictOrbit_cover hn r x
  have hpiece (y : ℂ) (hy : y ∈ S) : ∃ P : Finset (Set ℂ),
      closure (strictOrbit n r y) = (⋃ K ∈ P, K) ∧
      ∀ K ∈ P, K.Subsingleton ∨ IsMinimalStrictSet n r K ∧ CoveredByLines K := by
    rcases (strictOrbit n r y).finite_or_infinite with hf | hi
    · refine ⟨hf.toFinset.image (fun z ↦ {z}), ?_, ?_⟩
      · ext z
        simp [hf.isClosed.closure_eq]
      · intro K hK
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hK
        exact .inl subsingleton_singleton
    have hline : CoveredByLines (closure (strictOrbit n r y)) := by
      have hsub := (strictOrbit_subset_orbit n r y).trans (orbit_eq_of_mem (hS hy)).subset
      exact ⟨L, fun z hz ↦ hL z (closure_mono hsub hz)⟩
    refine ⟨{closure (strictOrbit n r y)}, by simp, ?_⟩
    intro K hK
    obtain rfl := Finset.mem_singleton.mp hK
    exact .inr ⟨isMinimalStrictSet_closure_strictOrbit_of_coveredByLines hi hline, hline⟩
  choose! P hP hclass using hpiece
  refine ⟨S.biUnion P, ?_, ?_⟩
  · rw [he, S.closure_biUnion]
    ext z
    simp only [mem_iUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, hy, hz⟩
      obtain ⟨K, hK, hzK⟩ := mem_iUnion₂.mp ((hP y hy).subset hz)
      exact ⟨K, ⟨y, hy, hK⟩, hzK⟩
    · rintro ⟨K, ⟨y, hy, hK⟩, hz⟩
      exact ⟨y, hy, (hP y hy).symm.subset (mem_iUnion₂.mpr ⟨K, hK, hz⟩)⟩
  · intro K hK
    obtain ⟨y, hy, hyK⟩ := Finset.mem_biUnion.mp hK
    exact hclass y hy K hyK

end TDCSG.CriticalRadius

end
