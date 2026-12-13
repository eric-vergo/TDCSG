/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalGerm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences

/-!
# Uniform returns in one-sided interval components

If a germ component has the same slice closures as an infinite component avoiding the window
endpoints, finitely many displacements suffice to return any of its vertices to an open patch
of a slice closure. A bound on additive values in that patch then bounds the whole component.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter Metric Relation Set
open scoped Topology

variable {ι κ : Type*} (G : IntervalSystem ι κ)

private theorem eventually_move_germActive {t : ℝ} {v : ι × ℝ} {direction : Bool}
    (hv : G.GermActive direction t v) (positive : Bool) :
    ∀ᶠ s in germFilter direction, G.GermActive positive t (move s v) := by
  let l := G.lo v.1 + t
  let u := G.hi v.1 - t
  have hstrict : ∀ᶠ s in germFilter direction, l < v.2 + s ∧ v.2 + s < u := by
    cases direction
    · change l < v.2 ∧ v.2 ≤ u at hv
      filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hv.1)] with s hs
      exact ⟨by linarith only [hs.1], by linarith only [hv.2, hs.2]⟩
    · change l ≤ v.2 ∧ v.2 < u at hv
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hv.2)] with s hs
      exact ⟨by linarith only [hv.1, hs.1], by linarith only [hs.2]⟩
  apply hstrict.mono
  intro s hs
  cases positive
  · exact ⟨hs.1, hs.2.le⟩
  · exact ⟨hs.1.le, hs.2⟩

/-- A finite path in one germ survives in either germ after a sufficiently small
translation in its original direction. -/
theorem Reach.eventually_move_between_germs {G : IntervalSystem ι κ} {t : ℝ} {u v : ι × ℝ}
    {direction : Bool} (h : G.Reach (G.germEdges direction t) u v) (positive : Bool) :
    ∀ᶠ s in germFilter direction,
      G.Reach (G.germEdges positive t) (IntervalSystem.move s u) (IntervalSystem.move s v) := by
  induction h with
  | refl => exact Eventually.of_forall fun _ ↦ ReflTransGen.refl
  | tail _ hstep ih =>
    filter_upwards [ih, G.eventually_move_germActive hstep.mem_of_edgesOn.1 positive,
      G.eventually_move_germActive hstep.mem_of_edgesOn.2 positive] with s hreach hleft hright
    have hmove := hstep.move (s := s) (F := univ) fun _ _ ↦ mem_univ _
    exact ReflTransGen.tail hreach (hmove.to_edgesOn hleft hright)

private theorem frequently_mem_translate_of_subset_closure {S T : Set ℝ} (hsub : S ⊆ closure T)
    {y : ℝ} {direction : Bool} (hf : ∃ᶠ s in germFilter direction, y + s ∈ S) :
    ∃ᶠ s in germFilter direction, y + s ∈ T := by
  by_contra! hfail
  have hlocal : ∃ U : Set ℝ, IsOpen U ∧ U ∈ germFilter direction ∧ ∀ s ∈ U, y + s ∉ T := by
    cases direction
    · obtain ⟨δ, hδ, htest⟩ := (nhdsLT_basis (0 : ℝ)).eventually_iff.mp hfail
      exact ⟨Ioo δ 0, isOpen_Ioo, Ioo_mem_nhdsLT hδ, fun _ hs ↦ htest hs⟩
    · obtain ⟨δ, hδ, htest⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hfail
      exact ⟨Ioo 0 δ, isOpen_Ioo, Ioo_mem_nhdsGT hδ, fun _ hs ↦ htest hs⟩
  obtain ⟨U, hUo, hU, htest⟩ := hlocal
  obtain ⟨s, hs, hsU⟩ := (hf.and_eventually hU).exists
  have hopen : IsOpen ((fun z : ℝ ↦ z - y) ⁻¹' U) :=
    hUo.preimage (continuous_id.sub continuous_const)
  have hyU : y + s ∈ (fun z : ℝ ↦ z - y) ⁻¹' U := by
    change y + s - y ∈ U
    rw [show y + s - y = s by ring]
    exact hsU
  obtain ⟨z, hz, hzT⟩ := mem_closure_iff_nhds.mp (hsub hs) _ (hopen.mem_nhds hyU)
  exact htest (z - y) hz (by rwa [show y + (z - y) = z by ring])

private theorem exists_mem_Ioo_of_subset_closure {S : Set ℝ} {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ closure S) : ∃ z ∈ Ioo a b, z ∈ S := by
  obtain ⟨x, hx⟩ := exists_between hab
  exact mem_closure_iff_nhds.mp (hsub hx) _ (isOpen_Ioo.mem_nhds hx)

private theorem eventually_add_mem_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) (direction : Bool) :
    ∀ᶠ s in germFilter direction, x + s ∈ Ioo a b := by
  have hfilter : germFilter direction ≤ 𝓝 (0 : ℝ) := by
    cases direction <;> exact nhdsWithin_le_nhds
  have hcont : Continuous (fun s : ℝ ↦ x + s) := continuous_const.add continuous_id
  have htendsto : Tendsto (fun s : ℝ ↦ x + s) (germFilter direction) (𝓝 x) := by
    simpa only [add_zero] using hcont.continuousAt.tendsto.mono_left hfilter
  exact htendsto.eventually (isOpen_Ioo.mem_nhds hx)

/-- If the slice closures of a germ component agree with those of an infinite component
whose vertices avoid the window endpoints, finitely many displacements suffice to reach a
specified open patch of a slice of that germ component from every one of its vertices. -/
theorem exists_finset_germ_return_displacements [Finite ι] [Finite κ] {t : ℝ} {u v : ι × ℝ}
    {positive : Bool} (hinf : (G.comp (G.edges t) u).Infinite)
    (hstrict : ∀ w ∈ G.comp (G.edges t) u, G.lo w.1 + t < w.2 ∧ w.2 < G.hi w.1 - t)
    (hcl : ∀ j, closure (G.componentSliceOf (G.germEdges positive t) v j) =
      closure (G.componentSlice t u j)) {i : ι} {a b : ℝ} (hab : a < b)
    (hpatch : Ioo a b ⊆ closure (G.componentSlice t u i)) :
    ∃ D : Finset ℝ, ∀ w ∈ G.comp (G.germEdges positive t) v,
      ∃ d ∈ D, w.2 + d ∈ Ioo a b ∧ G.Reach (G.germEdges positive t) w (i, w.2 + d) := by
  classical
  let E := G.germEdges positive t
  let C (j : ι) := G.componentSliceOf E v j
  let S (j : ι) := G.componentSlice t u j
  let Returns (j : ι) (z d : ℝ) := z + d ∈ Ioo a b ∧ G.Reach E (j, z) (i, z + d)
  obtain ⟨z₀, hz₀, hz₀C⟩ := exists_mem_Ioo_of_subset_closure hab
    (show Ioo a b ⊆ closure (C i) from (hcl i).symm ▸ hpatch)
  have hside (j : ι) (y : ℝ) (direction : Bool) : ∃ d, ∀ᶠ s in germFilter direction,
      y + s ∈ C j → Returns j (y + s) d := by
    by_cases hf : ∃ᶠ s in germFilter direction, y + s ∈ C j
    · have hf' : ∃ᶠ s in germFilter direction, move s (j, y) ∈ G.comp (G.edges t) u :=
        frequently_mem_translate_of_subset_closure
          (show C j ⊆ closure (S j) from (hcl j) ▸ subset_closure) hf
      have heq := G.closure_germ_component_slice_eq_of_frequently_move_mem_component
        hinf hstrict hf' i
      obtain ⟨z, hz, hzmem⟩ := exists_mem_Ioo_of_subset_closure hab (heq.symm ▸ hpatch)
      have hzreach : G.Reach (G.germEdges direction t) (j, y) (i, z) := hzmem
      refine ⟨z - y, ?_⟩
      filter_upwards [hzreach.eventually_move_between_germs positive,
        eventually_add_mem_Ioo hz direction] with s hreach hzs _
      change (y + s) + (z - y) ∈ Ioo a b ∧ G.Reach E (j, y + s) (i, (y + s) + (z - y))
      rw [show y + s + (z - y) = z + s by ring]
      exact ⟨hzs, hreach⟩
    · exact ⟨0, (not_frequently.mp hf).mono fun _ hn hy ↦ (hn hy).elim⟩
  have hlocal (j : ι) (y : ℝ) : ∃ l < y, ∃ r > y, ∃ D : Finset ℝ,
      ∀ z ∈ Ioo l r, z ∈ C j → ∃ d ∈ D, Returns j z d := by
    obtain ⟨dL, hleft⟩ := hside j y false
    obtain ⟨dR, hright⟩ := hside j y true
    obtain ⟨l, hl, hL⟩ := (nhdsLT_basis (0 : ℝ)).eventually_iff.mp hleft
    obtain ⟨r, hr, hR⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hright
    refine ⟨y + l, by linarith only [hl], y + r, by linarith only [hr], {dL, dR, z₀ - y},
      fun z hz hC ↦ ?_⟩
    have hshift : y + (z - y) = z := by ring
    rcases lt_trichotomy z y with hzy | rfl | hyz
    · refine ⟨dL, by simp, ?_⟩
      simpa only [hshift] using
        hL (x := z - y) ⟨by linarith only [hz.1], sub_neg.mpr hzy⟩ (hshift.symm ▸ hC)
    · refine ⟨z₀ - z, by simp, ?_⟩
      change z + (z₀ - z) ∈ Ioo a b ∧ G.Reach E (j, z) (i, z + (z₀ - z))
      rw [show z + (z₀ - z) = z₀ by ring]
      exact ⟨hz₀, Reach.trans (Reach.symm hC) hz₀C⟩
    · refine ⟨dR, by simp, ?_⟩
      simpa only [hshift] using
        hR (x := z - y) ⟨sub_pos.mpr hyz, by linarith only [hz.2]⟩ (hshift.symm ▸ hC)
  have hfinite (j : ι) : ∃ D : Finset ℝ, ∀ z ∈ C j, ∃ d ∈ D, Returns j z d := by
    have hsub : S j ⊆ Icc (G.lo j + t) (G.hi j - t) := fun z hz ↦
      ⟨(hstrict (j, z) hz).1.le, (hstrict (j, z) hz).2.le⟩
    have hc : IsCompact (closure (C j)) := by
      rw [hcl j]
      exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
    choose l hl r hr D hD using hlocal j
    obtain ⟨W, hW⟩ := hc.elim_finite_subcover (fun y ↦ Ioo (l y) (r y))
      (fun _ ↦ isOpen_Ioo) fun y _ ↦ mem_iUnion.mpr ⟨y, hl y, hr y⟩
    refine ⟨W.biUnion D, fun z hz ↦ ?_⟩
    obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.mp (hW (subset_closure hz))
    obtain ⟨d, hd, hret⟩ := hD y z hyz hz
    exact ⟨d, Finset.mem_biUnion.mpr ⟨y, hy, hd⟩, hret⟩
  choose D hD using hfinite
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.biUnion D, fun w hw ↦ ?_⟩
  obtain ⟨d, hd, hret⟩ := hD w.1 w.2 hw
  exact ⟨d, Finset.mem_biUnion.mpr ⟨w.1, Finset.mem_univ _, hd⟩, hret⟩

/-- An upper bound for additive values of visits to an open patch bounds every visit in a
germ component with the same slice closures as an infinite component avoiding endpoints. -/
theorem exists_upper_bound_of_germ_return_patch [Finite ι] [Finite κ] {t : ℝ} {u v : ι × ℝ}
    {positive : Bool} (hinf : (G.comp (G.edges t) u).Infinite)
    (hstrict : ∀ w ∈ G.comp (G.edges t) u, G.lo w.1 + t < w.2 ∧ w.2 < G.hi w.1 - t)
    (hcl : ∀ j, closure (G.componentSliceOf (G.germEdges positive t) v j) =
      closure (G.componentSlice t u j)) {i : ι} {a b M : ℝ} (hab : a < b)
    (hpatch : Ioo a b ⊆ closure (G.componentSlice t u i)) (h : ℝ →+ ℝ)
    (hupper : ∀ z ∈ Ioo a b, (i, z) ∈ G.comp (G.germEdges positive t) v → h z ≤ M) :
    ∃ M', ∀ w ∈ G.comp (G.germEdges positive t) v, h w.2 ≤ M' := by
  obtain ⟨D, hD⟩ := G.exists_finset_germ_return_displacements hinf hstrict hcl hab hpatch
  obtain ⟨N, hN⟩ := (D.finite_toSet.image (fun d ↦ M - h d)).bddAbove
  refine ⟨N, fun w hw ↦ ?_⟩
  obtain ⟨d, hd, hwd, hreach⟩ := hD w hw
  have hb := hupper (w.2 + d) hwd (Reach.trans hw hreach)
  rw [map_add] at hb
  exact (le_sub_iff_add_le.mpr hb).trans (hN ⟨d, hd, rfl⟩)

/-- A bounded additive value on an infinite germ with the same slice closures as a component
avoiding all endpoints attains a maximum at the root of a germ with those same closures. The
value can include a constant depending on the label. -/
theorem exists_maximizing_germ_of_bddAbove [Finite ι] [Finite κ] {t : ℝ} {u v : ι × ℝ}
    {positive : Bool} (hinf : (G.comp (G.edges t) u).Infinite)
    (hstrict : ∀ w ∈ G.comp (G.edges t) u, G.lo w.1 + t < w.2 ∧ w.2 < G.hi w.1 - t)
    (hvinf : (G.comp (G.germEdges positive t) v).Infinite)
    (hcl : ∀ j, closure (G.componentSliceOf (G.germEdges positive t) v j) =
      closure (G.componentSlice t u j)) (h : ℝ →+ ℝ) (c : ι → ℝ)
    (hbound : BddAbove ((fun w : ι × ℝ ↦ h w.2 + c w.1) '' G.comp (G.germEdges positive t) v)) :
    ∃ w : ι × ℝ, ∃ direction : Bool,
      (G.comp (G.germEdges direction t) w).Infinite ∧
      (∀ j, closure (G.componentSliceOf (G.germEdges direction t) w j) =
        closure (G.componentSlice t u j)) ∧
      ∀ z ∈ G.comp (G.germEdges direction t) w, h z.2 + c z.1 ≤ h w.2 + c w.1 := by
  classical
  let E := G.germEdges positive t
  let C := G.comp E v
  let f (w : ι × ℝ) := h w.2 + c w.1
  let M := sSup (f '' C)
  have hle (w : ι × ℝ) (hw : w ∈ C) : f w ≤ M := le_csSup hbound (mem_image_of_mem f hw)
  by_cases hmax : ∃ w ∈ C, f w = M
  · obtain ⟨w, hw, hM⟩ := hmax
    have heq : G.comp E w = C := comp_eq_of_mem hw
    refine ⟨w, positive, heq.symm ▸ hvinf, fun j ↦ ?_, fun z hz ↦ ?_⟩
    · have hs : G.componentSliceOf E w j = G.componentSliceOf E v j := by
        ext y
        exact iff_of_eq (congrArg ((j, y) ∈ ·) heq)
      rw [hs, hcl j]
    · exact (hle z (heq ▸ hz)).trans_eq hM.symm
  have hsample (n : ℕ) : ∃ w ∈ C, M - 1 / ((n : ℝ) + 1) < f w := by
    have hne : (f '' C).Nonempty := ⟨f v, mem_image_of_mem f mem_comp_self⟩
    obtain ⟨a, ⟨w, hw, rfl⟩, ha⟩ := exists_lt_of_lt_csSup hne
      (sub_lt_self M (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨w, hw, ha⟩
  choose w hw hval using hsample
  have hvalLim : Tendsto (fun n ↦ f (w n)) atTop (𝓝 M) := by
    have hlim : Tendsto (fun n : ℕ ↦ M - 1 / ((n : ℝ) + 1)) atTop (𝓝 M) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
      (fun n ↦ (hval n).le) (fun n ↦ hle (w n) (hw n))
  obtain ⟨j, hj⟩ : ∃ j, ∃ᶠ n : ℕ in atTop, (w n).1 = j := by
    by_contra! hfail
    obtain ⟨n, hn⟩ := (eventually_all.2 hfail).exists
    exact hn (w n).1 rfl
  obtain ⟨α, hα, hlabel⟩ := exists_seq_forall_of_frequently hj
  have hloc (n : ℕ) : (w (α n)).2 ∈ Icc (G.lo j + t) (G.hi j - t) := by
    have heq : w (α n) = (j, (w (α n)).2) := Prod.ext (hlabel n) rfl
    have hmem : (w (α n)).2 ∈ G.componentSliceOf E v j := heq ▸ hw (α n)
    have hclosed : closure (G.componentSlice t u j) ⊆ Icc (G.lo j + t) (G.hi j - t) :=
      closure_minimal (fun y hy ↦ ⟨(hstrict (j, y) hy).1.le, (hstrict (j, y) hy).2.le⟩)
        isClosed_Icc
    exact hclosed ((hcl j) ▸ subset_closure hmem)
  obtain ⟨y, _, β, hβ, hy⟩ := IsCompact.tendsto_subseq isCompact_Icc hloc
  let k (n : ℕ) := α (β n)
  let s (n : ℕ) := (w (k n)).2 - y
  have hlim : Tendsto (fun n ↦ f (w (k n))) atTop (𝓝 M) :=
    hvalLim.comp (hα.comp hβ.tendsto_atTop)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, k, Function.comp_apply, sub_self] using hy.sub (tendsto_const_nhds (x := y))
  have hroot (n : ℕ) (hn : s n = 0) : w (k n) = (j, y) :=
    Prod.ext (hlabel (β n)) (sub_eq_zero.mp hn)
  have hnz : ∀ᶠ n in atTop, s n ≠ 0 := by
    by_cases hyC : (j, y) ∈ C
    · have hylt := (hle (j, y) hyC).lt_of_ne fun he ↦ hmax ⟨(j, y), hyC, he⟩
      exact (hlim.eventually (eventually_gt_nhds hylt)).mono fun n hn hzero ↦
        hn.ne' (congrArg f (hroot n hzero))
    · exact Eventually.of_forall fun n hn ↦ hyC (hroot n hn ▸ hw (k n))
  obtain ⟨direction, hsign⟩ : ∃ direction : Bool, ∃ᶠ n in atTop,
      s n ∈ (if direction then Ioi 0 else Iio 0) := by
    by_cases hpos : ∃ᶠ n in atTop, 0 < s n
    · exact ⟨true, hpos⟩
    · exact ⟨false, ((not_frequently.mp hpos).and hnz).frequently.mono fun _ hn ↦
        (le_of_not_gt hn.1).lt_of_ne hn.2⟩
  obtain ⟨γ, hγ, hside⟩ := exists_seq_forall_of_frequently hsign
  let σ (n : ℕ) := s (γ n)
  have hσ₀ : Tendsto σ atTop (𝓝 0) := hs.comp hγ
  have hσ : Tendsto σ atTop (germFilter direction) := by
    cases direction
    · exact tendsto_inf.2 ⟨hσ₀, tendsto_principal.2 (Eventually.of_forall hside)⟩
    · exact tendsto_inf.2 ⟨hσ₀, tendsto_principal.2 (Eventually.of_forall hside)⟩
  have heval (n : ℕ) : move (σ n) (j, y) = w (k (γ n)) := by
    refine Prod.ext (hlabel (β (γ n))).symm ?_
    change y + ((w (k (γ n))).2 - y) = (w (k (γ n))).2
    ring
  have hfC : ∃ᶠ s in germFilter direction, y + s ∈ G.componentSliceOf E v j :=
    hσ.frequently (Frequently.of_forall fun n ↦ show move (σ n) (j, y) ∈ C from
      (heval n).symm ▸ hw (k (γ n)))
  have hf : ∃ᶠ s in germFilter direction, move s (j, y) ∈ G.comp (G.edges t) u :=
    frequently_mem_translate_of_subset_closure ((hcl j) ▸ subset_closure) hfC
  refine ⟨(j, y), direction, G.germ_comp_infinite_of_frequently_move_mem_component hinf hf,
    G.closure_germ_component_slice_eq_of_frequently_move_mem_component hinf hstrict hf,
    fun z hz ↦ ?_⟩
  have hpath : G.Reach (G.germEdges direction t) (j, y) z := hz
  have hgain : ∀ᶠ n in atTop, f (w (k (γ n))) + (f z - f (j, y)) ≤ M := by
    filter_upwards [hσ.eventually (hpath.eventually_move_between_germs positive)] with n hn
    have hreach : G.Reach E (w (k (γ n))) (move (σ n) z) := heval n ▸ hn
    have hm := hle (move (σ n) z) (Reach.trans (hw (k (γ n))) hreach)
    rw [← heval n]
    simp only [f, move, map_add] at hm ⊢
    linarith only [hm]
  have hlimit := (hlim.comp hγ).add_const (f z - f (j, y))
  have hfinal := le_of_tendsto hlimit hgain
  change f z ≤ f (j, y)
  linarith only [hfinal]

end TDCSG.CriticalRadius.IntervalSystem
