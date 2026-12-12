/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TDCSG.ForMathlib.SmallSubgroup

/-!
# Reduction to a jointly dense transverse cover

A bounded infinite set with a finite coset cover and bounded transverse offsets admits
such a cover in which the physical and transverse coordinates are jointly dense, with the
physical offsets lying either in the complex plane or along a real line.
-/

@[expose] public section

namespace TDCSG.CriticalRadius

private theorem exists_linearEquiv_prod_of_surjective
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] (p : E →ₗ[ℝ] F) (hp : Function.Surjective p) :
    ∃ (m : ℕ) (e : E ≃ₗ[ℝ] F × (Fin m → ℝ)), ∀ x, (e x).1 = p x := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hs_apply (y : F) : p (s y) = y := LinearMap.congr_fun hs y
  let q : E →ₗ[ℝ] p.ker :=
    (LinearMap.id - s.comp p).codRestrict p.ker (fun x ↦ by simp [hs_apply])
  have hq (x : E) : (q x : E) = x - s (p x) := rfl
  let b := (Module.finBasis ℝ p.ker).equivFun
  let f := p.prod (b.toLinearMap.comp q)
  refine ⟨_, LinearEquiv.ofBijective f ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · intro x y hxy
    have hf : p x = p y := congrArg Prod.fst hxy
    have hk : q x = q y := b.injective (congrArg Prod.snd hxy)
    simpa only [hq, hf, sub_left_inj] using congrArg Subtype.val hk
  · rintro ⟨y, u⟩
    have hu : p (b.symm u : E) = 0 := (b.symm u).property
    have hy : p (s y + (b.symm u : E)) = y := by rw [map_add, hs_apply, hu, add_zero]
    refine ⟨s y + (b.symm u : E), Prod.ext hy ?_⟩
    change b (q (s y + (b.symm u : E))) = u
    apply b.symm.injective
    rw [b.symm_apply_apply]
    apply Subtype.ext
    rw [hq, hy, add_sub_cancel_left]

private theorem exists_bounded_inf_coset_cover
    {D H : AddSubgroup ℂ} {S : Set ℂ} (hSD : S ⊆ D) (hb : Bornology.IsBounded S)
    (A : Finset ℂ) {k : ℕ} (w : H →+ (Fin k → ℝ)) (B : ℝ)
    (hcoset : ∀ x ∈ S, ∃ b ∈ A, ∃ z : H, x = b + (z : ℂ) ∧ ‖w z‖ ≤ B) :
    ∃ (T : Finset ℂ) (R : ℝ), (∀ t ∈ T, t ∈ D) ∧
      ∀ x ∈ S, ∃ t ∈ T, ∃ z : ↥(H ⊓ D), x = t + (z : ℂ) ∧
        max ‖(z : ℂ)‖ ‖w (AddSubgroup.inclusion inf_le_left z)‖ ≤ R := by
  classical
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let U := A.filter fun b ↦ ∃ x ∈ S, ∃ z : H, x = b + (z : ℂ) ∧ ‖w z‖ ≤ B
  have hrep (b : U) : ∃ x ∈ S, ∃ z : H, x = (b : ℂ) + (z : ℂ) ∧ ‖w z‖ ≤ B :=
    (Finset.mem_filter.mp b.property).2
  choose x hx z hz hw using hrep
  refine ⟨Finset.univ.image x, max (R + R) (B + B), ?_, ?_⟩
  · intro t ht
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
    exact hSD (hx b)
  · intro y hy
    obtain ⟨b, hb, u, hu, hwu⟩ := hcoset y hy
    let b₀ : U := ⟨b, Finset.mem_filter.mpr ⟨hb, y, hy, u, hu, hwu⟩⟩
    have he : ((u - z b₀ : H) : ℂ) = y - x b₀ := by
      rw [hu, hz b₀, AddSubgroup.coe_sub]
      exact (add_sub_add_left_eq_sub _ _ _).symm
    have haD : ((u - z b₀ : H) : ℂ) ∈ D := he.symm ▸ D.sub_mem (hSD hy) (hSD (hx b₀))
    let a : ↥(H ⊓ D) :=
      ⟨((u - z b₀ : H) : ℂ), (u - z b₀).property, haD⟩
    refine ⟨x b₀, Finset.mem_image_of_mem x (Finset.mem_univ b₀), a, ?_, ?_⟩
    · change y = x b₀ + ((u - z b₀ : H) : ℂ)
      rw [he, add_sub_cancel]
    · refine max_le_iff.2 ⟨?_, ?_⟩
      · change ‖((u - z b₀ : H) : ℂ)‖ ≤ _
        rw [he]
        exact (norm_sub_le _ _).trans
          ((add_le_add (hR y hy) (hR _ (hx b₀))).trans (le_max_left ..))
      · change ‖w (u - z b₀)‖ ≤ _
        rw [map_sub]
        exact (norm_sub_le _ _).trans ((add_le_add hwu (hw b₀)).trans (le_max_right ..))

/-- A finite coset cover of a bounded infinite subset of `D` with bounded transverse offsets
can be refined to one with representatives and offsets in `D`. The refined subgroup has an
integer height that is proper jointly with the physical and transverse coordinates, and its
joint image is dense in the product of a physical plane or line and a transverse space. -/
theorem exists_dense_transverse_cover
    {D H : AddSubgroup ℂ} {S : Set ℂ} (hSD : S ⊆ D) (hinf : S.Infinite)
    (hb : Bornology.IsBounded S) (A : Finset ℂ) (h : H →+ ℤ) {k : ℕ}
    (w : H →+ (Fin k → ℝ)) (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ),
      {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    (hcoset : ∀ x ∈ S, ∃ b ∈ A, ∃ z : H, x = b + (z : ℂ) ∧ ‖w z‖ ≤ B) :
    ∃ (J : AddSubgroup ℂ) (T : Finset ℂ) (h' : J →+ ℤ) (m : ℕ)
      (v : J →+ (Fin m → ℝ)) (C : ℝ),
      J ≤ D ∧ (∀ t ∈ T, t ∈ D) ∧
      (∀ (L : ℤ) (R : ℝ),
        {z : J | |h' z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖v z‖ ≤ R}.Finite) ∧
      (∀ x ∈ S, ∃ t ∈ T, ∃ z : J, x = t + (z : ℂ) ∧ ‖v z‖ ≤ C) ∧
      (DenseRange (fun z : J ↦ ((z : ℂ), v z)) ∨
        ∃ d ∈ D, d ≠ 0 ∧ (∀ z : J, ((z : ℂ) / d).im = 0) ∧
          DenseRange (fun z : J ↦ (((z : ℂ) / d).re, v z))) := by
  classical
  -- Recenter each occupied coset at a point of the set, so its offsets lie in both subgroups.
  obtain ⟨T₀, R₀, hT₀, hcover₀⟩ := exists_bounded_inf_coset_cover hSD hb A w B hcoset
  let P := H ⊓ D
  let ι : P →+ H := AddSubgroup.inclusion inf_le_left
  let F := P.subtype.prod (w.comp ι)
  obtain ⟨W, δ, hδ, hsmall, hdense⟩ := F.exists_submodule_of_small_norm
  obtain ⟨U, hU, hcoverU⟩ := F.exists_finset_submodule_coset_cover hδ hsmall R₀
  -- Refine the cover using cosets of the span of the small joint offsets.
  let T := T₀.biUnion fun b ↦ U.image fun u : P ↦ b + (u : ℂ)
  have hT (t : ℂ) (ht : t ∈ T) : t ∈ D := by
    obtain ⟨b, hb, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    exact D.add_mem (hT₀ b hb) u.property.2
  let M := W.toAddSubgroup.comap F
  let J := M.map P.subtype
  have hJ : J ≤ D := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property.2
  let e₀ : M ≃+ J := M.equivMapOfInjective P.subtype Subtype.val_injective
  let i : J →+ P := M.subtype.comp e₀.symm.toAddMonoidHom
  have hi (z : J) : (i z : ℂ) = z := congrArg Subtype.val (e₀.apply_symm_apply z)
  let g : J →+ W := (F.comp i).codRestrict W.toAddSubgroup fun z ↦ (e₀.symm z).property
  have hdense_g : DenseRange g := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    obtain ⟨a, ha, hdist⟩ := hdense y y.property ε hε
    refine ⟨e₀ ⟨a, ha⟩, ?_⟩
    change dist (y : ℂ × (Fin k → ℝ)) (F (i (e₀ ⟨a, ha⟩))) < ε
    change dist (y : ℂ × (Fin k → ℝ)) (F ((e₀.symm (e₀ ⟨a, ha⟩) : M) : P)) < ε
    rw [e₀.symm_apply_apply, dist_comm]
    exact hdist
  have hcover (x : ℂ) (hx : x ∈ S) :
      ∃ t ∈ T, ∃ z : J, x = t + (z : ℂ) ∧ ‖g z‖ ≤ R₀ + R₀ := by
    obtain ⟨b, hb, a, ha, haR⟩ := hcover₀ x hx
    obtain ⟨u, hu, hau⟩ := hcoverU a haR
    refine ⟨b + (u : ℂ), Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image_of_mem _ hu⟩,
      e₀ ⟨a - u, hau⟩, ?_, ?_⟩
    · change x = b + (u : ℂ) + ((a : ℂ) - (u : ℂ))
      rw [ha]
      abel
    · change ‖F ((e₀.symm (e₀ ⟨a - u, hau⟩) : M) : P)‖ ≤ _
      rw [e₀.symm_apply_apply]
      change ‖F (a - u)‖ ≤ _
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add haR (hU u hu))
  let p := (LinearMap.fst ℝ ℂ (Fin k → ℝ)).comp W.subtype
  have hp (z : J) : p (g z) = (z : ℂ) := hi z
  obtain ⟨m, e, he⟩ :=
    exists_linearEquiv_prod_of_surjective p.rangeRestrict p.surjective_rangeRestrict
  let v := (LinearMap.snd ℝ p.range (Fin m → ℝ)).toAddMonoidHom.comp
    (e.toLinearMap.toAddMonoidHom.comp g)
  have he_v (z : J) : (e (g z)).2 = v z := rfl
  let h' := h.comp (ι.comp i)
  have he_phys (z : J) : ((e (g z)).1 : ℂ) = (z : ℂ) := by
    rw [he]
    exact hp z
  let ef := e.toLinearMap.toContinuousLinearMap
  let eb := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨J, T, h', m, v, ‖ef‖ * (R₀ + R₀), hJ, hT, ?_, ?_, ?_⟩
  · intro L R
    let j := ι.comp i
    have hj : Function.Injective j := by
      intro x y hxy
      apply Subtype.ext
      have heq : (i x : ℂ) = (i y : ℂ) := congrArg (fun a : H ↦ (a : ℂ)) hxy
      simpa only [hi] using heq
    refine ((hproper L (‖eb‖ * R)).preimage hj.injOn).subset ?_
    intro z hz
    have hev : ‖e (g z)‖ ≤ R := by
      change max ‖((e (g z)).1 : ℂ)‖ ‖v z‖ ≤ R
      rw [he_phys]
      exact max_le_iff.2 hz.2
    have hgz : ‖g z‖ ≤ ‖eb‖ * R := by
      calc
        ‖g z‖ = ‖eb (e (g z))‖ := by simp [eb]
        _ ≤ ‖eb‖ * ‖e (g z)‖ := eb.le_opNorm _
        _ ≤ ‖eb‖ * R := mul_le_mul_of_nonneg_left hev eb.opNorm_nonneg
    exact ⟨hz.1, max_le_iff.mp hgz⟩
  · intro x hx
    obtain ⟨t, ht, z, hz, hnorm⟩ := hcover x hx
    refine ⟨t, ht, z, hz, ?_⟩
    calc
      ‖v z‖ ≤ ‖e (g z)‖ := le_max_right ..
      _ ≤ ‖ef‖ * ‖g z‖ := ef.le_opNorm _
      _ ≤ ‖ef‖ * (R₀ + R₀) := mul_le_mul_of_nonneg_left hnorm ef.opNorm_nonneg
  have hdense_e : DenseRange (fun z : J ↦ e (g z)) :=
    e.surjective.denseRange.comp hdense_g ef.continuous
  by_cases htop : p.range = ⊤
  · left
    let f : p.range × (Fin m → ℝ) → ℂ × (Fin m → ℝ) := fun y ↦ ((y.1 : ℂ), y.2)
    have hf : Function.Surjective f := fun y ↦
      ⟨(⟨y.1, htop ▸ Submodule.mem_top⟩, y.2), rfl⟩
    have hfc : Continuous f :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    simpa only [Function.comp_def, f, he_phys, he_v] using hf.denseRange.comp hdense_e hfc
  · right
    -- A zero physical projection would make the cover a finite set of points.
    obtain ⟨d, hd⟩ : ∃ d : J, (d : ℂ) ≠ 0 := by
      by_contra! hzero
      apply hinf (T.finite_toSet.subset ?_)
      intro x hx
      obtain ⟨t, ht, z, hz, _⟩ := hcover x hx
      change x ∈ T
      simpa only [hz, hzero z, add_zero] using ht
    have hdmem : (d : ℂ) ∈ p.range := ⟨g d, hp d⟩
    have hdim : Module.finrank ℝ p.range < 2 := by
      have hlt : p.range < ⊤ := lt_top_iff_ne_top.mpr htop
      simpa only [finrank_top, Complex.finrank_real_complex] using
        Submodule.finrank_lt_finrank_of_lt hlt
    have hspan : p.range = Submodule.span ℝ {(d : ℂ)} := by
      refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_).symm
      · exact Set.singleton_subset_iff.mpr hdmem
      · rw [finrank_span_singleton hd]
        omega
    have hdiv (r : ℝ) : (r • (d : ℂ)) / (d : ℂ) = (r : ℂ) := by
      rw [Complex.real_smul, mul_div_cancel_right₀ _ hd]
    refine ⟨d, hJ d.property, hd, ?_, ?_⟩
    · intro z
      have hz : (z : ℂ) ∈ Submodule.span ℝ {(d : ℂ)} := hspan ▸ ⟨g z, hp z⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz
      rw [← hr, hdiv, Complex.ofReal_im]
    · let f : p.range × (Fin m → ℝ) → ℝ × (Fin m → ℝ) :=
        fun y ↦ (((y.1 : ℂ) / (d : ℂ)).re, y.2)
      have hf : Function.Surjective f := by
        intro y
        let a : p.range := ⟨y.1 • (d : ℂ), p.range.smul_mem _ hdmem⟩
        refine ⟨(a, y.2), Prod.ext ?_ rfl⟩
        change ((y.1 • (d : ℂ)) / (d : ℂ)).re = y.1
        rw [hdiv, Complex.ofReal_re]
      have hfc : Continuous f :=
        (Complex.continuous_re.comp
          ((continuous_subtype_val.comp continuous_fst).div_const (d : ℂ))).prodMk continuous_snd
      simpa only [Function.comp_def, f, he_phys, he_v] using hf.denseRange.comp hdense_e hfc

end TDCSG.CriticalRadius
