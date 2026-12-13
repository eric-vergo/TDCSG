/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.AnalyticPeriods
public import TDCSG.Continuation.AnalyticCover
public import Mathlib.Analysis.Complex.Liouville

/-!
# The compact suspension and the plane of analytic continuation

The plane maps locally homeomorphically to the torus. A continuous map in the
opposite direction to the space of analytic elements cannot be open. If its
base is entire after lifting to the plane, the map is constant. The transverse
periods admit real-linear development but no entire development.
-/

@[expose] public section

open Function Set TDCSG.Continuation

namespace TDCSG.Suspension

noncomputable section

/-- Projection from the plane to the unit suspension torus. -/
def torusProj : ℂ →+ Torus where
  toFun z := (↑z.re, ↑z.im)
  map_zero' := by simp
  map_add' := by intros; simp

theorem torusProj_surjective : Surjective torusProj := by
  rintro ⟨x, y⟩
  obtain ⟨u, rfl⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective x
  obtain ⟨v, rfl⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective y
  exact ⟨⟨u, v⟩, rfl⟩

theorem torusProj_covering : IsCoveringMap torusProj := by
  have h : IsLocalHomeomorph (fun p : ℝ × ℝ => ((↑p.1, ↑p.2) : Torus)) := by
    intro p
    obtain ⟨e, he, h₁⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) p.1
    obtain ⟨f, hf, h₂⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) p.2
    exact ⟨e.prod f, ⟨he, hf⟩, funext fun q => Prod.ext (congrFun h₁ q.1) (congrFun h₂ q.2)⟩
  have hp : IsLocalHomeomorph torusProj :=
    h.comp Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph
  have hq := hp.isOpenMap.isQuotientMap hp.continuous torusProj_surjective
  refine (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom ?_).isCoveringMap
  change IsDiscrete (torusProj ⁻¹' {0})
  exact (hp.isLocalHomeomorphOn.mono (subset_univ _)).isDiscrete_of_image
    (((subsingleton_singleton (a := 0)).anti (image_preimage_subset _ _)).isDiscrete)

/-- Integer translations of the covering plane. -/
def lattice (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩

theorem torusProj_eq_iff (z w : ℂ) :
    torusProj z = torusProj w ↔ ∃ p, z = w + lattice p := by
  rw [← sub_eq_zero, ← map_sub]
  change ((↑(z - w).re, ↑(z - w).im) : Torus) = (0, 0) ↔ _
  rw [Prod.mk.injEq, AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    exact ⟨(m, k), (sub_eq_iff_eq_add'.mp (Complex.ext hm.symm hk.symm))⟩
  · rintro ⟨p, rfl⟩
    rw [add_sub_cancel_left]
    exact ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩

theorem no_open_elements {s : Torus → Element} (hs : Continuous s) : ¬ IsOpenMap s := by
  intro ho
  have hc := isCompact_range (Element.continuous_base.comp hs)
  have h : IsClopen (range (Element.base ∘ s)) :=
    ⟨hc.isClosed, (Element.isOpenMap_base.comp ho).isOpen_range⟩
  rw [h.eq_univ (range_nonempty _)] at hc
  exact NoncompactSpace.noncompact_univ hc

/-- Holomorphy in the projection chart, tested after pullback to the plane. -/
theorem elements_constant {s : Torus → Element} (hs : Continuous s)
    (hf : Differentiable ℂ (Element.base ∘ s ∘ torusProj)) : s = fun _ => s 0 := by
  apply Element.lift_unique hs continuous_const _ (a := 0) rfl
  have hb := (isCompact_range (Element.continuous_base.comp hs)).isBounded
  funext p
  obtain ⟨z, rfl⟩ := torusProj_surjective p
  simpa only [comp_apply, map_zero] using
    hf.apply_eq_apply_of_bounded
      (hb.subset (range_comp_subset_range torusProj (Element.base ∘ s))) z 0

/-- Entire maps with additive lattice increments are affine. -/
theorem affine_of_increments {F : ℂ → ℂ} (hF : Differentiable ℂ F) {ρ : ℤ × ℤ → ℂ}
    (h : ∀ z p, F (z + lattice p) = F z + ρ p) :
    ∃ a, (∀ z, F z = F 0 + a * z) ∧ ∀ p, ρ p = a * lattice p := by
  have hd {z w : ℂ} (he : torusProj z = torusProj w) : deriv F z = deriv F w := by
    obtain ⟨p, rfl⟩ := (torusProj_eq_iff z w).mp he
    have ht := HasDerivAt.comp_add_const w (lattice p) (hF _).hasDerivAt
    rw [show (fun z => F (z + lattice p)) = fun z => F z + ρ p from funext fun z => h z p] at ht
    exact ht.unique ((hF w).hasDerivAt.add_const _)
  choose g hg using torusProj_surjective
  have he : (deriv F ∘ g) ∘ torusProj = deriv F := funext fun z => hd (hg _)
  have hc : Continuous (deriv F ∘ g) :=
    (torusProj_covering.isQuotientMap torusProj_surjective).continuous_iff.mpr
      (he.symm ▸ hF.deriv.continuous)
  have hb : Bornology.IsBounded (range (deriv F)) := by
    rw [← he]
    exact (isCompact_range hc).isBounded.subset (range_comp_subset_range _ _)
  let a := deriv F 0
  have ha (z : ℂ) : deriv F z = a := hF.deriv.apply_eq_apply_of_bounded hb z 0
  have hf (z : ℂ) : F z = F 0 + a * z := by
    have hzero (w : ℂ) : deriv (fun z => F z - a * z) w = 0 := by
      change deriv (F - fun z => a * z) w = 0
      rw [((hF w).hasDerivAt.sub ((hasDerivAt_id' w).const_mul a)).deriv, ha, mul_one, sub_self]
    have ht := is_const_of_deriv_eq_zero (by fun_prop) hzero z 0
    simpa using sub_eq_iff_eq_add.mp ht
  refine ⟨a, hf, fun p => add_left_cancel (a := F 0) ?_⟩
  rw [← h, zero_add, hf]

namespace Chord

variable {n : ℕ} (C : Chord n)

/-- A real-linear development of the transverse periods. -/
def develop : ℂ →L[ℝ] ℂ :=
  (C.tau • Complex.imCLM - Complex.reCLM).smulRight C.spanVec

theorem develop_add (z : ℂ) (p : ℤ × ℤ) :
    C.develop (z + lattice p) = C.develop z + C.period p := by
  rw [map_add]
  simp [develop, lattice, period, transverse, mul_comm]

theorem no_entire_development {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ¬ ∀ z p, F (z + lattice p) = F z + C.period p := by
  intro h
  obtain ⟨a, _, ha⟩ := affine_of_increments hF h
  have h₁ := ha (1, 0)
  have h₂ := ha (0, 1)
  rw [show lattice (1, 0) = 1 by simp [lattice]; rfl] at h₁
  rw [show lattice (0, 1) = Complex.I by simp [lattice]; rfl] at h₂
  simp only [period, transverse, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_zero, zero_mul,
    Int.cast_one, zero_sub, neg_mul, one_mul, mul_one, sub_zero] at h₁ h₂
  rw [← h₁, neg_mul, mul_comm C.spanVec, ← neg_mul] at h₂
  have he := mul_right_cancel₀ C.spanVec_ne h₂
  simpa using congrArg Complex.im he

theorem develop_flow (z : ℂ) (t : ℝ) :
    C.develop (z + ⟨C.tau * t, t⟩) = C.develop z := by
  simp [map_add, develop]

end Chord

theorem torusProj_flow (τ t : ℝ) (z : ℂ) :
    torusProj (z + ⟨τ * t, t⟩) = flow τ t (torusProj z) := by
  rw [map_add]
  rfl

/-- The shear on the covering plane acts on the lattice by the same matrix. -/
def liftCover (z : ℂ) : ℂ := ⟨2 * z.im - 5 * z.re, z.im⟩

theorem liftCover_proj (z : ℂ) : torusProj (liftCover z) = cover (torusProj z) := by
  refine Prod.ext ?_ rfl
  change (↑(2 * z.im - 5 * z.re) : Circle) = 2 • (↑z.im : Circle) - 5 • (↑z.re : Circle)
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

theorem liftCover_lattice (m k : ℤ) :
    liftCover (lattice (m, k)) = lattice (-5 * m + 2 * k, k) := by
  refine Complex.ext ?_ rfl
  simp [liftCover, lattice]
  ring

/-- A fixed entire germ lifts any simply connected family on the torus.
Uniqueness is among all analytic elements, with no sheet condition on competitors. -/
theorem entire_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (γ : C(A, Torus)) (a : A) (z : ℂ)
    (hz : torusProj z = γ a) {f : ℂ → ℂ} (hf : ∀ w, AnalyticAt ℂ f w) :
    ∃! s : C(A, Element), s a = Element.of (hf z) ∧ torusProj ∘ Element.base ∘ s = γ := by
  obtain ⟨g, ⟨hg, hγ⟩, -⟩ :=
    torusProj_covering.existsUnique_continuousMap_lifts γ a z hz
  have hc : Continuous (fun b => Element.of (hf (g b))) :=
    (Element.continuous_sectionOf (show AnalyticOnNhd ℂ f univ from fun w _ => hf w)).comp
      (g.continuous.subtype_mk (fun _ => mem_univ _))
  have h₀ : Element.of (hf (g a)) = Element.of (hf z) :=
    congrArg (fun w => Element.of (hf w)) hg
  refine ⟨⟨_, hc⟩, ⟨h₀, hγ⟩, ?_⟩
  rintro s ⟨hs, he⟩
  have hbase : Element.base ∘ s = g := torusProj_covering.eq_of_comp_eq
    (Element.continuous_base.comp s.continuous) g.continuous (he.trans hγ.symm)
    a (congrArg Element.base (hs.trans h₀.symm))
  exact ContinuousMap.ext (congrFun (Element.lift_unique s.continuous hc hbase (a := a)
    (hs.trans h₀.symm)))

end
end TDCSG.Suspension
