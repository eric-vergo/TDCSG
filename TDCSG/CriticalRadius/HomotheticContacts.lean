/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import TDCSG.CriticalRadius.AlgebraicContacts
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Disk contacts of finite families preserved by homotheties

A boundary contact of a set in an enclosing disk is a strict maximum of a real linear
functional over that set. Positive homotheties preserve this property in the preimage.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

/-- If every point outside `F` in a finite family has a predecessor under a positive
contracting homothety with coefficients in `F`, every enclosing disk contact belongs to `F`. -/
theorem mem_field_of_homothetic_predecessors {ι : Type*} [Finite ι]
    (F : IntermediateField ℚ ℂ) (K : ι → Set ℂ)
    (hpred : ∀ i, ∀ z ∈ K i, z ∉ F →
      ∃ j, ∃ w ∈ K j, ∃ b ∈ F, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (t : ℂ) ∈ F ∧
        z = b + t • w ∧ MapsTo (fun y ↦ b + t • y) (K j) (K i))
    {i : ι} {p z : ℂ} {r : ℝ} (hK : K i ⊆ closedBall p r) (hz : z ∈ K i)
    (hzr : z ∈ sphere p r) : z ∈ F := by
  classical
  by_contra hzF
  let L (x : ℂ) : ℝ := (conj (z - p) * x).re
  let E (i : ι) : Set ℂ := {x ∈ K i | ∀ y ∈ K i, y ≠ x → L y < L x}
  have hzE : z ∈ E i := by
    refine ⟨hz, fun y hy hyz ↦ ?_⟩
    have hdist : ‖y - p‖ ≤ ‖z - p‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.1 hzr]
      exact mem_closedBall.1 (hK hy)
    have hsquare : ‖y - p‖ ^ 2 ≤ ‖z - p‖ ^ 2 := by gcongr
    have hpos : 0 < ‖z - y‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hyz.symm)) _
    have heq : 2 * (L z - L y) = ‖z - y‖ ^ 2 + (‖z - p‖ ^ 2 - ‖y - p‖ ^ 2) := by
      simp only [L, Complex.sq_norm, normSq_apply, mul_re, conj_re, conj_im, sub_re, sub_im]
      ring
    linarith only [heq, hsquare, hpos]
  let S := ⋃ j, E j
  have hS : S.Finite := finite_iUnion fun j ↦ Set.Subsingleton.finite <| by
    intro x hx y hy
    by_contra hxy
    exact ((hx.2 y hy.1 (ne_comm.mp hxy)).trans (hy.2 x hx.1 hxy)).false
  have hzS : z ∈ S := mem_iUnion.2 ⟨i, hzE⟩
  -- Measure only the component outside `F`, so translations in `F` vanish.
  let U := LinearMap.range (Algebra.linearMap F ℂ)
  have hzU : z ∉ U := fun ⟨a, ha⟩ ↦ hzF (ha ▸ a.property)
  obtain ⟨f, hf, hfz⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[F] ℂ) hzU 1
  have hfzero {b : ℂ} (hb : b ∈ F) : f b = 0 := by
    have hbU : b ∈ U := ⟨⟨b, hb⟩, rfl⟩
    simpa using congrArg (fun g : U →ₗ[F] ℂ ↦ g ⟨b, hbU⟩) hf
  have hzpos : 0 < ‖f z‖ := by simp [hfz]
  obtain ⟨x, hx, hmax⟩ := hS.toFinset.exists_max_image (fun x ↦ ‖f x‖)
    ⟨z, hS.mem_toFinset.2 hzS⟩
  simp only [Set.Finite.mem_toFinset] at hx hmax
  have hxpos : 0 < ‖f x‖ := hzpos.trans_le (hmax z hzS)
  obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
  obtain ⟨k, w, hw, b, hb, t, ht, ht', htF, hEq, hMap⟩ :=
    hpred j x hxj.1 (fun hb ↦ hxpos.ne' (by simp [hfzero hb]))
  have hwE : w ∈ E k := by
    refine ⟨hw, fun y hy hyw ↦ ?_⟩
    have hne : b + t • y ≠ x := by
      rw [hEq]
      intro h
      exact hyw (smul_right_injective ℂ ht.ne' (add_left_cancel h))
    have hlt := hxj.2 (b + t • y) (hMap hy) hne
    rw [hEq] at hlt
    have hL (v : ℂ) : L (b + t • v) = L b + t * L v := by
      simp only [L, Complex.real_smul, mul_add, add_re, mul_left_comm (conj (z - p)), re_ofReal_mul]
    apply lt_of_mul_lt_mul_left _ ht.le
    simpa only [hL, add_lt_add_iff_left] using hlt
  have hfw : f x = (t : ℂ) * f w := by
    let tF : F := ⟨(t : ℂ), htF⟩
    change x = b + tF • w at hEq
    rw [hEq, map_add, hfzero hb, zero_add, map_smul]
    rfl
  have hnorm : ‖f x‖ = t * ‖f w‖ := by
    rw [hfw, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hwmax : ‖f w‖ ≤ ‖f x‖ := hmax w (mem_iUnion.2 ⟨k, hwE⟩)
  have hlt : ‖f x‖ < ‖f x‖ := calc
    ‖f x‖ = t * ‖f w‖ := hnorm
    _ ≤ t * ‖f x‖ := mul_le_mul_of_nonneg_left hwmax ht.le
    _ < ‖f x‖ := by simpa only [one_mul] using mul_lt_mul_of_pos_right ht' hxpos
  exact (lt_irrefl _) hlt

/-- If a finite family of subsets of `F` is covered by finite exceptional sets in `F` and
by images of family members under positive contracting homotheties, every enclosing disk
contact of a closure belongs to `F`. A piece `(j, b, t)` of `A i` requires the homothety
`y ↦ b + t • y` to map `A j` into `A i`. Its coefficients may be arbitrary. -/
theorem mem_field_of_homothetic_cover {ι : Type*} [Finite ι]
    (F : IntermediateField ℚ ℂ) (A : ι → Set ℂ) (exceptional : ι → Finset ℂ)
    (pieces : ι → Finset (ι × ℂ × ℝ)) (hA : ∀ i, A i ⊆ F)
    (hexceptional : ∀ i, (exceptional i : Set ℂ) ⊆ F)
    (hcover : ∀ i, A i ⊆ (exceptional i : Set ℂ) ∪
      ⋃ u ∈ pieces i, (fun y ↦ u.2.1 + u.2.2 • y) '' A u.1)
    (hpieces : ∀ i, ∀ u ∈ pieces i, 0 < u.2.2 ∧ u.2.2 < 1 ∧
      MapsTo (fun y ↦ u.2.1 + u.2.2 • y) (A u.1) (A i))
    {i : ι} {p z : ℂ} {r : ℝ} (hK : closure (A i) ⊆ closedBall p r) (hz : z ∈ closure (A i))
    (hzr : z ∈ sphere p r) : z ∈ F := by
  apply mem_field_of_homothetic_predecessors F (fun i ↦ closure (A i)) _ hK hz hzr
  intro j x hx hxF
  have hxcover := closure_mono (hcover j) hx
  rw [closure_union, (exceptional j).finite_toSet.isClosed.closure_eq,
    Finset.closure_biUnion] at hxcover
  rcases hxcover with hxE | hximages
  · exact (hxF (hexceptional j hxE)).elim
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hximages
  obtain ⟨ht, ht', hmap⟩ := hpieces j u hu
  let e : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero u.2.2 ht.ne').trans (Homeomorph.addLeft u.2.1)
  change x ∈ closure (e '' A u.1) at hxu
  rw [← e.image_closure] at hxu
  obtain ⟨w, hw, rfl⟩ := hxu
  have hwA : w ∉ A u.1 := fun ha ↦ hxF (hA j (hmap ha))
  have hnot : ¬ (A u.1).Subsingleton := fun hs ↦ hwA (hs.finite.isClosed.closure_eq ▸ hw)
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 hnot
  -- The images of two distinct field points determine both coefficients.
  have htF : (u.2.2 : ℂ) ∈ F := by
    have heq : (u.2.2 : ℂ) = (e a - e b) / (a - b) := by
      apply (eq_div_iff (sub_ne_zero.2 hab)).2
      change _ = u.2.1 + u.2.2 • a - (u.2.1 + u.2.2 • b)
      simp only [Complex.real_smul]
      ring
    rw [heq]
    exact F.div_mem (F.sub_mem (hA j (hmap ha)) (hA j (hmap hb)))
      (F.sub_mem (hA u.1 ha) (hA u.1 hb))
  have hbF : u.2.1 ∈ F := by
    have heq : u.2.1 = e a - (u.2.2 : ℂ) * a := by
      change u.2.1 = u.2.1 + u.2.2 • a - _
      rw [Complex.real_smul, add_sub_cancel_right]
    rw [heq]
    exact F.sub_mem (hA j (hmap ha)) (F.mul_mem htF (hA u.1 ha))
  exact ⟨u.1, w, hw, u.2.1, hbF, u.2.2, ht, ht', htF, rfl, hmap.closure e.continuous⟩

/-- A set has a finite homothetic cover if it is a union of a finite family whose
members are covered by finitely many points and translated positive contractions of
family members. Every point and contracted copy used in a member's cover lies in that member. -/
def HasHomotheticCover (S : Set ℂ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Set ℂ) (exceptional : Fin m → Finset ℂ)
    (pieces : Fin m → Finset (Fin m × ℂ × ℝ)),
    S = ⋃ i, A i ∧
    (∀ i, (exceptional i : Set ℂ) ⊆ A i) ∧
    (∀ i, A i ⊆ (exceptional i : Set ℂ) ∪
      ⋃ u ∈ pieces i, (fun y ↦ u.2.1 + u.2.2 • y) '' A u.1) ∧
    (∀ i, ∀ u ∈ pieces i, 0 < u.2.2 ∧ u.2.2 < 1 ∧
      MapsTo (fun y ↦ u.2.1 + u.2.2 • y) (A u.1) (A i))

/-- Each contact of an enclosing circle of the closure of a set with a finite homothetic
cover belongs to any intermediate field containing the set. -/
theorem HasHomotheticCover.contact_mem {S : Set ℂ} (hcover : HasHomotheticCover S)
    {F : IntermediateField ℚ ℂ} (hS : S ⊆ F) {p z : ℂ} {r : ℝ}
    (hsub : closure S ⊆ closedBall p r) (hz : z ∈ closure S ∩ sphere p r) : z ∈ F := by
  obtain ⟨m, A, exceptional, pieces, rfl, hexceptional, hcover, hpieces⟩ := hcover
  have hA (i : Fin m) : A i ⊆ F := (subset_iUnion A i).trans hS
  have hz' := hz.1
  rw [closure_iUnion_of_finite] at hz'
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
  exact mem_field_of_homothetic_cover F A exceptional pieces hA
    (fun j ↦ (hexceptional j).trans (hA j)) hcover hpieces
    ((closure_mono (subset_iUnion A i)).trans hsub) hi hz.2

/-- A positive-radius minimum enclosing disk of the closure of a set with a finite
homothetic cover has its center in any conjugation-closed intermediate field containing
the set. Its radius is the norm of the displacement from the center to a contact. -/
theorem HasHomotheticCover.center_mem_and_exists_norm_eq_of_isLeast_enclosing_radius
    {S : Set ℂ} (hcover : HasHomotheticCover S) {F : IntermediateField ℚ ℂ}
    (hS : S ⊆ F) (hconj : ∀ ⦃z⦄, z ∈ F → conj z ∈ F) {p : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : closure S ⊆ closedBall p r)
    (hleast : IsLeast {s : ℝ | ∃ q : ℂ, closure S ⊆ closedBall q s} r) :
    p ∈ F ∧ ∃ z ∈ F, ‖z‖ = r := by
  have hcompact : IsCompact (closure S) :=
    (isCompact_closedBall p r).of_isClosed_subset isClosed_closure hsub
  have hmem (a : ℂ) (ha : a ∈ closure S ∩ sphere p r) : a ∈ F :=
    hcover.contact_mem hS hsub ha
  obtain ⟨a, ha, hp⟩ : ∃ a ∈ closure S ∩ sphere p r, p ∈ F := by
    rcases exists_antipodal_pair_or_three_contacts_of_isLeast_enclosing_radius
      hcompact hr hsub hleast with ⟨a, ha, b, hb, hanti⟩ | ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
    · have hp : p = (a + b) / 2 := by
        apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
        linear_combination -hanti
      exact ⟨a, ha, hp ▸ F.div_mem (F.add_mem (hmem a ha) (hmem b hb)) (natCast_mem F 2)⟩
    · exact ⟨a, ha, center_mem_of_three_points hconj (hmem a ha) (hmem b hb) (hmem c hc)
        hab hac hbc ha.2 hb.2 hc.2⟩
  exact ⟨hp, a - p, F.sub_mem (hmem a ha) hp, (dist_eq_norm a p).symm.trans (mem_sphere.1 ha.2)⟩

end TDCSG.CriticalRadius

end
