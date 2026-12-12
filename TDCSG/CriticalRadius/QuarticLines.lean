/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetThreshold
public import TDCSG.CriticalRadius.RestrictedLines
public import TDCSG.CriticalRadius.SmallDifferenceThreshold
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module
import TDCSG.CriticalRadius.FamilyCosetCover
import TDCSG.CriticalRadius.LineDegree
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Infinite chord reachability at quartic orders

An infinite switch walk on finitely many lines at a quartic order is covered by finitely
many cosets of finitely generated subgroups of integer rank at most two. Each subgroup
therefore admits a proper integer height. The finite cover yields a switch walk witnessing
both the bounded coset and small difference conditions at the original radius.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

private theorem order_bounds_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) : 2 < n ∧ n.totient = 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide

private theorem finrank_le_two_of_line {n : ℕ} (hn : 2 < n) (hdegree : n.totient = 4)
    {H : AddSubgroup ℂ} [Module.Finite ℤ H] {v : ℂ}
    (hline : ∀ z : H, (z : ℂ) ∈ Submodule.span ℝ {v})
    (hfield : ∀ z : H, (z : ℂ) ∈ cyclotomicField n) : Module.finrank ℤ H ≤ 2 := by
  let K := cyclotomicField n
  let q := Letter.factor n .a
  have hq : q ∈ K := IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have hdim : Module.finrank ℚ K = 4 :=
    (finrank_cyclotomicField_of_ne_zero (by omega)).trans hdegree
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hdim]; decide)
  -- The line and its nonreal rotation intersect only at zero.
  let f : H × H →+ K :=
    { toFun u := ⟨(u.1 : ℂ) + q * (u.2 : ℂ),
        K.add_mem (hfield u.1) (K.mul_mem hq (hfield u.2))⟩
      map_zero' := by ext; simp
      map_add' u w := by
        apply Subtype.ext
        change ((u.1 + w.1 : H) : ℂ) + q * ((u.2 + w.2 : H) : ℂ) =
          ((u.1 : ℂ) + q * (u.2 : ℂ)) + ((w.1 : ℂ) + q * (w.2 : ℂ))
        simp only [AddSubgroup.coe_add, mul_add]
        abel }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun ⟨x, y⟩ he ↦ ?_
    have hz : (x : ℂ) + q * (y : ℂ) = 0 := congrArg (fun z : K ↦ (z : ℂ)) he
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hline x)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hline y)
    have hy : (y : ℂ) = 0 := by
      by_cases hv : v = 0
      · simp [← ht, hv]
      have heq : ((s : ℂ) + q * (t : ℂ)) * v = 0 := by
        simpa only [← hs, ← ht, Complex.real_smul, mul_add, add_mul, mul_assoc] using hz
      have him := congrArg Complex.im ((mul_eq_zero.1 heq).resolve_right hv)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_add, mul_zero, zero_im] at him
      have ht₀ := (mul_eq_zero.1 him).resolve_left (im_factor_a_ne_zero hn)
      simp [← ht, ht₀]
    have hx : (x : ℂ) = 0 := by simpa [hy] using hz
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  let b := Module.finBasis ℤ (H × H)
  have hb := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' f.toIntLinearMap (LinearMap.ker_eq_bot_of_injective hf))
  have hle := hb.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_prod, hdim] at hle
  omega

private theorem exists_height_of_finrank_le_two (H : AddSubgroup ℂ) [Module.Finite ℤ H]
    (hrank : Module.finrank ℤ H ≤ 2) :
    ∃ h : H →+ ℤ, ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite := by
  generalize hd : Module.finrank ℤ H = d at hrank
  interval_cases d
  · have := Module.finrank_zero_iff.mp hd
    exact ⟨0, fun _ _ ↦ Set.toFinite _⟩
  · let b := Module.finBasisOfFinrankEq ℤ H hd
    let h : H →+ ℤ := (b.coord 0).toAddMonoidHom
    refine ⟨h, fun B R ↦ ((finite_Icc (-B) B).image
      (fun i : ℤ ↦ i • b 0)).subset ?_⟩
    intro z hz
    exact ⟨h z, abs_le.mp hz.1, by simpa only [h, LinearMap.toAddMonoidHom_coe,
      Module.Basis.coord_apply, Fin.sum_univ_one] using b.sum_repr z⟩
  · let b := Module.finBasisOfFinrankEq ℤ H hd
    let h : H →+ ℤ := (b.coord 0).toAddMonoidHom
    let g : H →+ ℤ := (b.coord 1).toAddMonoidHom
    let u : ℂ := (b 0 : H)
    let v : ℂ := (b 1 : H)
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr fun hv ↦ b.linearIndependent.ne_zero 1 (Subtype.ext hv)
    refine ⟨h, fun B R ↦ ?_⟩
    obtain ⟨C, hC⟩ := exists_int_ge ((R + (B : ℝ) * ‖u‖) / ‖v‖)
    refine (((finite_Icc (-B) B).prod (finite_Icc (-C) C)).image
      (fun i : ℤ × ℤ ↦ i.1 • b 0 + i.2 • b 1)).subset ?_
    intro z hz
    have hrepr : h z • b 0 + g z • b 1 = z := by
      simpa only [h, g, LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply, Fin.sum_univ_two]
        using b.sum_repr z
    have hrepr' : (g z) • v = (z : ℂ) - (h z) • u := by
      apply eq_sub_of_add_eq
      rw [add_comm]
      simpa only [u, v, AddSubgroup.coe_add, AddSubgroup.coe_zsmul]
        using congrArg (fun x : H ↦ (x : ℂ)) hrepr
    have hbound : |(g z : ℝ)| * ‖v‖ ≤ R + (B : ℝ) * ‖u‖ := calc
      _ = ‖(g z) • v‖ := by rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast]
      _ ≤ ‖(z : ℂ)‖ + ‖(h z) • u‖ := hrepr' ▸ norm_sub_le _ _
      _ ≤ _ := by
        rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast]
        exact add_le_add hz.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hz.1) (norm_nonneg _))
    have hg : |g z| ≤ C := by
      exact_mod_cast ((le_div_iff₀ hv).2 hbound).trans hC
    exact ⟨(h z, g z), ⟨abs_le.mp hz.1, abs_le.mp hg⟩, hrepr⟩

/-- At a quartic order, infinite chord reachability yields an infinite-range switch walk
covered by finitely many cosets of a nondense subgroup with a proper integer height. -/
theorem exists_infinite_switch_walk_with_finite_coset_cover_of_chordReach {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) {r : ℝ} {p V : ℂ} {W : List (List Letter)}
    (hV : V ≠ 0) (hreach : {s | ChordReach n r p V W 0 s}.Infinite) :
    ∃ (q : ℂ) (a c : ℕ → ℂ) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      ¬ Dense (H : Set ℂ) ∧ (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist q (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ i, ∃ b ∈ A, a i - b ∈ H := by
  classical
  obtain ⟨hn₂, hdegree⟩ := order_bounds_of_mem_quartic_orders hn
  have hn₀ : n ≠ 0 := by omega
  obtain ⟨S, hS, hinf⟩ := exists_infinite_restrictedOrbit_of_chordReach hn₀ hV hreach
  obtain ⟨a, c, _, ha, hc, hactive, hstep, _, T, hT⟩ :=
    exists_infinite_switch_walk_of_infinite_restrictedOrbit hn₀ hS hinf
  let D := range fun i ↦ a (i + 1) - a i
  let G := Submodule.span ℤ D
  have hdiff (i : ℕ) : a i - a 0 ∈ G := by
    induction i with
    | zero => simpa only [sub_self] using G.zero_mem
    | succ i ih =>
      simpa only [sub_add_sub_cancel] using G.add_mem (Submodule.subset_span (mem_range_self i)) ih
  let H (l : T) := G.toAddSubgroup ⊓ (Submodule.span ℝ {l.val.2}).toAddSubgroup
  -- Choose a centre on each occupied line so that all offsets lie in the displacement span.
  let b (l : T) := if h : ∃ i : ℕ, ∃ t : ℝ, a i = l.val.1 + (t : ℂ) * l.val.2 then
    a h.choose else l.val.1
  have hcover (j : ℕ) : ∃ l : T, a j - b l ∈ H l := by
    obtain ⟨l, hl, s, hs⟩ := hT _ (mem_range_self j)
    let l' : T := ⟨l, hl⟩
    have he : ∃ i : ℕ, ∃ t : ℝ, a i = l'.val.1 + (t : ℂ) * l'.val.2 := ⟨j, s, hs⟩
    obtain ⟨t, ht⟩ := he.choose_spec
    refine ⟨l', ?_⟩
    change a j - b l' ∈ G ∧ a j - b l' ∈ Submodule.span ℝ {l'.val.2}
    dsimp only [b]
    rw [dite_eq_left he]
    refine ⟨?_, Submodule.mem_span_singleton.mpr ⟨s - t, ?_⟩⟩
    · simpa only [sub_sub_sub_cancel_right] using G.sub_mem (hdiff j) (hdiff he.choose)
    · rw [hs, ht, Complex.real_smul, Complex.ofReal_sub]
      change (_ - _) * l.2 = _
      ring
  obtain ⟨l, A, q, a', c', hinf', hcover', hc', hactive', hstep'⟩ :=
    exists_infinite_switch_walk_of_finite_family_coset_cover hn₀ H b ha hcover hc hactive hstep
  have hG : G ≤ (cyclotomicField n).toSubfield.toAddSubgroup.toIntSubmodule :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := hstep i
      exact mem_cyclotomicField_of_mem_twiceRotationRing
        (CosetWalk.sub_mem_twiceRotationRing_of_switch hn₀ (hc i) (hc (i + 1)) hk))
  let : Module.Finite ℤ G := ⟨G.fg_top.mpr (Submodule.fg_span
    (finite_range_switch_displacement hn₀ hc hstep))⟩
  have hle : H l ≤ G.toAddSubgroup := inf_le_left
  let : Module.Finite ℤ (H l) := Module.Finite.of_injective
    (AddSubgroup.inclusion hle).toIntLinearMap (AddSubgroup.inclusion_injective hle)
  have hrank := finrank_le_two_of_line hn₂ hdegree
    (fun z : H l ↦ z.2.2) (fun z : H l ↦ hG z.2.1)
  obtain ⟨h, hproper⟩ := exists_height_of_finrank_le_two (H l) hrank
  have hcover'' (i : ℕ) : ∃ t ∈ A, a' i - t ∈ H l := by
    obtain ⟨t, ht, z, hz⟩ := hcover' i
    exact ⟨t, ht, by simpa only [hz, add_sub_cancel_left] using z.2⟩
  refine ⟨q, a', c', A, H l, h, hproper, ?_, hinf', hc', hactive', hstep', hcover''⟩
  intro hdense
  have hn' : n ∈ ({5, 8, 10, 12} : Set ℕ) := by simpa using hn
  apply infinite_coset_range_of_mem_quartic_orders hn' (H l) h hdense hproper
    hinf' hc' hactive' hstep'
  refine (A.finite_toSet.image (fun z : ℂ ↦ (z : ℂ ⧸ H l))).subset ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨t, ht, hi⟩ := hcover'' i
  exact ⟨t, ht, (QuotientAddGroup.eq_iff_sub_mem.mpr hi).symm⟩

/-- A radius with infinitely many reachable chord parameters at a quartic order
satisfies both the bounded coset and small difference conditions. -/
theorem mem_boundedCosetRadii_and_smallDifferenceRadii_of_chordReach {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) {r : ℝ} {p V : ℂ} {W : List (List Letter)}
    (hV : V ≠ 0) (hreach : {s | ChordReach n r p V W 0 s}.Infinite) :
    r ∈ boundedCosetRadii n ∧ r ∈ smallDifferenceRadii n := by
  have hn₀ : n ≠ 0 := Nat.ne_of_gt (zero_lt_two.trans (order_bounds_of_mem_quartic_orders hn).1)
  obtain ⟨q, a, c, A, H, h, hproper, _, ha, hc, hactive, hstep, hcover⟩ :=
    exists_infinite_switch_walk_with_finite_coset_cover_of_chordReach hn hV hreach
  refine ⟨?_, mem_smallDifferenceRadii_of_infinite_switch_walk_with_finite_coset_cover
    hn₀ A H h hproper ha hc hactive hstep hcover⟩
  obtain ⟨x, y, hinj, hrange, hxy⟩ := exists_injective_switch_walk_in_range hn₀ ha hc hactive hstep
  have hmatch (i : ℕ) : ∃ j, a j = x i ∧ c j = y i := by
    obtain ⟨j, hj⟩ := hrange (mem_range_self i)
    exact ⟨j, Prod.mk.inj hj⟩
  refine mem_boundedCosetRadii_of_injective_switch_walk_with_finite_coset_cover
    A H h hproper (p := q) hinj ?_ ?_ hxy ?_
  · intro i
    obtain ⟨j, _, hj⟩ := hmatch i
    rw [← hj]
    exact hc j
  · intro i
    obtain ⟨j, hj, _⟩ := hmatch i
    rw [← hj]
    exact hactive j
  · intro i
    obtain ⟨j, hj, _⟩ := hmatch i
    rw [← hj]
    exact hcover j

end TDCSG.CriticalRadius
