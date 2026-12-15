/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CubicRank
import TDCSG.CriticalRadius.LineDegree

/-!
# A dense rank-four obstruction

The vectors 1, a, q, and aq, with q the primitive rotation and a its real trace,
generate a dense integer span of rational rank four. Its rational span contains
no full real cubic line.
-/

@[expose] public noncomputable section

open Set Submodule Complex
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.Sturmian.CubicRank

private theorem components_unique {q t u v w : ℂ} (hq : q.im ≠ 0)
    (ht : t.im = 0) (hu : u.im = 0) (hv : v.im = 0) (hw : w.im = 0)
    (he : t + q * u = v + q * w) : t = v ∧ u = w := by
  have hi := congrArg Complex.im he
  simp only [add_im, mul_im, ht, hu, hv, hw, mul_zero, zero_add] at hi
  have hre := mul_left_cancel₀ hq hi
  have huw : u = w := Complex.ext hre (hu.trans hw.symm)
  exact ⟨add_right_cancel (huw ▸ he), huw⟩

private theorem rank_two {a : ℝ} (ha : Irrational a) :
    Module.finrank ℚ (span ℚ ({1, (a : ℂ)} : Set ℂ)) = 2 := by
  let T : Set ℂ := {1, (a : ℂ)}
  have hf : T.Finite := (finite_singleton _).insert _
  let : FiniteDimensional ℚ (span ℚ T) := FiniteDimensional.span_of_finite ℚ hf
  have hle : span ℚ ({1} : Set ℂ) ≤ span ℚ T :=
    span_mono (singleton_subset_iff.mpr (mem_insert _ _))
  have hlt : span ℚ ({1} : Set ℂ) < span ℚ T := lt_of_le_not_ge hle fun h ↦ by
    obtain ⟨r, hr⟩ := mem_span_singleton.mp
      (h (subset_span (show (a : ℂ) ∈ T from Or.inr (mem_singleton _))))
    exact ha ⟨r, by
      have hh := congrArg Complex.re hr
      simpa [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul] using hh⟩
  have hl := finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton one_ne_zero] at hl
  have hr := finrank_span_le_ncard (R := ℚ) T hf
  have hc : T.ncard ≤ 2 := by simpa using ncard_insert_le (1 : ℂ) ({(a : ℂ)} : Set ℂ)
  change Module.finrank ℚ (span ℚ T) = 2
  omega

private theorem dense_span_four {a : ℝ} {q : ℂ} (ha : Irrational a) (hq : q.im ≠ 0) :
    Dense (span ℤ ({1, (a : ℂ), q, a • q} : Set ℂ) : Set ℂ) := by
  let G := (span ℤ ({1, (a : ℂ), q, a • q} : Set ℂ)).toAddSubgroup
  let A := AddSubgroup.closure ({a, 1} : Set ℝ)
  have hA : Dense (A : Set ℝ) := dense_addSubgroupClosure_pair_iff.mpr (by simpa using ha)
  have hline {z : ℂ} (hz : z ∈ G) (haz : a • z ∈ G) (t : ℝ) :
      t • z ∈ G.topologicalClosure := by
    have hmap : (fun x : ℝ ↦ x • z) '' (A : Set ℝ) ⊆ G := by
      rintro _ ⟨x, hx, rfl⟩
      change x ∈ AddSubgroup.closure ({a, 1} : Set ℝ) at hx
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact haz
        · simpa using hz
      | zero => simp
      | add x y _ _ hx hy =>
        change (x + y) • z ∈ G
        rw [add_smul]
        exact G.add_mem hx hy
      | neg x _ hx =>
        change (-x) • z ∈ G
        rw [neg_smul]
        exact G.neg_mem hx
    exact closure_mono hmap (mem_closure_image
      ((continuous_id.smul continuous_const).continuousAt) (hA t))
  have hdet : determinant (1 : ℂ) q ≠ 0 := by simpa [determinant] using hq
  change Dense (G : Set ℂ)
  intro z
  change z ∈ G.topologicalClosure
  have h₁ : (1 : ℂ) ∈ G := subset_span (by simp)
  have ha₁ : a • (1 : ℂ) ∈ G := by
    change a • (1 : ℂ) ∈ span ℤ ({1, (a : ℂ), q, a • q} : Set ℂ)
    have h : a • (1 : ℂ) = (a : ℂ) := calc
      a • (1 : ℂ) = (a : ℂ) * 1 := Complex.real_smul
      _ = _ := mul_one _
    rw [h]
    exact subset_span (by simp)
  have hq' : q ∈ G := subset_span (by simp)
  have haq' : a • q ∈ G := subset_span (by simp)
  nth_rw 1 [eq_smul_add_smul_of_determinant_ne_zero hdet (z := z)]
  exact G.topologicalClosure.add_mem (hline h₁ ha₁ _) (hline hq' haq' _)

private theorem rank_four_and_no_line {N : ℕ} {a : ℝ} {q : ℂ}
    (hN : 3 ≤ N) (hd : N.totient = 6) (ha : Irrational a) (hq : q.im ≠ 0) :
    let V := span ℚ ({1, (a : ℂ), q, a • q} : Set ℂ)
    Module.finrank ℚ V = 4 ∧ ¬ Line N V := by
  intro V
  let T : Set ℂ := {1, (a : ℂ)}
  let U := span ℚ T
  let f := LinearMap.mulLeft ℚ q
  have hdim : Module.finrank ℚ U = 2 := rank_two ha
  let : FiniteDimensional ℚ U := Module.finite_of_finrank_pos (by rw [hdim]; decide)
  have hV : V = U ⊔ U.map f := by
    change span ℚ ({1, (a : ℂ), q, a • q} : Set ℂ) = span ℚ T ⊔ (span ℚ T).map f
    rw [map_span, ← span_union]
    congr 1
    ext z
    simp [T, f, Complex.real_smul, mul_comm]
    tauto
  have hU (z : ℂ) (hz : z ∈ U) : z.im = 0 := by
    induction hz using span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl <;> simp
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx =>
      rw [← Rat.cast_smul_eq_qsmul ℝ, smul_im, hx, smul_zero]
  have hzero : U ⊓ U.map f = ⊥ := by
    apply eq_bot_iff.mpr
    rintro z ⟨hz, w, hw, rfl⟩
    have heq := components_unique (q := q) (t := q * w) (u := 0) (v := 0) (w := w)
      hq (hU _ hz) zero_im zero_im (hU _ hw) (by simp)
    exact heq.1
  have hr := finrank_sup_add_finrank_inf_eq U (U.map f)
  have hf : Function.Injective f := mul_right_injective₀ (fun e ↦ hq (by simp [e]))
  rw [← hV, hzero, finrank_bot, add_zero, ← (U.equivMapOfInjective f hf).finrank_eq, hdim] at hr
  refine ⟨hr, ?_⟩
  rintro ⟨x, hx, hx₀, ht⟩
  rw [hV] at hx
  obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_sup.mp hx
  have hmul (t : ℝ) (ht' : (t : ℂ) ∈ cyclotomicField N) :
      (t : ℂ) * y ∈ U ∧ (t : ℂ) * z ∈ U := by
    have hW := ht t ht'
    rw [hV] at hW
    obtain ⟨t₁, h₁, _, ⟨t₂, h₂, rfl⟩, he⟩ := mem_sup.mp hW
    change t₁ + q * t₂ = t • (y + q * z) at he
    have hi₁ : ((t : ℂ) * y).im = 0 := by simp [mul_im, hU _ hy]
    have hi₂ : ((t : ℂ) * z).im = 0 := by simp [mul_im, hU _ hz]
    rw [Complex.real_smul, mul_add, mul_left_comm (t : ℂ) q z] at he
    obtain ⟨h₁', h₂'⟩ := components_unique hq (hU _ h₁) (hU _ h₂) hi₁ hi₂ he
    exact ⟨h₁' ▸ h₁, h₂' ▸ h₂⟩
  have hnz : ∃ w : ℂ, w ≠ 0 ∧
      ∀ t : ℝ, (t : ℂ) ∈ cyclotomicField N → (t : ℂ) * w ∈ U := by
    by_cases h : y = 0
    · refine ⟨z, ?_, fun _ ht ↦ (hmul _ ht).2⟩
      intro hz₀
      exact hx₀ (by simp [h, f, hz₀])
    · exact ⟨y, h, fun _ ht ↦ (hmul _ ht).1⟩
  obtain ⟨w, hw, hwU⟩ := hnz
  let A := (realField N).toSubmodule
  let g := LinearMap.mulRight ℚ w
  have hg : Function.Injective g := mul_left_injective₀ hw
  have hgU : A.map g ≤ U := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t, rfl⟩ := ht.2
    exact hwU t ht.1
  have hA : Module.finrank ℚ A = 3 := finrank_realField hN hd
  have hle := Submodule.finrank_mono hgU
  rw [← (A.equivMapOfInjective g hg).finrank_eq, hA, hdim] at hle
  omega

/-- The span of 1, the primitive rotation, its real trace and their product
is a dense rank-four example with no full real cubic line. -/
theorem exists_dense_rank_four {N : ℕ} (hN : 3 ≤ N) (hd : N.totient = 6) :
    ∃ S : Finset ℂ, (∀ x ∈ S, ∃ H, CyclotomicSize N H x) ∧
      Module.finrank ℚ (span ℚ (S : Set ℂ)) = 4 ∧ Dense (span ℤ (S : Set ℂ) : Set ℂ) ∧
      ¬ Line N (span ℚ (S : Set ℂ)) := by
  classical
  let q := Letter.factor N .a
  let a := 2 * q.re
  let S : Finset ℂ := {1, (a : ℂ), q, a • q}
  have hq : CyclotomicSize N 1 q := by simpa using CyclotomicSize.factor_pow (n := N) (by omega) 1
  have ha : CyclotomicSize N 2 (a : ℂ) := by
    change CyclotomicSize N 2 ((2 * q.re : ℝ) : ℂ)
    rw [← Complex.add_conj]
    simpa only [one_add_one_eq_two] using hq.add hq.conj
  have hcoeff : (S : Set ℂ) = {1, (a : ℂ), q, a • q} := by simp [S]
  refine ⟨S, fun x hx ↦ ?_, ?_⟩
  · have hx' : x ∈ (S : Set ℂ) := hx
    rw [hcoeff] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact ⟨1, CyclotomicSize.one N⟩
    · exact ⟨2, ha⟩
    · exact ⟨1, hq⟩
    · exact ⟨_, ha.mul hq⟩
  · rw [hcoeff]
    have hI : Irrational a := irrational_two_mul_re_factor (by omega)
    have him : q.im ≠ 0 := im_factor_a_ne_zero hN
    have h := rank_four_and_no_line hN hd hI him
    exact ⟨h.1, dense_span_four hI him, h.2⟩

end TDCSG.CriticalRadius.Sturmian.CubicRank
