/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import TDCSG.CriticalRadius.EnclosingDisk

/-!
# Algebraic contacts of the enclosing disk

The radius of a circle through three distinct algebraic points is algebraic. An antipodal pair
of algebraic points also suffices. These give criteria for algebraicity of a critical radius.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

private theorem isAlgebraic_conj {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (conj z) :=
  hz.algHom (conjAe.restrictScalars ℚ).toAlgHom

/-- The distance between two algebraic points in the complex plane is algebraic. -/
theorem isAlgebraic_dist {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (dist a b) := by
  rw [dist_eq_norm]
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  apply (isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).1
  change IsAlgebraic ℚ (((‖a - b‖ ^ 2 : ℝ) : ℂ))
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  exact (ha.sub hb).mul (isAlgebraic_conj (ha.sub hb))

/-- The radius of a circle with an antipodal pair of algebraic points is algebraic. -/
theorem isAlgebraic_radius_of_antipodal {a b p : ℂ} {r : ℝ} (ha : IsAlgebraic ℚ a)
    (hb : IsAlgebraic ℚ b) (hap : a ∈ sphere p r) (h : a + b = 2 * p) : IsAlgebraic ℚ r := by
  have hp : p = (a + b) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    linear_combination -h
  have hpalg : IsAlgebraic ℚ p := by
    rw [hp, div_eq_mul_inv]
    exact (ha.add hb).mul (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2).inv
  rw [← mem_sphere.1 hap]
  exact isAlgebraic_dist ha hpalg

/-- The center of a circle through three distinct algebraic points is algebraic. -/
theorem isAlgebraic_center_of_three_points {a b c p : ℂ} {r : ℝ} (ha : IsAlgebraic ℚ a)
    (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hap : a ∈ sphere p r) (hbp : b ∈ sphere p r) (hcp : c ∈ sphere p r) : IsAlgebraic ℚ p := by
  let d := b - a
  let x := (p - a) / d
  let z := (c - a) / d
  have hd : d ≠ 0 := sub_ne_zero.2 hab.symm
  have hz0 : z ≠ 0 := div_ne_zero (sub_ne_zero.2 hac.symm) hd
  have hz1 : z ≠ 1 := by
    intro h
    have heq : c - a = d := by
      simpa [one_mul] using (div_eq_iff hd).1 h
    exact hbc (sub_left_inj.1 heq).symm
  have hdist (w : ℂ) (hw : w ∈ sphere p r) : ‖(p - w) / d‖ = ‖x‖ := by
    simp only [x, norm_div, ← dist_eq_norm]
    rw [dist_comm p a, dist_comm p w, mem_sphere.1 hap, mem_sphere.1 hw]
  have hx1 : ‖x - 1‖ = ‖x‖ := by
    rw [show x - 1 = (p - b) / d by dsimp [x, d]; field_simp; ring]
    exact hdist b hbp
  have hxz : ‖x - z‖ = ‖x‖ := by
    rw [show x - z = (p - c) / d by dsimp [x, z]; ring]
    exact hdist c hcp
  have hlin (w : ℂ) (hw : ‖x - w‖ = ‖x‖) : x * conj w + conj x * w = w * conj w := by
    have heq : (x - w) * conj (x - w) = x * conj x := by
      rw [Complex.mul_conj', Complex.mul_conj', hw]
    rw [map_sub] at heq
    linear_combination -heq
  have h1 : x + conj x = 1 := by simpa using hlin 1 hx1
  have hz := hlin z hxz
  have hzc : conj z ≠ z := by
    intro h
    rw [h] at hz
    have heq : z * z = z * 1 := by linear_combination z * h1 - hz
    exact hz1 (mul_left_cancel₀ hz0 heq)
  have hx : x = (z * conj z - z) / (conj z - z) := by
    apply (eq_div_iff (sub_ne_zero.2 hzc)).2
    linear_combination hz - z * h1
  have hdalg := hb.sub ha
  have hzalg : IsAlgebraic ℚ z := (hc.sub ha).mul hdalg.inv
  have hcalg := isAlgebraic_conj hzalg
  have hxalg : IsAlgebraic ℚ x := by
    rw [hx, div_eq_mul_inv]
    exact ((hzalg.mul hcalg).sub hzalg).mul (hcalg.sub hzalg).inv
  have hp : p = x * d + a := by simp [x, div_mul_cancel₀ _ hd]
  exact hp ▸ (hxalg.mul hdalg).add ha

/-- The radius of a circle through three distinct algebraic points is algebraic. -/
theorem isAlgebraic_radius_of_three_points {a b c p : ℂ} {r : ℝ} (ha : IsAlgebraic ℚ a)
    (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hap : a ∈ sphere p r) (hbp : b ∈ sphere p r) (hcp : c ∈ sphere p r) : IsAlgebraic ℚ r := by
  rw [← mem_sphere.1 hap]
  exact isAlgebraic_dist ha (isAlgebraic_center_of_three_points ha hb hc hab hac hbc hap hbp hcp)

private theorem exists_lt_radius_of_subset_ball {K : Set ℂ} {p : ℂ} {r : ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ ball p r) :
    ∃ s < r, K ⊆ closedBall p s := by
  obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn hne
    (continuous_id.dist (continuous_const (y := p))).continuousOn
  exact ⟨dist a p, mem_ball.1 (hsub ha), fun _ hb ↦ hmax hb⟩

private theorem exists_lt_radius_of_contacts_subset_ball {K : Set ℂ} {p q : ℂ} {r : ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ closedBall p r)
    (hq : K ∩ sphere p r ⊆ ball q r) : ∃ s < r, ∃ m : ℂ, K ⊆ closedBall m s := by
  let T := K \ ball q r
  by_cases hT : T.Nonempty
  · have hTc : IsCompact T := hK.inter_right isOpen_ball.isClosed_compl
    have hTsub : T ⊆ ball p r := by
      intro z hz
      have hb := mem_closedBall.1 (hsub hz.1)
      exact mem_ball.2 (hb.lt_of_ne fun heq ↦ hz.2 (hq ⟨hz.1, mem_sphere.2 heq⟩))
    obtain ⟨d, hdr, hd⟩ := exists_lt_radius_of_subset_ball hTc hT hTsub
    let t := min (1 / 2 : ℝ) ((r - d) / (dist p q + 1))
    have hden : 0 < dist p q + 1 := by positivity
    have ht : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.2 hdr) hden)
    have ht' : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htd : t * dist p q < r - d := by
      have hle := (le_div_iff₀ hden).1 (min_le_right (1 / 2 : ℝ) ((r - d) / (dist p q + 1)))
      change t * (dist p q + 1) ≤ r - d at hle
      linarith only [hle, ht]
    let m := AffineMap.lineMap p q t
    have hsubm : K ⊆ ball m r := by
      intro z hz
      by_cases hzq : z ∈ ball q r
      · have hzp := mem_closedBall.1 (hsub hz)
        have hlex : z - m = (1 - t) • (z - p) + t • (z - q) := by
          rw [show m = _ from AffineMap.lineMap_apply_module p q t]
          module
        rw [mem_ball, dist_eq_norm, hlex]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht'.le),
          Real.norm_of_nonneg ht.le, ← dist_eq_norm, ← dist_eq_norm]
        calc
          (1 - t) * dist z p + t * dist z q ≤ (1 - t) * r + t * dist z q := by gcongr
          _ < (1 - t) * r + t * r := by gcongr; exact mem_ball.1 hzq
          _ = r := by ring
      · have hzp := mem_closedBall.1 (hd ⟨hz, hzq⟩)
        have hpm : dist p m = t * dist p q := by
          rw [show m = _ from rfl, dist_left_lineMap, Real.norm_of_nonneg ht.le]
        exact mem_ball.2 ((dist_triangle z p m).trans_lt (by linarith only [hzp, hpm, htd]))
    obtain ⟨s, hs, hsm⟩ := exists_lt_radius_of_subset_ball hK hne hsubm
    exact ⟨s, hs, m, hsm⟩
  · have hsubq : K ⊆ ball q r := fun z hz ↦ by
      by_contra h
      exact hT ⟨z, hz, h⟩
    obtain ⟨s, hs, hsq⟩ := exists_lt_radius_of_subset_ball hK hne hsubq
    exact ⟨s, hs, q, hsq⟩

private theorem left_mem_ball_midpoint_of_not_antipodal {a b p : ℂ} {r : ℝ}
    (ha : a ∈ sphere p r) (hb : b ∈ sphere p r) (h : a + b ≠ 2 * p) :
    a ∈ ball (midpoint ℝ a b) r := by
  have hne : a - p ≠ p - b := fun heq ↦ h (by linear_combination heq)
  have hap : ‖a - p‖ ≤ r := by rw [← dist_eq_norm, mem_sphere.1 ha]
  have hpb : ‖p - b‖ ≤ r := by rw [← dist_eq_norm, dist_comm, mem_sphere.1 hb]
  rw [mem_ball, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv, ← one_div,
    show a - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (a - p) + (1 / 2 : ℝ) • (p - b) by
      module]
  exact norm_combo_lt_of_ne hap hpb hne (by norm_num) (by norm_num) (by norm_num)

/-- If all contacts of a minimum enclosing circle of a compact set are algebraic, its radius
is algebraic. -/
theorem isAlgebraic_of_isLeast_enclosing_radius {K : Set ℂ} {p : ℂ} {r : ℝ}
    (hK : IsCompact K) (hsub : K ⊆ closedBall p r)
    (hleast : IsLeast {s : ℝ | ∃ q : ℂ, K ⊆ closedBall q s} r)
    (halg : ∀ a ∈ K ∩ sphere p r, IsAlgebraic ℚ a) : IsAlgebraic ℚ r := by
  classical
  by_contra hr
  have hnK : K.Nonempty := by
    by_contra h
    have he : K = ∅ := not_nonempty_iff_eq_empty.mp h
    have hsub' : K ⊆ closedBall p (r - 1) := by rw [he]; exact empty_subset _
    have hle : r ≤ r - 1 := hleast.2 ⟨p, hsub'⟩
    linarith
  have hshrink {q : ℂ} (hq : K ∩ sphere p r ⊆ ball q r) : False := by
    obtain ⟨s, hs, m, hsm⟩ := exists_lt_radius_of_contacts_subset_ball hK hnK hsub hq
    exact hs.not_ge (hleast.2 ⟨m, hsm⟩)
  have hC : (K ∩ sphere p r).Nonempty := by
    by_contra h
    exact hshrink (q := p) (by rw [not_nonempty_iff_eq_empty.mp h]; exact empty_subset _)
  obtain ⟨a, ha⟩ := hC
  by_cases hsecond : ∃ b ∈ K ∩ sphere p r, b ≠ a
  · obtain ⟨b, hb, hab⟩ := hsecond
    have hnot : a + b ≠ 2 * p := fun heq ↦
      hr (isAlgebraic_radius_of_antipodal (halg a ha) (halg b hb) ha.2 heq)
    have hleft := left_mem_ball_midpoint_of_not_antipodal ha.2 hb.2 hnot
    have hright : b ∈ ball (midpoint ℝ a b) r := by
      rw [mem_ball, ← dist_left_midpoint_eq_dist_right_midpoint]
      exact mem_ball.1 hleft
    apply hshrink (q := midpoint ℝ a b)
    intro c hc
    by_cases hca : c = a
    · simpa only [hca] using hleft
    by_cases hcb : c = b
    · simpa only [hcb] using hright
    exact (hr (isAlgebraic_radius_of_three_points (halg a ha) (halg b hb) (halg c hc)
      hab.symm (Ne.symm hca) (Ne.symm hcb) ha.2 hb.2 hc.2)).elim
  · apply hshrink (q := a)
    intro b hb
    have hba : b = a := not_not.mp (fun hba ↦ hsecond ⟨b, hb, hba⟩)
    rw [hba]
    have hrne : r ≠ 0 := fun h ↦ hr (h.symm ▸ isAlgebraic_zero)
    have hrpos : 0 < r := (nonneg_of_mem_sphere ha.2).lt_of_ne hrne.symm
    exact mem_ball_self hrpos

/-- If the radius of an infinite orbit at the critical radius is transcendental, the closure
of its pulled-back centers contains a transcendental point on the enclosing circle. -/
theorem exists_not_isAlgebraic_mem_closure_activeCenters_sphere {n : ℕ} {p : ℂ} (hn : n ≠ 0)
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ a ∈ closure (activeCenters n (criticalRadius n) p) ∩ sphere p (criticalRadius n),
      ¬ IsAlgebraic ℚ a := by
  classical
  let r := criticalRadius n
  let K := closure (activeCenters n r p)
  have hsub : K ⊆ closedBall p r :=
    closure_minimal (activeCenters_subset_closedBall hn) isClosed_closedBall
  have hK : IsCompact K := (isCompact_closedBall p r).of_isClosed_subset isClosed_closure hsub
  have hleast : IsLeast {s : ℝ | ∃ q : ℂ, K ⊆ closedBall q s} r := ⟨⟨p, hsub⟩,
    fun _ ⟨q, hq⟩ ↦ (isLeast_enclosing_radius_activeCenters hp).2 ⟨q, subset_closure.trans hq⟩⟩
  by_contra h
  exact hr (isAlgebraic_of_isLeast_enclosing_radius hK hsub hleast fun a ha ↦
    not_not.mp fun ha' ↦ h ⟨a, ha, ha'⟩)

end TDCSG.CriticalRadius

end
