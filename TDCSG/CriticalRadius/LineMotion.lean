/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineContacts

/-!
# Simultaneous strict activity on a moved line

At a transcendental radius, a finite family of weakly active tests with algebraic centres
and nonvertical contacts can be made strictly active on a single horizontal line. The
reparametrization of the phases preserves algebraic offsets from any specified phase.
-/

@[expose] public section

open Complex Filter Set
open scoped Topology

namespace TDCSG.CriticalRadius

private theorem eventually_dist_linePoint_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a : ℂ} {r : ℝ} (h : dist (linePoint (f 0) (g 0)) a < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (linePoint (f t) (g t)) a < r := by
  have hc := (continuous_linePoint.comp (hf.prodMk hg)).dist (continuous_const (y := a))
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const h)

private theorem exists_strict_of_one_side {F : Set ℂ} (hF : F.Finite) {x y r e : ℝ}
    (he : e ≠ 0) (hC : ∀ a ∈ F, dist (linePoint x y) a ≤ r)
    (hside : ∀ a ∈ F, dist (linePoint x y) a = r → 0 < e * (a.re - x)) :
    ∃ u, ∀ a ∈ F, dist (linePoint u y) a < r := by
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ F, dist (linePoint (x + t * e) y) a < r := by
    refine hF.eventually_all.2 fun a ha ↦ ?_
    rcases (hC a ha).lt_or_eq with hlt | hEq
    · exact eventually_dist_linePoint_lt (continuous_const.add (continuous_id.mul continuous_const))
        continuous_const (by simpa using hlt)
    · have he₂ := sq_pos_of_ne_zero he
      have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 2 * (e * (a.re - x)) / e ^ 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (mul_pos (by norm_num) (hside a ha hEq)) he₂))
      filter_upwards [hbound, self_mem_nhdsWithin] with t ht ht₀
      have htd := (lt_div_iff₀ he₂).1 ht
      have hdiff : (x + t * e - a.re) ^ 2 - (x - a.re) ^ 2 =
          t * (t * e ^ 2 - 2 * (e * (a.re - x))) := by ring
      rw [← hEq, ← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_linePoint_sq, dist_linePoint_sq]
      linarith only [hdiff, mul_neg_of_pos_of_neg (mem_Ioi.1 ht₀) (sub_neg.2 htd)]
  obtain ⟨t, ht⟩ := hnear.exists
  exact ⟨x + t * e, ht⟩

/-- At a phase with no vertical contact, a finite set of weakly active centres becomes
strictly active at a phase on each sufficiently close line in the movable direction. -/
theorem Movable.eventually_exists_dist_lt_of_nonvertical {S : Set ℂ} {x y r d : ℝ}
    (h : Movable S y r d) {F : Set ℂ} (hfin : F.Finite) (hFS : F ⊆ S)
    (hC : ∀ a ∈ F, dist (linePoint x y) a ≤ r)
    (hNV : ∀ a ∈ F, dist (linePoint x y) a = r → a.re ≠ x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u, ∀ a ∈ F, dist (linePoint u (y + t * d)) a < r := by
  have hheight : Continuous (fun t : ℝ ↦ y + t * d) :=
    continuous_const.add (continuous_id.mul continuous_const)
  by_cases hpair : ∃ a ∈ F, ∃ b ∈ F, a.re < x ∧ x < b.re ∧
      dist (linePoint x y) a = r ∧ dist (linePoint x y) b = r
  · obtain ⟨a, ha, b, hb, hax, hxb, hda, hdb⟩ := hpair
    have hab := (hax.trans hxb).ne
    have hab' : a ≠ b := fun e ↦ hab (congrArg Complex.re e)
    have hd := h.opposing x (hFS ha) (hFS hb) hax hxb hda hdb
    let u (t : ℝ) := bisectorRe a b (y + t * d)
    have hu : Continuous u := by
      unfold u bisectorRe
      fun_prop
    have hu₀ : u 0 = x := by
      simpa [u] using ((dist_eq_iff_eq_bisectorRe hab).1 (hda.trans hdb.symm)).symm
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * d ^ 2 < d * (a.im + b.im - 2 * y) := by
      refine nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
        continuousAt_const ?_)
      simpa using hd
    have hcontacts : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        dist (linePoint (u t) (y + t * d)) a < r ∧ dist (linePoint (u t) (y + t * d)) b < r := by
      filter_upwards [hbound, self_mem_nhdsWithin] with t htd ht
      have hlt := dist_linePoint_bisectorRe_lt_of_contacts hab hda hdb (mem_Ioi.1 ht) htd
      have hEq : dist (linePoint (u t) (y + t * d)) a = dist (linePoint (u t) (y + t * d)) b :=
        (dist_eq_iff_eq_bisectorRe hab).2 rfl
      exact ⟨hlt, hEq ▸ hlt⟩
    have hinterior : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c ∈ F, dist (linePoint x y) c < r →
        dist (linePoint (u t) (y + t * d)) c < r := by
      refine hfin.eventually_all.2 fun c _ ↦ ?_
      by_cases hc : dist (linePoint x y) c < r
      · exact (eventually_dist_linePoint_lt hu hheight (by simpa [hu₀] using hc)).mono
          fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hc h).elim
    filter_upwards [hcontacts, hinterior] with t ht hkeep
    refine ⟨u t, fun c hc ↦ ?_⟩
    rcases (hC c hc).lt_or_eq with hlt | hEq
    · exact hkeep c hc hlt
    · rcases h.eq_or_eq_of_contacts x (hFS ha) (hFS hb) (hFS hc) hab' hda hdb hEq with rfl | rfl
      · exact ht.1
      · exact ht.2
  · obtain ⟨u, hu⟩ : ∃ u, ∀ a ∈ F, dist (linePoint u y) a < r := by
      by_cases hleft : ∃ a ∈ F, a.re < x ∧ dist (linePoint x y) a = r
      · obtain ⟨a, ha, hax, hda⟩ := hleft
        refine exists_strict_of_one_side hfin (by norm_num : (-1 : ℝ) ≠ 0) hC fun b hb hdb ↦ ?_
        have hbx := lt_of_le_of_ne (le_of_not_gt fun hxb ↦
          hpair ⟨a, ha, b, hb, hax, hxb, hda, hdb⟩) (hNV b hb hdb)
        simpa only [neg_one_mul, neg_sub] using sub_pos.2 hbx
      · refine exists_strict_of_one_side hfin one_ne_zero hC fun b hb hdb ↦ ?_
        have hxb := lt_of_le_of_ne (le_of_not_gt fun hbx ↦
          hleft ⟨b, hb, hbx, hdb⟩) (hNV b hb hdb).symm
        simpa only [one_mul] using sub_pos.2 hxb
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ F, dist (linePoint u (y + t * d)) a < r :=
      hfin.eventually_all.2 fun a ha ↦
        eventually_dist_linePoint_lt continuous_const hheight (by simpa using hu a ha)
    exact hnear.mono fun _ ht ↦ ⟨u, ht⟩

private theorem dist_linePoint_add_re (x y u : ℝ) (a : ℂ) :
    dist (linePoint (x + u) y) a = dist (linePoint x y) (a - (u : ℂ)) := by
  rw [← dist_sub_right (linePoint (x + u) y) a (u : ℂ),
    linePoint_sub_of_im_eq_zero _ _ (ofReal_im u), ofReal_re, add_sub_cancel_right]

/-- Finitely many weakly active tests with nonvertical contacts at a transcendental radius
can be satisfied at a smaller radius on a horizontal line, preserving all algebraic offsets
from the specified phase. -/
theorem exists_strict_line_reparametrization {y r : ℝ} (hr : ¬ IsAlgebraic ℚ r) (x₀ : ℝ)
    {T : Set (ℝ × ℂ)} (hfin : T.Finite) (halg : ∀ p ∈ T, IsAlgebraic ℚ p.2)
    (hactive : ∀ p ∈ T, dist (linePoint p.1 y) p.2 ≤ r)
    (hnv : ∀ p ∈ T, dist (linePoint p.1 y) p.2 = r → p.2.re ≠ p.1) :
    ∃ s < r, ∃ (y' : ℝ) (f : ℝ → ℝ),
      (∀ u : ℝ, IsAlgebraic ℚ u → f (x₀ + u) = f x₀ + u) ∧
      ∀ p ∈ T, dist (linePoint (f p.1) y') p.2 ≤ s := by
  classical
  let S : Set ℂ := {a | IsAlgebraic ℚ a}
  obtain ⟨d, hd⟩ := exists_movable_of_not_isAlgebraic (S := S) (fun _ ha ↦ ha) hr y
  -- Bring the tests at algebraic offsets back to the reference phase.
  let shift (x : ℝ) := if IsAlgebraic ℚ (x - x₀) then x - x₀ else 0
  let base (x : ℝ) := x - shift x
  let centre (p : ℝ × ℂ) := p.2 - (shift p.1 : ℂ)
  let X := (fun p : ℝ × ℂ ↦ base p.1) '' T
  let F (z : ℝ) := centre '' (T ∩ {p | base p.1 = z})
  have hshift (x : ℝ) : IsAlgebraic ℚ (shift x) := by
    by_cases hx : IsAlgebraic ℚ (x - x₀)
    · simp [shift, hx]
    · simp [shift, hx, isAlgebraic_zero]
  have hdist (p : ℝ × ℂ) :
      dist (linePoint (base p.1) y) (centre p) = dist (linePoint p.1 y) p.2 := by
    simpa only [base, sub_add_cancel] using
      (dist_linePoint_add_re (base p.1) y (shift p.1) p.2).symm
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ X,
      ∃ u, ∀ a ∈ F z, dist (linePoint u (y + t * d)) a < r := by
    refine (hfin.image _).eventually_all.2 fun z _ ↦
      hd.eventually_exists_dist_lt_of_nonvertical (x := z) ((hfin.inter_of_left _).image _) ?_ ?_ ?_
    · rintro a ⟨p, hp, rfl⟩
      have hcast := (isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).2 (hshift p.1)
      exact (halg p hp.1).sub hcast
    · rintro a ⟨p, ⟨hp, hz⟩, rfl⟩
      rw [← hz, hdist]
      exact hactive p hp
    · rintro a ⟨p, ⟨hp, hz⟩, rfl⟩ ha
      rw [← hz, hdist] at ha
      rw [← hz]
      change (p.2 - (shift p.1 : ℂ)).re ≠ p.1 - shift p.1
      simpa only [sub_re, ofReal_re, ne_eq, sub_left_inj] using hnv p hp ha
  obtain ⟨t, ht⟩ := hnear.exists
  let v (z : ℝ) := if hz : z ∈ X then (ht z hz).choose else z
  let f (x : ℝ) := v (base x) + shift x
  let y' := y + t * d
  have hf (u : ℝ) (hu : IsAlgebraic ℚ u) : f (x₀ + u) = f x₀ + u := by
    have heq : x₀ + u - x₀ = u := add_sub_cancel_left x₀ u
    simp [f, base, shift, heq, hu, isAlgebraic_zero]
  have hstrict (p : ℝ × ℂ) (hp : p ∈ T) : dist (linePoint (f p.1) y') p.2 < r := by
    have hz : base p.1 ∈ X := mem_image_of_mem _ hp
    have ha : centre p ∈ F (base p.1) := mem_image_of_mem _ ⟨hp, rfl⟩
    change dist (linePoint (v (base p.1) + shift p.1) y') p.2 < r
    rw [dist_linePoint_add_re]
    simpa only [v, dite_eq_left hz] using (ht _ hz).choose_spec _ ha
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp, hmax⟩ := T.exists_max_image (fun p ↦ dist (linePoint (f p.1) y') p.2) hfin hT
    exact ⟨_, hstrict p hp, y', f, hf, hmax⟩
  · exact ⟨r - 1, sub_lt_self _ zero_lt_one, y', f, hf, fun p hp ↦ (hT ⟨p, hp⟩).elim⟩

end TDCSG.CriticalRadius
