/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalStrict
public import TDCSG.CriticalRadius.RestrictedLines
public import TDCSG.Family.FrameEndpoints
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Order.Interval.Set.Infinite
import TDCSG.CriticalRadius.LineDichotomy
import TDCSG.Family.FrameReturnTube
import TDCSG.Family.SegmentLine

/-!
# Segments in minimal strict sets covered by lines

At a boundary-free seed outside the countably many isolated incidences of frame images
with the covering lines, each reachable frame sends the seed line to a covering line.
The corresponding transverse frame coordinates are finite, so all sufficiently short
shifts are collinear and the strict orbit closure contains a nontrivial segment.
-/

public section

open Complex Metric Polynomial Set TDCSG.Family

namespace TDCSG.CriticalRadius

private theorem exists_parallel_of_two_frame_points {l m : ℂ × ℂ} {u b x y : ℂ}
    (hu : u ≠ 0) (hxy : x ≠ y)
    (hx : x ∈ realAffineLine l) (hy : y ∈ realAffineLine l)
    (hmx : u * x + b ∈ realAffineLine m) (hmy : u * y + b ∈ realAffineLine m) :
    ∃ a : ℝ, m.2 = (a : ℂ) * (u * l.2) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  obtain ⟨a, ha⟩ := hmx
  obtain ⟨c, hc⟩ := hmy
  have hac : a ≠ c := by
    intro he
    rw [he] at ha
    exact hxy (mul_left_cancel₀ hu (add_right_cancel (ha.symm.trans hc)))
  have he : ((a - c : ℝ) : ℂ) * m.2 = ((s - t : ℝ) : ℂ) * (u * l.2) := by
    rw [ofReal_sub, ofReal_sub]
    linear_combination ha - hc - u * (hs - ht)
  refine ⟨(s - t) / (a - c), ?_⟩
  rw [ofReal_div, div_mul_eq_mul_div]
  exact (eq_div_iff (ofReal_ne_zero.mpr (sub_ne_zero.mpr hac))).mpr
    ((mul_comm _ _).trans he)

private theorem exists_countable_exceptional_incidence_set (T : Finset (ℂ × ℂ)) :
    ∃ B : Set ℂ, B.Countable ∧
      ∀ l ∈ T, ∀ m ∈ T, ∀ u b : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ b →
        ∀ x ∉ B, x ∈ realAffineLine l → u * x + b ∈ realAffineLine m →
          ∃ y ∈ realAffineLine l, u * y + b ∈ realAffineLine m ∧ x ≠ y := by
  classical
  let A : Set ℂ := {z | IsAlgebraic ℚ z}
  let incidence (i : (ℂ × ℂ) × (ℂ × ℂ) × ℂ × ℂ) : Set ℂ :=
    {x ∈ realAffineLine i.1 | i.2.2.1 * x + i.2.2.2 ∈ realAffineLine i.2.1}
  let J : Set ((ℂ × ℂ) × (ℂ × ℂ) × ℂ × ℂ) :=
    {i ∈ (T : Set (ℂ × ℂ)) ×ˢ (T : Set (ℂ × ℂ)) ×ˢ A ×ˢ A |
      (incidence i).Subsingleton}
  have hA : A.Countable := Algebraic.countable ℚ ℂ
  have hJ : J.Countable :=
    (T.finite_toSet.countable.prod (T.finite_toSet.countable.prod (hA.prod hA))).mono
      (fun _ hi ↦ hi.1)
  let B := ⋃ i ∈ J, incidence i
  refine ⟨B, hJ.biUnion (fun _ hi ↦ hi.2.countable), ?_⟩
  intro l hl m hm u b hu hb x hx hxl hxm
  by_contra! h
  let i := (l, m, u, b)
  have hi : (incidence i).Subsingleton := fun y hy z hz ↦
    (h y hy.1 hy.2).symm.trans (h z hz.1 hz.2)
  exact hx (mem_iUnion₂.2 ⟨i, ⟨⟨hl, hm, hu, hb⟩, hi⟩, hxl, hxm⟩)

private theorem determinant_eq_zero_of_im_div_eq_zero {v w V : ℂ} (hV : V ≠ 0)
    (hv : (v / V).im = 0) (hw : (w / V).im = 0) : determinant v w = 0 := by
  have hreal (z : ℂ) (hz : (z / V).im = 0) : ((z / V).re : ℂ) * V = z := by
    have he : ((z / V).re : ℂ) = z / V := by
      simpa only [hz, ofReal_zero, zero_mul, add_zero] using re_add_im (z / V)
    rw [he, div_mul_cancel₀ _ hV]
  rw [← hreal v hv, ← hreal w hw]
  simp only [determinant, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

/-- A minimal strict set covered by finitely many lines has a boundary-free seed
whose sufficiently short shifts are collinear. -/
theorem IsMinimalStrictSet.exists_not_hasSmallFrameBasis_of_coveredByLines
    {n : ℕ} {r : ℝ} {K : Set ℂ}
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K) :
    ∃ x ∈ K, Disjoint (orbit n n r r x) (diskBoundary r) ∧ ¬ HasSmallFrameBasis n r x := by
  classical
  obtain ⟨T, hT⟩ := hline
  obtain ⟨B, hB, hinc⟩ := exists_countable_exceptional_incidence_set T
  obtain ⟨x, hx, hxB, hfree⟩ := hK.exists_boundary_free hB
  have hn := hK.order_ne_zero
  have horbit : orbit n n r r x ⊆ K := by
    rw [← strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hfree]
    exact hK.invariant x hx
  obtain ⟨l, hl, t, ht⟩ := hT x hx
  have hxl : x ∈ realAffineLine l := ⟨t, ht.symm⟩
  obtain ⟨y, hyl, -, hxy⟩ := hinc l hl l hl 1 0 isAlgebraic_one isAlgebraic_zero
    x hxB hxl (by simpa using hxl)
  let V := l.2
  have hV : V ≠ 0 := by
    rintro h
    obtain ⟨s, hs⟩ := hyl
    exact hxy ((by simpa [V, h] using ht : x = l.1).trans (by simpa [V, h] using hs))
  let U : Finset ℂ := nthRootsFinset n (1 : ℂ)
  let H : Set ℝ := (fun i : ℂ × (ℂ × ℂ) ↦ (i.2.1 / (i.1 * V)).im) ''
    ((U : Set ℂ) ×ˢ (T : Set (ℂ × ℂ)))
  have hH : H.Finite := (U.finite_toSet.prod T.finite_toSet).image _
  have hcoord {u b : ℂ} (hf : ReachableFrame n r x (u, b)) : ((u * x + b) / (u * V)).im ∈ H := by
    have hu : u ∈ U := (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (hf.pow_fst_eq_one hn)
    have hu₀ := ne_zero_of_mem_nthRootsFinset one_ne_zero hu
    obtain ⟨m, hm, a, ha⟩ := hT _ (horbit hf.eval_mem_orbit)
    have hmx : u * x + b ∈ realAffineLine m := ⟨a, ha.symm⟩
    obtain ⟨z, hz, hmz, hxz⟩ := hinc l hl m hm u b
      (isAlgebraic_of_pow_eq_one hn (hf.pow_fst_eq_one hn)) (hf.isAlgebraic_snd hn) x hxB hxl hmx
    obtain ⟨c, hc⟩ := exists_parallel_of_two_frame_points hu₀ hxz hxl hz hmx hmz
    refine ⟨(u, m), ⟨hu, hm⟩, ?_⟩
    change (m.1 / (u * V)).im = ((u * x + b) / (u * V)).im
    change m.2 = (c : ℂ) * (u * V) at hc
    rw [ha, hc, add_div, ← mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hu₀ hV),
      ← ofReal_mul, add_im, ofReal_im, add_zero]
  let D : Set ℝ := (fun i : ℝ × ℝ ↦ i.1 - i.2) '' (H ×ˢ H) \ {0}
  have hD : IsClosed D := (((hH.prod hH).image _).subset (sdiff_subset (t := {0}))).isClosed
  let W : Set ℂ := ((fun v : ℂ ↦ (v / V).im) ⁻¹' D)ᶜ
  have hW : IsOpen W := (hD.preimage (continuous_im.comp (continuous_id.div_const V))).isOpen_compl
  have hzero : 0 ∈ W := by simp [W, D]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW 0 hzero
  have hshort (v : ℂ) (hv : FrameShift n r x v) (hsmall : ‖v‖ < ε) : (v / V).im = 0 := by
    obtain ⟨u, b, hf, hg⟩ := hv
    have hu : u ≠ 0 := ne_zero_of_mem_nthRootsFinset one_ne_zero
      ((mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (hf.pow_fst_eq_one hn))
    have heq : (u * x + (b + u * v)) / (u * V) - (u * x + b) / (u * V) = v / V := by
      field_simp
      ring
    by_contra hne
    have hvD : (v / V).im ∈ D :=
      ⟨⟨(((u * x + (b + u * v)) / (u * V)).im, ((u * x + b) / (u * V)).im),
        ⟨hcoord hg, hcoord hf⟩, by simp only [← sub_im, heq]⟩, hne⟩
    exact hball (by simpa using hsmall) hvD
  refine ⟨x, hx, hfree, fun hbase ↦ ?_⟩
  obtain ⟨v, w, hv, hw, hnorm, hdet⟩ := hbase ε hε
  exact hdet (determinant_eq_zero_of_im_div_eq_zero hV
    (hshort v hv (lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) hnorm))
    (hshort w hw (lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hnorm)))

/-- A minimal strict set covered by finitely many lines contains a nontrivial segment. -/
theorem IsMinimalStrictSet.exists_segment_of_coveredByLines {n : ℕ} {r : ℝ} {K : Set ℂ}
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K) :
    ∃ p q : ℂ, p ≠ q ∧ segment ℝ p q ⊆ K := by
  obtain ⟨x, hx, hfree, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  have hn := hK.order_ne_zero
  have hsub : orbit n n r r x ⊆ K := by
    rw [← strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hfree]
    exact hK.invariant x hx
  obtain ⟨p, q, u, hpq, -, hsegment⟩ :=
    exists_segment_frameEndpoints_of_not_hasSmallFrameBasis hn (hK.infinite x hx) hbase
  exact ⟨p, q, hpq, hsegment.trans (closure_minimal
    (inter_subset_left.trans ((frameEndpoints_subset_orbit hn).trans hsub)) hK.compact.isClosed)⟩

private theorem realAffineLine_subset_of_two_points {l m : ℂ × ℂ} {x y : ℂ} (hxy : x ≠ y)
    (hx : x ∈ realAffineLine l ∩ realAffineLine m)
    (hy : y ∈ realAffineLine l ∩ realAffineLine m) :
    realAffineLine m ⊆ realAffineLine l := by
  obtain ⟨d, hd⟩ := exists_parallel_of_two_frame_points (u := 1) (b := 0) one_ne_zero
    hxy hx.1 hy.1 (by simpa using hx.2) (by simpa using hy.2)
  rw [one_mul] at hd
  obtain ⟨t, ht⟩ := hx.1
  obtain ⟨w, hw⟩ := hx.2
  rintro z ⟨s, hs⟩
  refine ⟨t + (s - w) * d, ?_⟩
  change l.1 + ((t + (s - w) * d : ℝ) : ℂ) * l.2 = z
  rw [ofReal_add, ofReal_mul, ofReal_sub]
  linear_combination hs + ht - hw - ((s : ℂ) - w) * hd

/-- In a set covered by finitely many lines, every nontrivial segment contained in
the set contains a nonempty relatively open part of it. -/
theorem CoveredByLines.exists_segment_patch {K : Set ℂ} {p q : ℂ}
    (hline : CoveredByLines K) (hpq : p ≠ q) (hseg : segment ℝ p q ⊆ K) :
    ∃ U : Set ℂ, IsOpen U ∧ (K ∩ U).Nonempty ∧ K ∩ U ⊆ segment ℝ p q := by
  classical
  obtain ⟨T, hT⟩ := hline
  let l : ℂ × ℂ := (p, q - p)
  let f (t : ℝ) := p + (t : ℂ) * (q - p)
  let g (z : ℂ) := ((z - p) / (q - p)).re
  have hg (t : ℝ) : g (f t) = t := by
    dsimp only [f, g]
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hpq.symm), ofReal_re]
  have hfSeg : segment ℝ p q = f '' Icc 0 1 := by
    rw [segment_eq_image']
    rfl
  let A := T.filter fun m ↦ ¬ realAffineLine m ⊆ realAffineLine l
  let C := ⋃ m ∈ A, realAffineLine m
  have hC : IsClosed C := isClosed_biUnion_finset fun m _ ↦ isClosed_realAffineLine m
  have hfinite : (realAffineLine l ∩ C).Finite := by
    dsimp only [C]
    rw [inter_iUnion₂]
    apply A.finite_toSet.biUnion
    intro m hm
    refine Subsingleton.finite (fun x hx y hy ↦ ?_)
    by_contra hne
    exact (Finset.mem_filter.mp hm).2 (realAffineLine_subset_of_two_points hne hx hy)
  have hinf : (f '' Ioo 0 1).Infinite :=
    (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image (Function.LeftInverse.injective hg).injOn
  obtain ⟨x, ⟨t, ht, rfl⟩, hex⟩ := hinf.exists_notMem_finite hfinite
  have hfx : f t ∈ realAffineLine l := ⟨t, rfl⟩
  let U := g ⁻¹' Ioo 0 1 ∩ Cᶜ
  have hU : IsOpen U := (isOpen_Ioo.preimage (by dsimp only [g]; fun_prop)).inter hC.isOpen_compl
  refine ⟨U, hU, ⟨f t, hseg ?_, ?_⟩, ?_⟩
  · rw [hfSeg]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  · exact ⟨by simpa only [mem_preimage, hg] using ht, fun h ↦ hex ⟨hfx, h⟩⟩
  rintro z ⟨hzK, hzU⟩
  obtain ⟨m, hm, s, hs⟩ := hT z hzK
  have hzm : z ∈ realAffineLine m := ⟨s, hs.symm⟩
  have hml : realAffineLine m ⊆ realAffineLine l := by
    by_contra h
    exact hzU.2 (mem_iUnion₂.2 ⟨m, Finset.mem_filter.2 ⟨hm, h⟩, hzm⟩)
  obtain ⟨v, hv⟩ := hml hzm
  change f v = z at hv
  rw [hfSeg, ← hv]
  have hzI : g z ∈ Ioo 0 1 := hzU.1
  rw [← hv, hg] at hzI
  exact mem_image_of_mem _ (Ioo_subset_Icc_self hzI)

/-- A minimal strict set covered by finitely many lines contains a segment whose
intersection with some open set is a nonempty relatively open part of the set. -/
theorem IsMinimalStrictSet.exists_segment_patch_of_coveredByLines {n : ℕ} {r : ℝ} {K : Set ℂ}
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K) :
    ∃ p q : ℂ, p ≠ q ∧ segment ℝ p q ⊆ K ∧
      ∃ U : Set ℂ, IsOpen U ∧ (K ∩ U).Nonempty ∧ K ∩ U ⊆ segment ℝ p q := by
  obtain ⟨p, q, hpq, hseg⟩ := hK.exists_segment_of_coveredByLines hline
  exact ⟨p, q, hpq, hseg, hline.exists_segment_patch hpq hseg⟩

end TDCSG.CriticalRadius

end
