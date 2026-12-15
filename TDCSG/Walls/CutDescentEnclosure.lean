/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CutDescentStrip
public import TDCSG.Walls.CutDescentCrossing

/-!
# Every sufficiently large fivefold component reaches a prescribed central ball

In the internal plane a long walk must cross a strip perpendicular to its
displacement. The near contact of vertices furnished by the crossing theorem
is a legal connection in the centre graph.
-/

@[expose] public section

open Complex Set Relation TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius
open scoped Real ComplexConjugate

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5

variable {z u x : ℂ} {t ρ r : ℝ} {a b : Label}

private theorem trace_of_reachable (hu : ‖u‖ = 1) (ha : Site r x a)
    (h : (centerGraph r x).Reachable a b) :
    ∃ A : Set ℂ, A.Finite ∧ u * internal a ∈ A ∧
      ReflTransGen (fun p q : ℂ ↦ q ∈ A ∧ ‖q - p‖ ≤ 1) (u * internal a) (u * internal b) ∧
      ∀ p ∈ A, ∃ c, Site r x c ∧ p = u * internal c ∧ (centerGraph r x).Reachable a c := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl =>
    refine ⟨_, finite_singleton _, mem_singleton _, .refl, ?_⟩
    rintro _ rfl
    exact ⟨_, ha, rfl, .rfl⟩
  | @tail b c h he ih =>
    obtain ⟨A, hf, hm, hw, hp⟩ := ih
    refine ⟨_, hf.insert (u * internal c), mem_insert_of_mem _ hm,
      (ReflTransGen.mono ?_ _ _ hw).tail ⟨mem_insert _ _, ?_⟩, ?_⟩
    · rintro _ _ ⟨h₁, h₂⟩
      exact ⟨mem_insert_of_mem _ h₁, h₂⟩
    · rw [← mul_sub, norm_mul, hu, one_mul, internal_dist_of_adj he]
    · rintro p (rfl | hp')
      · exact ⟨c, site_of_adj he, rfl, (SimpleGraph.reachable_iff_reflTransGen ..).mpr
          (h.tail he)⟩
      · exact hp p hp'

private theorem reach_mono (ht : t ≤ r) (h : (centerGraph t x).Reachable a b) :
    (centerGraph r x).Reachable a b := by
  have mono {p q : Label} (he : CenterEdge t x p q) : CenterEdge r x p q :=
    ⟨he.1, he.2.1, he.2.2.1.trans (by linarith), he.2.2.2.trans (by linarith)⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  exact ReflTransGen.mono (fun _ _ e ↦ centerGraph_adj.mpr
    ((centerGraph_adj.mp e).imp mono mono)) _ _ h

private theorem turn_horizontal {v : ℂ} (hv : 0 < ‖v‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u * v).re = ‖v‖ := by
  refine ⟨conj v / ‖v‖, ?_, ?_⟩
  · rw [norm_div, norm_conj, Complex.norm_of_nonneg hv.le, div_self hv.ne']
  · rw [div_mul_eq_mul_div, conj_mul', sq, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hv.ne'),
      ofReal_re]

/-- Any two labels far enough apart in the internal plane and connected at radius
`r` are connected to a label sending the seed into the central ball of radius `ρ`. -/
theorem exists_internal_diameter (hρ : 0 < ρ) (ht : ρ < t - R) :
    ∃ D > (0 : ℝ), ∀ r : ℝ, t ≤ r → ((r + t) / 2) ^ 2 < 6 →
      ∀ (z : ℂ) (a b : Label), (centerGraph r ((z + 1) / 2)).Reachable a b →
        D < ‖internal b - internal a‖ →
        ∃ p, weight p = 0 ∧ ‖z - 2 * proj p‖ ≤ ρ ∧
          (centerGraph r ((z + 1) / 2)).Reachable a p := by
  obtain ⟨W, hW, hstrip⟩ := exists_strip_width hρ ht
  refine ⟨2 * W + 1, by positivity, fun r hr hs z a b hab hd ↦ ?_⟩
  have hne : a ≠ b := by
    rintro rfl
    rw [sub_self, norm_zero] at hd
    linarith
  have ha : Site r ((z + 1) / 2) a := by
    obtain ⟨_, he, -⟩ :=
      ((SimpleGraph.reachable_iff_reflTransGen ..).mp hab).cases_head.resolve_left hne
    exact site_of_adj he.symm
  obtain ⟨u, hu, he⟩ := turn_horizontal (show 0 < ‖internal b - internal a‖ by linarith)
  rw [mul_sub, sub_re] at he
  obtain ⟨A, hf, hm, hw, hp⟩ := trace_of_reachable hu ha hab
  obtain ⟨M, hM⟩ := (hf.image (fun p ↦ |p.im|)).exists_le
  obtain ⟨c, hc, d, hc', hd', hw'⟩ :=
    hstrip z u hu ((u * internal a).re + W + 1) M
  have hv (p : ℂ) (h : p ∈ A) : c.im < p.im ∧ p.im < d.im := by
    have hm : |p.im| ≤ M := hM _ ⟨p, h, rfl⟩
    constructor <;> linarith [abs_le.mp hm]
  have hh (q : ℂ) (h : q ∈ strip t ρ z u ((u * internal a).re + W + 1) W) :
      (u * internal a).re < q.re ∧ q.re < (u * internal b).re := by
    constructor <;> linarith [abs_le.mp h.1]
  obtain ⟨p, hpa, q, ⟨-, l, hl, rfl, m, hm, hm', hml⟩, hdist⟩ := crossing hm hc hw hw' hv hh
  obtain ⟨k, hk, rfl, hak⟩ := hp p hpa
  rw [← mul_sub, norm_mul, hu, one_mul] at hdist
  refine ⟨m, hm, hm', hak.trans (SimpleGraph.Reachable.trans ?_ (reach_mono hr hml.symm))⟩
  rcases eq_or_adj_of_internal_le_one hk hl hr hs hdist with rfl | hadj
  · exact .rfl
  · exact hadj.reachable

private theorem bound_label {D : ℝ} (hr : r ≤ 3)
    (hw : (centerGraph r x).Reachable a b) (hd : ‖internal b - internal a‖ ≤ D) :
    weight (b - a) ∈ Icc (-1 : ℤ) 1 ∧ ‖proj (b - a)‖ ≤ 3 ∧ ‖internal (b - a)‖ ≤ D := by
  by_cases he : a = b
  · rw [← internal_sub] at hd
    simpa [he] using hd
  have h := (SimpleGraph.reachable_iff_reflTransGen ..).mp hw
  obtain ⟨_, hc, -⟩ := h.cases_head.resolve_left he
  obtain ⟨_, -, hd'⟩ := h.cases_tail.resolve_left (Ne.symm he)
  refine ⟨?_, ?_, by rwa [internal_sub]⟩
  · have h₁ := (site_of_adj hc.symm).1
    have h₂ := (site_of_adj hd').1
    rw [map_sub, mem_Icc]
    omega
  · rw [map_sub, ← sub_sub_sub_cancel_right (proj b) (proj a) x]
    exact (norm_sub_le ..).trans ((add_le_add (site_of_adj hd').2
      (site_of_adj hc.symm).2).trans (by linarith))

/-- At every radius above the first one, a finite list of output frames suffices for
all orbits missing the central ball, uniformly over the indicated interval of radii. -/
theorem exists_frame_list (hρ : 0 < ρ) (ht : ρ < t - R) :
    ∃ T : Set (ℂ × Fin 5 × Label), T.Finite ∧ ∀ r : ℝ,
      t ≤ r → r ≤ 3 → ((r + t) / 2) ^ 2 < 6 → ∀ z : ℂ,
      (∀ y ∈ orbit 5 5 r r z, ρ < ‖y‖) →
      orbit 5 5 r r z ⊆ insert z ((fun q ↦ q.1 + 2 * ((z + 1) / 2 - proj q.2.2) /
        dir q.2.1) '' T) := by
  obtain ⟨D, -, h⟩ := exists_internal_diameter hρ ht
  let L := ⋃ w ∈ Icc (-1 : ℤ) 1,
    {n : Label | weight n = w ∧ ‖proj n‖ ≤ 3 ∧ ‖internal n‖ ≤ D}
  have hL : L.Finite := (finite_Icc ..).biUnion fun w _ ↦ finite_window w 3 D
  let V := (fun p : Label × Label ↦ p.1 + p.2) '' (({0, basis 0} : Set Label) ×ˢ L)
  have hV : V.Finite := (((finite_singleton _).insert _).prod hL).image _
  refine ⟨({leftCenter, rightCenter} : Set ℂ) ×ˢ univ ×ˢ V,
    ((finite_singleton _).insert _).prod (finite_univ.prod hV), fun r hr hr' hs z hz y hy ↦ ?_⟩
  by_cases hU : z ∈ diskUnion r r
  · have hU' : y ∈ diskUnion r r := by
      obtain ⟨g, hg, rfl⟩ := hy
      exact apply_mem_diskUnion hg hU
    obtain ⟨c, hc, j, n, ⟨a, ha, hw⟩, rfl⟩ := exists_centerReach_of_mem_orbit hy hU'
    have hd : ‖internal n - internal a‖ ≤ D := by
      by_contra! hd
      obtain ⟨p, hp, hρ', hpath⟩ := h r hr hs z a n hw hd
      exact hρ'.not_gt (hz _ (mem_orbit_of_centerReach hp ⟨a, ha, hpath⟩))
    obtain ⟨hm, hp⟩ := bound_label hr' hw hd
    refine .inr ⟨(c, j, n), ⟨hc, mem_univ _, ?_⟩, rfl⟩
    exact ⟨(a, n - a), ⟨ha, mem_iUnion₂.mpr ⟨_, hm, rfl, hp⟩⟩, add_sub_cancel _ _⟩
  · obtain ⟨g, hg, rfl⟩ := hy
    exact .inl (apply_eq_of_notMem_diskUnion hg hU)

end TDCSG.Walls.FiniteCut
