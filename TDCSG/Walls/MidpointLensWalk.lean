/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CutDescentEnclosure
import all TDCSG.Walls.CutDescentEnclosure

/-!
# Mixed-centre walks at the fivefold threshold

A sufficiently long walk at the first radius crosses a transverse strip formed
at a nearby seed. Every edge of the joined walk is valid in any window containing
the two sets of tests.
-/

@[expose] public section

open Complex Metric Set Relation TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open scoped Real

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5

private theorem five_radii_midpoint : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit Supercritical.five_critical_coexistence.1⟩

private theorem criticalRadius_lt_eleven_fifths : R < 11 / 5 := by
  rw [criticalRadius_five]
  apply (Real.sqrt_lt' (by norm_num)).mpr
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private theorem inWindow_move {r s : ℝ} {x y : ℂ} {a : Label}
    (ha : InWindow r ((x + 1) / 2) a) (h : r + dist y x ≤ s) :
    InWindow s ((y + 1) / 2) a := by
  have he : ‖(x + 1) / 2 - (y + 1) / 2‖ = dist y x / 2 := by
    rw [← sub_div, add_sub_add_right_eq_sub, norm_div, Complex.norm_two, dist_comm,
      dist_eq_norm]
  have ht := norm_sub_le_norm_sub_add_norm_sub (proj a) ((x + 1) / 2) ((y + 1) / 2)
  rw [he] at ht
  change ‖proj a - (x + 1) / 2‖ ≤ r / 2 at ha
  change ‖proj a - (y + 1) / 2‖ ≤ s / 2
  linarith

private theorem adjacency_of_sites {r s : ℝ} {x y : ℂ} {a b : Label}
    (he : (centerGraph r x).Adj a b) (ha : Site s y a) (hb : Site s y b) :
    (centerGraph s y).Adj a b := by
  rcases centerGraph_adj.mp he with h | h
  · exact CenterEdge.adj ⟨h.1, h.2.1, ha.2, hb.2⟩
  · exact (CenterEdge.adj ⟨h.1, h.2.1, hb.2, ha.2⟩).symm

private theorem exists_long_center_walk {x : ℂ} (hx : seedThreshold 5 x = R) (D : ℝ) :
    ∃ a ∈ ({0, basis 0} : Set Label), ∃ b,
      (centerGraph R ((x + 1) / 2)).Reachable a b ∧ D < ‖internal b - internal a‖ := by
  classical
  have hi : (orbit 5 5 R R x).Infinite :=
    (infinite_orbit_iff_seedThreshold_le five_radii_midpoint).mpr hx.le
  have hU : x ∈ diskUnion R R := by
    by_contra hU
    apply hi.not_finite
    refine (finite_singleton x).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact mem_singleton_iff.mpr (apply_eq_of_notMem_diskUnion hg hU)
  by_contra! h
  let L := ⋃ w ∈ Icc (-1 : ℤ) 1,
    {n : Label | weight n = w ∧ ‖proj n‖ ≤ 3 ∧ ‖internal n‖ ≤ D}
  have hL : L.Finite := (finite_Icc ..).biUnion fun w _ ↦ finite_window w 3 D
  let S := ({0, basis 0} : Set Label)
  have hS : S.Finite := (finite_singleton _).insert _
  let V := S ∪ ((fun p : Label × Label ↦ p.1 + p.2) '' (S ×ˢ L))
  have hV : V.Finite := hS.union ((hS.prod hL).image _)
  let F := ({leftCenter, rightCenter} : Set ℂ) ×ˢ (univ : Set (Fin 5)) ×ˢ V
  have hF : F.Finite := ((finite_singleton _).insert _).prod (finite_univ.prod hV)
  apply hi.not_finite
  refine (hF.image (fun q ↦ q.1 + 2 * ((x + 1) / 2 - proj q.2.2) / dir q.2.1)).subset ?_
  intro y hy
  have hU' : y ∈ diskUnion R R := by
    obtain ⟨g, hg, rfl⟩ := hy
    exact apply_mem_diskUnion hg hU
  obtain ⟨c, hc, j, b, ⟨a, ha, hab⟩, rfl⟩ := exists_centerReach_of_mem_orbit hy hU'
  have ha' : a ∈ S := ha
  refine ⟨(c, j, b), ⟨hc, mem_univ _, ?_⟩, rfl⟩
  rcases eq_or_ne a b with rfl | hne
  · exact .inl ha'
  obtain ⟨hw, hp⟩ := bound_label (by linarith [criticalRadius_lt_eleven_fifths])
    hab (h a ha' b hab)
  exact .inr ⟨(a, b - a), ⟨ha', mem_iUnion₂.mpr ⟨_, hw, rfl, hp⟩⟩, add_sub_cancel _ _⟩

/-- A critical infinite orbit and a nearby strip supply a single path of labels.
The same path fits every translated window with room for both sets of tests. -/
theorem exists_midpoint_centerWalk {x m : ℂ} {t δ : ℝ}
    (hx : seedThreshold 5 x = R) (hm : dist x m < 1 / 5)
    (ht : t ≤ 23 / 10) (hδ : 0 < δ) (hδt : δ < t - R) :
    ∃ a : Label, weight a = 0 ∧ ‖m - 2 * proj a‖ ≤ δ ∧
      ∃ b ∈ ({0, basis 0} : Set Label),
        ReflTransGen (fun i j ↦ ∀ (ρ : ℝ) (z : ℂ),
          dist z x ≤ ρ → dist z m + t ≤ ρ + R →
          (centerGraph (ρ + R) ((z + 1) / 2)).Adj i j) b a := by
  obtain ⟨W, hW, hstrip⟩ := exists_strip_width hδ hδt
  obtain ⟨a, ha, b, hab, hd⟩ := exists_long_center_walk hx (2 * W + 1)
  have hne : a ≠ b := by
    rintro rfl
    rw [sub_self, norm_zero] at hd
    linarith
  have hsite : Site R ((x + 1) / 2) a := by
    obtain ⟨_, he, -⟩ :=
      ((SimpleGraph.reachable_iff_reflTransGen ..).mp hab).cases_head.resolve_left hne
    exact site_of_adj he.symm
  obtain ⟨u, hu, he⟩ := turn_horizontal (show 0 < ‖internal b - internal a‖ by linarith)
  rw [mul_sub, sub_re] at he
  obtain ⟨A, hf, hma, hw, hp⟩ := trace_of_reachable hu hsite hab
  obtain ⟨M, hM⟩ := (hf.image (fun p ↦ |p.im|)).exists_le
  obtain ⟨c, hc, d, hc', hd', hw'⟩ :=
    hstrip m u hu ((u * internal a).re + W + 1) M
  have hv (p : ℂ) (h : p ∈ A) : c.im < p.im ∧ p.im < d.im := by
    have hbound : |p.im| ≤ M := hM _ ⟨p, h, rfl⟩
    constructor <;> linarith [abs_le.mp hbound]
  have hh (q : ℂ) (h : q ∈ strip t δ m u ((u * internal a).re + W + 1) W) :
      (u * internal a).re < q.re ∧ q.re < (u * internal b).re := by
    constructor <;> linarith [abs_le.mp h.1]
  obtain ⟨p, hpa, q, ⟨-, l, hl, rfl, n, hn, hsmall, hnl⟩, hdist⟩ :=
    crossing hma hc hw hw' hv hh
  obtain ⟨k, hk, rfl, hak⟩ := hp p hpa
  rw [← mul_sub, norm_mul, hu, one_mul] at hdist
  have move {s v : ℝ} {y z : ℂ} {i : Label}
      (hs : Site s ((y + 1) / 2) i) (hr : s + dist z y ≤ v) :
      Site v ((z + 1) / 2) i := ⟨hs.1, inWindow_move hs.2 hr⟩
  have path {s : ℝ} {y : ℂ} {i j : Label}
      (h : (centerGraph s ((y + 1) / 2)).Reachable i j)
      (hy : ∀ (ρ : ℝ) (z : ℂ), dist z x ≤ ρ → dist z m + t ≤ ρ + R →
        s + dist z y ≤ ρ + R) :
      ReflTransGen (fun i j ↦ ∀ (ρ : ℝ) (z : ℂ), dist z x ≤ ρ →
        dist z m + t ≤ ρ + R → (centerGraph (ρ + R) ((z + 1) / 2)).Adj i j) i j := by
    exact ReflTransGen.mono (fun _ _ he ρ z hzx hzm ↦ adjacency_of_sites he
      (move (site_of_adj he.symm) (hy ρ z hzx hzm))
      (move (site_of_adj he) (hy ρ z hzx hzm))) _ _
      ((SimpleGraph.reachable_iff_reflTransGen ..).mp h)
  refine ⟨n, hn, hsmall, a, ha, (path hak (fun _ _ h _ ↦ by linarith)).trans
    (ReflTransGen.trans ?_ (path hnl.symm (fun _ _ _ h ↦ by linarith)))⟩
  have hkm : Site (12 / 5) ((m + 1) / 2) k := move hk (by
    rw [dist_comm]
    linarith [criticalRadius_lt_eleven_fifths])
  have hsq : ((12 / 5 + t) / 2) ^ 2 < 6 := calc
    _ ≤ ((12 / 5 + 23 / 10 : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith [one_le_criticalRadius five_radii_midpoint]) (by linarith) 2
    _ < 6 := by norm_num
  rcases eq_or_adj_of_internal_le_one hkm hl (by linarith) hsq hdist with rfl | hkl
  · exact .refl
  · exact ReflTransGen.single fun ρ z hzx hzm ↦
      adjacency_of_sites hkl (move hk (by linarith)) (move hl (by linarith))

end TDCSG.Walls.FiniteCut
