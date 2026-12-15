/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CutDescentAttainment
import TDCSG.CriticalRadius.MinimalAvoidance
import all TDCSG.CriticalRadius.FrameThreshold
import TDCSG.Family.FrameReturn
import Mathlib.Data.Set.Finite.List

/-!
# A finite min-max formula for the truncated fivefold threshold

Count distinct affine maps instead of their values at a seed. This removes the
seed dependence of the distinctness test. At most five reachable maps take a
fixed seed to a given point.
-/

public section

open Metric Set TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Continuation TDCSG.Family

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {x y : ℂ} {r t : ℝ} {m N : ℕ}

private theorem finite_short_words (m : ℕ) : {w : List Letter | w.length ≤ m}.Finite := by
  have h : (univ : Set Letter) ⊆ {.a, .aInv, .b, .bInv} := by
    rintro (_ | _ | _ | _) _ <;> simp
  let _ : Finite Letter := finite_univ_iff.mp
    ((((finite_singleton _).insert _).insert _).insert _ |>.subset h)
  exact List.finite_length_le Letter m

private theorem word_of_mem_ball (hy : y ∈ orbitWordBall 5 r m x) :
    ∃ w : List Letter, w.length ≤ m ∧ WordValid 5 r w x x ∧ globalWord 5 w x = y := by
  induction m generalizing y with
  | zero =>
    simp only [orbitWordBall, Finset.mem_singleton] at hy
    exact ⟨[], le_rfl, trivial, hy.symm⟩
  | succ m ih =>
    rcases mem_orbitWordBall_succ_iff.mp hy with hy | ⟨z, hz, c, hc, hzc, rfl⟩
    · obtain ⟨w, hw, hv, he⟩ := ih hy
      exact ⟨w, Nat.le_succ_of_le hw, hv, he⟩
    obtain ⟨w, hw, hv, rfl⟩ := ih hz
    obtain ⟨l, hl, hg⟩ : ∃ l : Letter, l.center = c ∧ l.glob 5 = rotation 5 c := by
      rcases hc with rfl | rfl
      · exact ⟨.a, rfl, rfl⟩
      · exact ⟨.b, rfl, rfl⟩
    exact ⟨w ++ [l], by simpa, wordValid_snoc_self_iff.mpr ⟨hv, hl.symm ▸ hzc⟩,
      (globalWord_append 5 w [l] x).trans (congrFun hg _)⟩

private theorem bound_motion_count {W : Set (List Letter)}
    (hw : ∀ w ∈ W, WordValid 5 r w x x)
    (hf : (orbit 5 5 r r x).Finite) (hb : (orbit 5 5 r r x).ncard ≤ N) :
    (globalWord 5 '' W).ncard ≤ 5 * N := by
  let A (q : ℂ × ℂ) (z : ℂ) := q.1 * z + q.2
  have h : globalWord 5 '' W ⊆ A '' reachableFrames 5 r x := by
    rintro _ ⟨w, hW, rfl⟩
    obtain ⟨u, b, h, he⟩ := exists_reachableFrame_of_wordValid (by decide) (hw w hW)
    exact ⟨(u, b), h, funext (fun z ↦ (he z).symm)⟩
  apply (encard_le_coe_iff_finite_ncard_le.mp _).2
  refine (encard_le_encard h).trans ((encard_image_le ..).trans
    ((encard_reachableFrames_le (by decide)).trans ?_))
  rw [encard_prod, encard_coe_eq_coe_finsetCard,
    (Complex.isPrimitiveRoot_exp 5 (by decide)).card_nthRootsFinset, Nat.cast_mul]
  exact mul_le_mul_right (encard_le_coe_iff_finite_ncard_le.mpr ⟨hf, hb⟩) _

private theorem many_motions (hx : (orbit 5 5 r r x).Infinite) (m : ℕ) :
    ∃ W : Set (List Letter), (∀ w ∈ W, w.length ≤ m ∧ WordValid 5 r w x x) ∧
      m < (globalWord 5 '' W).ncard := by
  let W := {w : List Letter | w.length ≤ m ∧ WordValid 5 r w x x}
  have h : (orbitWordBall 5 r m x : Set ℂ) ⊆ (fun f ↦ f x) '' (globalWord 5 '' W) := by
    intro y hy
    obtain ⟨w, hw, hv, he⟩ := word_of_mem_ball hy
    exact ⟨globalWord 5 w, mem_image_of_mem _ (show w ∈ W from ⟨hw, hv⟩), he⟩
  have hc : m < (orbitWordBall 5 r m x).card := by
    apply lt_card_orbitWordBall_of_lt_encard (by decide)
    rw [hx.encard_eq]
    exact ENat.natCast_lt_top _
  have hW : W.Finite := (finite_short_words m).subset fun _ hw ↦ hw.1
  have hf := hW.image (globalWord 5)
  rw [← ncard_coe_finset] at hc
  exact ⟨W, fun _ hw ↦ hw,
    hc.trans_le ((ncard_le_ncard h (hf.image _)).trans (ncard_image_le hf))⟩

/-- A finite family independent of the radius and seed. Each test asks that all
prefixes of all words in one member of the family be active. -/
theorem exists_finite_word_test_five (ht : R < t) :
    ∃ F : Set (Set (List Letter)), F.Finite ∧ F.Nonempty ∧
      (∀ W ∈ F, W.Finite ∧ W.Nonempty) ∧
      ∀ r : ℝ, t ≤ r → ∀ x : ℂ, T x ≤ r ↔ ∃ W ∈ F, ∀ w ∈ W, wordCost 5 w x ≤ r := by
  obtain ⟨N, h⟩ := exists_uniform_bound_five ht
  let F := {W : Set (List Letter) | W ⊆ {w | w.length ≤ 5 * N} ∧
    5 * N < (globalWord 5 '' W).ncard}
  have hf := finite_short_words (5 * N)
  have hn : (infiniteRadii 5).Nonempty :=
    ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩
  have hp : 0 ≤ t := (zero_le_one.trans (one_le_criticalRadius hn)).trans ht.le
  have test (r : ℝ) (hr : t ≤ r) (x : ℂ) :
      T x ≤ r ↔ ∃ W ∈ F, ∀ w ∈ W, wordCost 5 w x ≤ r := by
    constructor
    · intro hx
      obtain ⟨W, hw, hm⟩ := many_motions
        ((infinite_orbit_iff_seedThreshold_le hn).mpr hx) (5 * N)
      exact ⟨W, ⟨fun w hW ↦ (hw w hW).1, hm⟩,
        fun w hW ↦ (wordCost_le_iff (hp.trans hr)).mpr (hw w hW).2⟩
    rintro ⟨W, hW, hw⟩
    by_contra! hx
    obtain ⟨hf', hb⟩ := (h r hr x).1 hx
    exact hW.2.not_ge (bound_motion_count
      (fun w hw' ↦ (wordCost_le_iff (hp.trans hr)).mp (hw w hw')) hf' hb)
  obtain ⟨W, hW, -⟩ := (test t le_rfl 0).mp
    (((infinite_orbit_iff_seedThreshold_le hn).mp five_critical_coexistence.1).trans ht.le)
  refine ⟨F, hf.powerset.subset (fun _ hW ↦ hW.1), ⟨W, hW⟩, fun W hW ↦
    ⟨hf.subset hW.1, ?_⟩, test⟩
  exact (image_nonempty.mp ((ncard_pos ((hf.subset hW.1).image _)).mp
    ((Nat.zero_le _).trans_lt hW.2)))

/-- On the entire plane the threshold truncated from below at `t` is the minimum
of a fixed finite family of maxima of word costs truncated at `t`. -/
theorem exists_finite_minmax_five (ht : R < t) :
    ∃ F : Set (Set (List Letter)), F.Finite ∧ F.Nonempty ∧
      (∀ W ∈ F, W.Finite ∧ W.Nonempty) ∧
      ∀ x : ℂ, IsLeast ((fun W ↦ sSup ((fun w ↦ max t (wordCost 5 w x)) '' W)) '' F)
        (max t (T x)) := by
  obtain ⟨F, hf, hn, hW, test⟩ := exists_finite_word_test_five ht
  refine ⟨F, hf, hn, hW, fun x ↦ ?_⟩
  let cost (w : List Letter) := max t (wordCost 5 w x)
  have lower (W) (hw : W ∈ F) : max t (T x) ≤ sSup (cost '' W) := by
    obtain ⟨w, hw'⟩ := (hW W hw).2
    have hs (v) (hv : v ∈ W) : cost v ≤ sSup (cost '' W) :=
      le_csSup (((hW W hw).1.image _).bddAbove) (mem_image_of_mem _ hv)
    have hle := (le_max_left ..).trans (hs w hw')
    exact max_le hle ((test _ hle x).mpr
      ⟨W, hw, fun v hv ↦ (le_max_right ..).trans (hs v hv)⟩)
  obtain ⟨W, hw, hb⟩ := (test _ (le_max_left t (T x)) x).mp (le_max_right ..)
  refine ⟨⟨W, hw, le_antisymm ?_ (lower W hw)⟩, ?_⟩
  · apply csSup_le ((hW W hw).2.image cost)
    rintro _ ⟨w, hw', rfl⟩
    exact max_le (le_max_left ..) (hb w hw')
  · rintro _ ⟨W, hw, rfl⟩
    exact lower W hw

end TDCSG.Walls.FiniteCut
