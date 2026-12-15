/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FiniteCutTen
public import TDCSG.Supercritical.TenCoverExact
import TDCSG.CriticalRadius.MinimalStrict

/-!
# A fifty-two-site barrier at the tenfold overlap threshold

At the axial seed the strict orbit has fifty-two points. A word of ten
turns reaches a point near the critical chord, where the strict orbit is
infinite. This forces the full size of the axial orbit as a barrier.
-/

public section

open Metric Set TDCSG.Five TDCSG.Five.Cyc TDCSG.CriticalRadius TDCSG.Continuation
open TDCSG.Supercritical TDCSG.Suspension
open scoped Real goldenRatio

namespace TDCSG.Walls.FiniteCut

local notation "U" => overlapSuperRadius 10 10
local notation "x₀" => ((√5 : ℝ) : ℂ) - 2
local notation "y₀" => embed ⟨13, 2, 6, 10⟩

namespace Axial

private def start : Cyc := linePt right (-3) 2

private theorem embed_start : embed start = x₀ := by
  rw [start, embed_linePt, show embed right = 1 by simp [right, embed], Real.goldenRatio]
  push_cast
  ring

private def spell (s : String) : List Letter :=
  s.toList.map fun c ↦ match c with
    | 'a' => .a
    | 'A' => .aInv
    | 'b' => .b
    | _ => .bInv

private def paths : List (List Letter) :=
  ["", "a", "A", "b", "B", "Ba", "BB", "bA", "bb", "AA", "Ab", "AB", "aa", "aB",
    "aBB", "aaa", "ABa", "ABA", "Abb", "AAA", "bbb", "bAA", "BBB", "Baa", "Baaa",
    "BBBB", "bAAA", "bbbb", "AAAA", "Abbb", "ABAA", "ABAb", "ABaa", "ABaB", "aaaa",
    "aBBB", "aBBBB", "aaaaa", "ABaBB", "ABaaa", "ABAbb", "ABAAA", "bbbbb", "bAAAA",
    "Baaaa", "ABAAAA", "ABAbbb", "ABaaaa", "ABaBBB", "ABaBBBB", "ABaaaaa", "ABAbbbb"].map spell

private def states := paths.map (fun w ↦ Ten.model.run w start)

private noncomputable def sites := states.map embed

-- The test certifies a + bφ ≤ k‖v‖².
private def lower (a b k : ℤ) (v : Cyc) : Bool :=
  let y := mul v v.conj
  decide (y.c1 = 0) && decide (y.c3 = y.c2) && nonnegCheck (k * y.c0 - a) (-k * y.c2 - b)

private theorem lower_sound {a b k : ℤ} {v : Cyc} (h : lower a b k v) :
    (a : ℝ) + b * φ ≤ k * ‖embed v‖ ^ 2 := by
  simp only [lower, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₃⟩, hn⟩ := h
  have hd := nonneg_of_nonnegCheck hn
  push_cast at hd
  rw [norm_embed_sq h₁ h₃]
  linarith

private def check (s : Cyc) (l : Letter) : Bool :=
  lower 48 (-28) 1 (s - center l) || decide (Ten.model.step l s ∈ states)

private theorem checks : states.all (fun s ↦ check s .a && check s .b) := by decide +kernel

private theorem legal : paths.all (fun w ↦ Ten.model.valid w start start) := by decide +kernel

private theorem separated : states.Pairwise (fun a b ↦ lower 1 0 10000 (a - b) = true) := by
  decide +kernel

private theorem nodup : sites.Nodup := by
  rw [sites, List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine separated.imp ?_
  intro a b h he
  have hd := lower_sound h
  rw [embed_sub, he, sub_self] at hd
  norm_num at hd

private theorem radius_eq : U = √(48 - 28 * φ) := by
  rw [overlapSuperRadius_ten, Real.goldenRatio]
  ring_nf

private theorem margin : criticalRadius 10 + 9 / 100 < U := by
  rw [criticalRadius_ten, overlapSuperRadius_ten]
  have hc : √(4 - φ) < 1.55 := by
    rw [Real.sqrt_lt' (by norm_num), Real.goldenRatio]
    linarith [TenCover.sqrt_five_bounds.1]
  exact (show √(4 - φ) + 9 / 100 < 1.64 by linarith).trans TenCover.radius_bounds.1

private theorem closed_under_turn {s : Cyc} (hs : s ∈ states) {c : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hm : embed s ∈ ball c U) :
    rotation 10 c (embed s) ∈ sites := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks s hs)
  obtain ⟨l, hl, he, hg⟩ :
      ∃ l, check s l ∧ l.center = c ∧ l.glob 10 = rotation 10 c := by
    rcases hc with rfl | rfl
    · exact ⟨.a, h.1, rfl, rfl⟩
    · exact ⟨.b, h.2, rfl, rfl⟩
  simp only [check, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with hd | hstep
  · have h' := lower_sound hd
    rw [embed_sub, embed_center, he, ← dist_eq_norm] at h'
    norm_num at h'
    rw [mem_ball, radius_eq, Real.lt_sqrt dist_nonneg] at hm
    linarith
  · rw [← hg, ← Ten.model_isSound.embed_step]
    exact List.mem_map_of_mem hstep

private theorem strict_eq : strictOrbit 10 U x₀ = {z | z ∈ sites} := by
  rw [← embed_start]
  apply Subset.antisymm
  · apply strictOrbit_subset_of_rotation (by decide)
    · intro z hz c hc hm
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show z ∈ sites from hz)
      exact closed_under_turn hs hc hm
    · exact List.mem_map_of_mem (show start ∈ states by decide +kernel)
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show z ∈ sites from hz)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
    have hv := Ten.model_isSound.wordValid_of_valid (List.all_eq_true.mp legal w hw)
      (Ten.sqrt_model_le criticalRadius_ten.ge)
    rw [Ten.model_isSound.embed_run]
    exact ⟨_, by linarith [margin], (show Active 10 (criticalRadius 10) (globalWord 10 w)
      (embed start) from ⟨w, rfl, hv⟩).mem_orbit⟩

/-- The strict orbit of the axial seed at the overlap threshold. -/
theorem strict_orbit :
    (strictOrbit 10 U x₀).Finite ∧ (strictOrbit 10 U x₀).ncard = 52 := by
  classical
  rw [strict_eq]
  refine ⟨List.finite_toSet _, ?_⟩
  rw [← List.coe_toFinset, ncard_coe_finset, List.toFinset_card_of_nodup nodup,
    sites, List.length_map]
  decide +kernel

/-- A ten-letter path to the infinite strict component. -/
def escape : List Letter := [.bInv, .a, .b, .b, .a, .bInv, .aInv, .b, .a, .bInv]

private def model : Model := {Ten.model with α := 48, β := -28}

private theorem sound : model.IsSound 10 :=
  ⟨Ten.model_isSound.embed_rot, Ten.model_isSound.embed_rotInv⟩

private theorem escape_valid : WordValid 10 U escape x₀ x₀ := by
  rw [← embed_start]
  apply sound.wordValid_of_valid (by decide +kernel)
  rw [radius_eq]
  norm_num [model, sub_eq_add_neg]

private theorem escape_eq : globalWord 10 escape x₀ = y₀ := by
  rw [← embed_start, ← Ten.model_isSound.embed_run]
  exact congrArg embed (by decide +kernel)

private theorem near_chord : dist (tenChord.point (-73 / 100)) y₀ ≤ 9 / 100 := by
  have h : memCheckAt 81 0 ((-73 : ℤ) • Ten.dirU) ((100 : ℤ) • (⟨13, 2, 6, 10⟩ : Cyc)) :=
    by decide +kernel
  have hd := mem_closedBall_of_memCheckAt (r := 9) h
    (by norm_num [Real.sqrt_le_iff])
  rw [mem_closedBall, dist_comm, dist_eq_norm, embed_smul, embed_smul] at hd
  have he : ((100 : ℝ) : ℂ) * (tenChord.point (-73 / 100) - y₀) =
      ((-73 : ℤ) : ℂ) * embed Ten.dirU - ((100 : ℤ) : ℂ) * y₀ := by
    change ((100 : ℝ) : ℂ) * ((-73 / 100 : ℝ) • embed Ten.dirU - y₀) = _
    rw [Complex.real_smul]
    push_cast
    ring
  rw [← he, norm_mul, Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)] at hd
  rw [dist_eq_norm]
  linarith

private theorem infinite_target : (strictOrbit 10 U y₀).Infinite := by
  have h := TenCover.infinite_orbit_tenChord (s := -73 / 100)
    (by norm_num; linarith [TenCover.sqrt_five_bounds.1])
  exact (infinite_orbit_add_dist h y₀).mono fun _ hz ↦
    ⟨_, by linarith [margin, near_chord], hz⟩

end Axial

/-- A concrete tenfold pair at the overlap threshold. The ten-turn word
attains the price. A sharp barrier requires exactly fifty-two sites at the
axial endpoint and is impossible at the other endpoint. -/
theorem axial_ten :
    (disks 10).endpoint x₀ y₀ = ENNReal.ofReal U ∧
      Axial.escape.length = 10 ∧ (disks 10).run Axial.escape x₀ = y₀ ∧
      (disks 10).price Axial.escape x₀ = U ∧ ¬ Fence 10 U y₀ x₀ ∧
      ∀ N, Within 10 U x₀ y₀ N ↔ 52 ≤ N := by
  have hu : 0 < U := by
    rw [overlapSuperRadius_ten]
    exact (by norm_num : (0 : ℝ) < 1.64).trans TenCover.radius_bounds.1
  have hpath : y₀ ∈ orbit 10 10 U U x₀ := by
    rw [← Axial.escape_eq]
    exact Active.mem_orbit ⟨_, rfl, Axial.escape_valid⟩
  have he := endpoint_eq_of_mem (by decide) hu hpath fun h ↦
    Axial.infinite_target ((strictOrbit_eq_of_mem h).symm ▸ Axial.strict_orbit.1)
  have hw : (disks 10).run Axial.escape x₀ = y₀ := by
    rw [run_disks, Axial.escape_eq]
  refine ⟨he, rfl, hw, ((wordCost_le_iff hu.le).mpr Axial.escape_valid).antisymm ?_, ?_, ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff (wordCost_nonneg 10 Axial.escape x₀)).mp
    rw [← he]
    exact hw ▸ (((disks 10).endpoint_le_radius _ x₀).trans
      ((disks 10).radius_le_price Axial.escape x₀))
  · exact fun hf ↦ Axial.infinite_target ((fence_iff (by decide) hu).mp hf).1
  · intro N
    rw [within_iff (by decide) hu, fence_at_endpoint_iff (by decide) hu he,
      and_iff_right Axial.strict_orbit.1, Axial.strict_orbit.2]

/-- Any uniform budget at the tenfold overlap threshold is at least fifty-two. -/
theorem fifty_two_le_of_certified_ten {N : ℕ} (h : Certified 10 U N) : 52 ≤ N := by
  obtain ⟨he, -, -, -, hn, hb⟩ := axial_ten
  refine (hb N).mp ((h _ _ he).2.resolve_right ?_)
  rintro ⟨K, hk, -⟩
  exact hn ⟨K, hk⟩

end TDCSG.Walls.FiniteCut
