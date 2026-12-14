/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.TenFoldOrbit
public import TDCSG.Continuation.Cost
public import TDCSG.Walls.PlaneFoldAddress
public import TDCSG.Walls.StarCodeEdges
import TDCSG.Family.FrameSet
import TDCSG.CriticalRadius.StrictThreshold

/-!
# Penrose vertex codes and tenfold translations

The contracted internal coordinate lies in the tenfold translation subgroup.
At a larger radius the word that translates zero can be replayed on an entire seed ball.
-/

@[expose] public section

open Complex Set Metric Filter TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Continuation
open scoped goldenRatio

namespace TDCSG.TenFold

open GoldenBridge Five Five.Label

/-- The additive subgroup of order-ten affine translations. -/
noncomputable def translations : AddSubgroup ℂ := AddSubgroup.closure (range fun j : ℕ ↦ 2 * η ^ j)

local notation "τ" => (φ - 1 : ℝ)

private theorem contraction_bounds : 0 < τ ∧ τ < 1 :=
  ⟨sub_pos.mpr Real.one_lt_goldenRatio, by linarith [Real.goldenRatio_lt_two]⟩

private theorem contract_mem {x : ℂ} (hx : x ∈ translations) : (τ : ℂ) * x ∈ translations := by
  have hφ : (φ : ℂ) * x ∈ translations := by
    change x ∈ AddSubgroup.closure (range fun j : ℕ ↦ 2 * η ^ j) at hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [show (φ : ℂ) * (2 * η ^ j) = step j by unfold step; ring]
      exact step_mem j
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | neg _ _ ha => rw [mul_neg]; exact neg_mem ha
  rw [ofReal_sub, ofReal_one, sub_mul, one_mul]
  exact sub_mem hφ hx

private theorem twice_internal_mem (a : Label) : 2 * internal a ∈ translations := by
  change 2 * (∑ i : Fin 5, (a i : ℂ) * dir i ^ 2) ∈ translations
  rw [Finset.mul_sum]
  refine sum_mem fun i _ ↦ ?_
  have hi : dir i ^ 2 = η ^ (2 * i.val * 2) := by
    rw [dir, ← η_sq, ← pow_mul, ← pow_mul, Nat.mul_assoc]
  have he : 2 * (↑(a i) * dir i ^ 2) = (a i) • (2 * η ^ (2 * i.val * 2)) := by
    rw [hi, zsmul_eq_mul]
    ring
  rw [he]
  have hg : 2 * η ^ (2 * i.val * 2) ∈ translations :=
    AddSubgroup.subset_closure (mem_range_self _)
  exact zsmul_mem hg _

private noncomputable def contracted (n : ℕ) : Label →+ ℂ where
  toFun a := (τ : ℂ) ^ n * (2 * internal a)
  map_zero' := by simp [internal, Lattice.mode]
  map_add' a b := by simp only [internal_add, mul_add]

private theorem contracted_mem (n : ℕ) (a : Label) : contracted n a ∈ translations := by
  induction n with
  | zero => simpa [contracted] using twice_internal_mem a
  | succ n ih =>
    convert contract_mem ih using 1
    simp only [contracted, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pow_succ']
    ring

private noncomputable def vertex (n : ℕ) : ℂ → ℂ := Function.extend proj (contracted n) 0

private theorem vertex_proj (n : ℕ) (a : Label) : vertex n (proj a) = contracted n a := by
  refine Function.FactorsThrough.extend_apply (f := proj) (g := contracted n) ?_ 0 a
  intro b c h
  have hzero : internal (b - c) = 0 :=
    (internal_eq_zero_iff_proj_eq_zero _).mpr (by rw [map_sub, h, sub_self])
  rw [internal_sub, sub_eq_zero] at hzero
  simp [contracted, hzero]

private theorem norm_contracted (n : ℕ) (a : Label) :
    ‖contracted n a‖ = τ ^ n * (2 * ‖internal a‖) := by
  change ‖(τ : ℂ) ^ n * (2 * internal a)‖ = _
  rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos contraction_bounds.1, norm_mul]
  norm_num

/-- A sufficiently contracted internal coordinate of the Penrose vertex set.
The finite set `D` consists of the encoded directed edge displacements. -/
theorem exists_vertex_code (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ℂ → ℂ) (D : Finset ℂ) (n : ℕ), 1 ≤ n ∧ InjOn A (penroseSide k) ∧
      (∀ p ∈ penroseSide k, ‖A p‖ < ε / 2 ∧ A p ∈ translations) ∧
      (∀ d ∈ D, ‖d‖ < ε ∧ d ∈ translations ∧ ∃ j : ℕ, d = 2 * (τ : ℂ) ^ n * η ^ j) ∧
      ∀ p q, PenroseEdge k p q → A q - A p ∈ D := by
  classical
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one contraction_bounds.1.le contraction_bounds.2
  obtain ⟨n, hn, hnp⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (ht.eventually (eventually_lt_nhds (show 0 < ε / 12 by positivity)))).exists
  let d (i : Bool × Fin 5) := if i.1 then contracted n (basis i.2) else -contracted n (basis i.2)
  refine ⟨vertex n, Finset.univ.image d, n, hn, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq he
    obtain ⟨a, rfl, -⟩ := exists_label_of_penroseSide hp
    obtain ⟨b, rfl, -⟩ := exists_label_of_penroseSide hq
    rw [vertex_proj, vertex_proj, ← sub_eq_zero, ← map_sub] at he
    have hτ : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr contraction_bounds.1.ne'
    change (τ : ℂ) ^ n * (2 * internal (a - b)) = 0 at he
    have hi := ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero n hτ))).resolve_left
      two_ne_zero)
    exact sub_eq_zero.mp (by simpa only [map_sub] using
      (internal_eq_zero_iff_proj_eq_zero _).mp hi)
  · intro p hp
    obtain ⟨a, rfl, -, -, ha⟩ := exists_label_of_penroseSide hp
    rw [vertex_proj]
    refine ⟨?_, contracted_mem n a⟩
    rw [norm_contracted]
    have hpow : 0 ≤ τ ^ n := pow_nonneg contraction_bounds.1.le _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : 2 * ‖internal a‖ ≤ 6) hpow)
      (by linarith [hnp])
  · intro z hz
    obtain ⟨⟨b, i⟩, -, rfl⟩ := Finset.mem_image.mp hz
    have hi : ‖contracted n (basis i)‖ < ε := by
      rw [norm_contracted, internal_basis, norm_pow, norm_dir, one_pow, mul_one]
      linarith [hnp]
    have he : contracted n (basis i) = 2 * (τ : ℂ) ^ n * η ^ (2 * (i.val * 2)) := by
      change (τ : ℂ) ^ n * (2 * internal (basis i)) = _
      rw [internal_basis, dir, ← η_sq, ← pow_mul, ← pow_mul]
      ring
    cases b
    · refine ⟨by simpa [d] using hi, by simpa [d] using neg_mem (contracted_mem n (basis i)),
        ⟨2 * (i.val * 2) + 5, ?_⟩⟩
      simp [d, he, pow_add, η_pow_five]
    · exact ⟨by simpa [d] using hi, by simpa [d] using contracted_mem n (basis i),
        ⟨2 * (i.val * 2), he⟩⟩
  · rintro p q ⟨hp, hq, i, h⟩
    have hadd (x : ℂ) (hx : x ∈ penroseSide k) :
        vertex n (x + dir i) = vertex n x + contracted n (basis i) := by
      obtain ⟨a, rfl, -⟩ := exists_label_of_penroseSide hx
      rw [← proj_basis, ← map_add, vertex_proj, map_add, vertex_proj]
    rcases h with rfl | rfl
    · exact Finset.mem_image.mpr ⟨(true, i), Finset.mem_univ _, by simp [d, hadd _ hp]⟩
    · exact Finset.mem_image.mpr ⟨(false, i), Finset.mem_univ _,
        by simp [d, hadd _ hq]⟩

/-- A single spelling of a small translation works on an entire ball at a larger radius.
The strict cost bound gives positive clearance at each of its prefix tests. -/
theorem exists_translation_word {s r ε : ℝ} (hs : overlapSuperRadius 10 10 ≤ s)
    (hε : 0 < ε) (hcore : ε ≤ s - 1) (hslack : s + ε < r) {d : ℂ}
    (hd : d ∈ translations) (hbound : ‖d‖ < ε) :
    ∃ w : List Letter, (∀ z, globalWord 10 w z = z + d) ∧
      ∀ x ∈ ball (0 : ℂ) ε, wordCost 10 w x < r := by
  have hzero : (0 : ℂ) ∈ activeCore 10 10 s :=
    ball_subset_core hcore (mem_ball_self hε)
  have hend : d ∈ activeCore 10 10 s := ball_subset_core hcore (by simpa using hbound)
  have hf : ReachableFrame 10 s 0 (1, d) := (reachableFrame_ten_iff hs hzero).mpr
    ⟨by simpa using hend, ⟨0, by simp⟩, by simpa [translations] using hd⟩
  obtain ⟨w, hw, he, -⟩ := Family.exists_word_of_reachableFrame hf
  refine ⟨w, fun z ↦ by simpa using he z, fun x hx ↦ ?_⟩
  have hprice := (wordCost_le_iff (by linarith : 0 ≤ s)).mpr hw
  have hl := (lipschitzWith_wordCost 10 w).dist_le_mul x 0
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at hl
  linarith [(le_abs_self _).trans hl, mem_ball.mp hx]

/-- At the overlap threshold, an individually reachable translation is strict whenever the
source orbit misses both rims. The word then works throughout a neighbourhood of that source. -/
theorem exists_strict_translation_of_boundaryFree {r : ℝ} (hr : overlapSuperRadius 10 10 ≤ r)
    (hr₀ : 0 < r) {x d : ℂ} (hx : x ∈ activeCore 10 10 r)
    (hy : x + d ∈ activeCore 10 10 r) (hd : d ∈ translations)
    (hfree : Disjoint (orbit 10 10 r r x) (diskBoundary r)) :
    ∃ w : List Letter, (∀ z, globalWord 10 w z = z + d) ∧ wordCost 10 w x < r := by
  have hf : ReachableFrame 10 r x (1, d) := (reachableFrame_ten_iff hr hx).mpr
    ⟨by simpa using hy, ⟨0, by simp⟩, by simpa [translations] using hd⟩
  let K : Set (ℂ × ℂ) := {(1, d)}
  have hK : K ⊆ reachableFrames 10 r x := singleton_subset_iff.mpr hf
  obtain ⟨s, hs, hsub⟩ := exists_lt_subset_reachableFrames_of_disjoint_diskBoundary hfree
    (finite_singleton (1, d)) hK
  have hsm : ReachableFrame 10 (max s 0) x (1, d) :=
    (show ReachableFrame 10 s x (1, d) from hsub (mem_singleton _)).mono (le_max_left ..)
  obtain ⟨w, hw, he, -⟩ := Family.exists_word_of_reachableFrame hsm
  exact ⟨w, fun z ↦ by simpa using he z,
    ((wordCost_le_iff (le_max_right s 0)).mpr hw).trans_lt (max_lt hs hr₀)⟩

/-- For a fixed finite menu of words, covering the sources with closed validity regions is
already equivalent to covering their closure. In particular a finite menu must handle the
limit sites of the contracted Penrose charts. -/
theorem closure_subset_wordCost_iUnion_iff (n : ℕ) (r : ℝ) (W : Finset (List Letter))
    {X : Set ℂ} :
    closure X ⊆ ⋃ w ∈ W, {x | wordCost n w x ≤ r} ↔
      X ⊆ ⋃ w ∈ W, {x | wordCost n w x ≤ r} := by
  refine ⟨fun h ↦ subset_closure.trans h, fun h ↦ closure_minimal h ?_⟩
  exact W.finite_toSet.isClosed_biUnion fun w _ ↦
    isClosed_le (lipschitzWith_wordCost n w).continuous continuous_const

end TDCSG.TenFold

end
