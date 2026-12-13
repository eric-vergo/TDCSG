/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Cloud
public import TDCSG.Supercritical.FiveEndpoint
import TDCSG.Family.FrameSet
import TDCSG.Family.ShiftWord
import TDCSG.Family.RepeatWord
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Global fivefold orbit classification

At and above the necklace radius, every affine word joining two points of the closed
disk union has a representative with the same global action valid at its input.
Consequently the orbits are exactly the five cyclotomic cosets clipped to the union.
For positive radii this classification holds for every seed exactly from that threshold.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical

namespace TDCSG.Five

open Cyc

local notation "E" => embed pointE
local notation "R" => criticalRadius 5
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

variable {r : ℝ} {p q : ℂ}

private theorem exists_valid_of_mem (hq : q ∈ orbit 5 5 r r p) :
    ∃ w, WordValid 5 r w p p ∧ globalWord 5 w p = q := by
  rw [← image_reachableFrames_eq_orbit (by decide : 5 ≠ 0)] at hq
  obtain ⟨f, hf, rfl⟩ := hq
  obtain ⟨w, hw, he, -⟩ := exists_word_of_reachableFrame hf
  exact ⟨w, hw, he p⟩

private theorem exists_approach (hd : DenseOrbit 5 5 r p) (hr : R < r) :
    ∃ w, WordValid 5 r w p p ∧ dist (globalWord 5 w p) (-E) < (r - R) / 4 := by
  have hm : -E ∈ closedUnion r := Or.inl
    (closedBall_subset_closedBall hr.le five_neg_pointE_mem_left)
  obtain ⟨x, hx, hx'⟩ := Metric.mem_closure_iff.mp (hd hm) ((r - R) / 4) (by positivity)
  obtain ⟨w, hw, he⟩ := exists_valid_of_mem hx
  exact ⟨w, hw, by rwa [he, dist_comm]⟩

private theorem valid_near (w : List Letter) (hp : dist p (-E) < (r - R) / 4)
    (hq : dist (globalWord 5 w p) (-E) < (r - R) / 4) :
    ∃ u, WordValid 5 r u p p ∧ ∀ z, globalWord 5 u z = globalWord 5 w z := by
  obtain ⟨k, x, hx, he⟩ := globalWord_form w
  have hiso : dist (globalWord 5 w (-E)) (globalWord 5 w p) = dist p (-E) := by
    rw [he, he, dist_eq_norm, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right,
      ← mul_sub, add_sub_add_right_eq_sub, norm_mul, norm_pow, norm_zeta, one_pow, one_mul,
      ← dist_eq_norm, dist_comm]
  have h : ‖globalWord 5 w (-E) - -E‖ < (r + R) / 2 - R := by
    rw [← dist_eq_norm]
    exact (dist_triangle _ (globalWord 5 w p) _).trans_lt (by linarith)
  rw [he] at h
  obtain ⟨s, hs, u, hu, hg⟩ := strict_word_of_near k hx h
  refine ⟨u, ?_, fun z ↦ (hg z).trans (he z).symm⟩
  have hv := wordValid_add (v := p - -E) hu
  rw [add_sub_cancel] at hv
  rw [dist_eq_norm] at hp
  exact hv.mono (by linarith [norm_nonneg (p - -E)])

/-- Between arbitrary dense orbits every unrestricted word can be replaced by one
with the same affine action and with all its tests satisfied at the initial seed. -/
theorem valid_word_of_dense (hr : R < r) (w : List Letter) (hp : DenseOrbit 5 5 r p)
    (hq : DenseOrbit 5 5 r (globalWord 5 w p)) :
    ∃ v, WordValid 5 r v p p ∧ ∀ z, globalWord 5 v z = globalWord 5 w z := by
  obtain ⟨a, ha, ha'⟩ := exists_approach hp hr
  obtain ⟨b, hb, hb'⟩ := exists_approach hq hr
  let t := a.reverse.map inverseLetter ++ w ++ b
  have ht (z : ℂ) : globalWord 5 t (globalWord 5 a z) = globalWord 5 b (globalWord 5 w z) := by
    unfold t
    rw [globalWord_append, globalWord_append, globalWord_reverse_inverse]
  obtain ⟨u, hu, he⟩ := valid_near t ha' (by rwa [ht])
  refine ⟨(a ++ u) ++ b.reverse.map inverseLetter, ?_, fun z ↦ ?_⟩
  · refine (wordValid_append_iff _ _ _).mpr ⟨(wordValid_append_iff _ _ _).mpr ⟨ha, hu⟩, ?_⟩
    rw [globalWord_append, he, ht]
    exact wordValid_reverse_inverse hb
  · rw [globalWord_append, globalWord_append, he, ht, globalWord_reverse_inverse]

/-- The unrestricted global affine group contains every phase and every element
of the translation module, independently of each other. -/
theorem exists_globalWord_form (k : ℕ) {x : ℂ} (hx : x ∈ O) :
    ∃ w, ∀ z, globalWord 5 w z = zeta ^ k * (z + 1) - 1 + 2 * E * x := by
  have hrot : ∃ u, ∀ z, globalWord 5 u z = zeta ^ k * (z + 1) - 1 := by
    induction k with
    | zero => exact ⟨[], by simp [globalWord]⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨Letter.aInv :: u, fun z ↦ ?_⟩
      rw [globalWord, hu, Letter.glob, Letter.center, leftCenter,
        show Letter.factor 5 .aInv = zeta from rfl, pow_succ]
      ring
  obtain ⟨u, hu⟩ := hrot
  obtain ⟨_, _, ht⟩ := cyclotomic_lens
    (show ‖2 * E * x‖ < R + ‖2 * E * x‖ + 1 - R by linarith)
  obtain ⟨v, hv, -⟩ := ht x hx
  exact ⟨u ++ v, fun z ↦ by rw [globalWord_append, hv, hu]⟩

private theorem global_bound (hq : q ∈ orbit 5 5 r r p) :
    ∃ i : Fin 5, ∃ x ∈ O, q = zeta ^ (i : ℕ) * (p + 1) - 1 + 2 * E * x := by
  obtain ⟨w, _, rfl⟩ := exists_valid_of_mem hq
  obtain ⟨k, x, hx, he⟩ := globalWord_form w
  exact ⟨⟨k % 5, Nat.mod_lt _ (by decide)⟩, x, hx, by simpa only [zeta_pow_mod] using he p⟩

private theorem allDense_five (hr : necklaceRadius 5 ≤ r) :
    AllDense 5 5 r (closedUnion r) :=
  allDense_necklaceRadius_five.mono_radius five_admissible.left_le
    five_admissible.right_le five_admissible.orders two_lt_necklaceRadius_five.le hr

/-- At and above the necklace radius the endpoints are the only constraints on a
prescribed affine action. The representative may use different intermediate turns. -/
theorem valid_word_of_mem_closedUnion (hr : necklaceRadius 5 ≤ r)
    (hp : p ∈ closedUnion r) (w : List Letter) (hq : globalWord 5 w p ∈ closedUnion r) :
    ∃ v, WordValid 5 r v p p ∧ ∀ z, globalWord 5 v z = globalWord 5 w z :=
  valid_word_of_dense (criticalRadius_five_lt_necklaceRadius.trans_le hr) w
    ((allDense_five hr).2 _ hp) ((allDense_five hr).2 _ hq)

/-- The entire orbit, including its boundary contacts, is the restriction of the
unconstrained affine orbit to the two disks. -/
theorem mem_orbit_iff_of_necklaceRadius_le (hr : necklaceRadius 5 ≤ r)
    (hp : p ∈ closedUnion r) :
    q ∈ orbit 5 5 r r p ↔ q ∈ closedUnion r ∧
      ∃ i : Fin 5, ∃ x ∈ O, q = zeta ^ (i : ℕ) * (p + 1) - 1 + 2 * E * x := by
  refine ⟨fun h ↦ ⟨closure_orbit_subset_closedUnion hp (subset_closure h), global_bound h⟩, ?_⟩
  rintro ⟨hq, i, x, hx, rfl⟩
  obtain ⟨w, hw⟩ := exists_globalWord_form i.val hx
  obtain ⟨v, hv, he⟩ := valid_word_of_mem_closedUnion hr hp w (by rwa [hw])
  rw [← hw, ← he, ← IntervalWalk.applyWord_eq_globalWord_of_valid hv]
  exact applyWord_mem_orbit _ (mem_orbit_self ..)

/-- Even for one seed the full affine classification holds exactly from the
necklace radius. Below it every seed misses some admissible affine endpoint. -/
theorem orbit_classification_iff (hr : 0 < r) (hp : p ∈ closedUnion r) :
    (∀ q, q ∈ orbit 5 5 r r p ↔ q ∈ closedUnion r ∧
      ∃ i : Fin 5, ∃ x ∈ O, q = zeta ^ (i : ℕ) * (p + 1) - 1 + 2 * E * x) ↔
        necklaceRadius 5 ≤ r := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ mem_orbit_iff_of_necklaceRadius_le h hp⟩
  by_contra! hlt
  have hsub : closedUnion r ⊆ closedUnion (necklaceRadius 5) :=
    union_subset_union (closedBall_subset_closedBall hlt.le) (closedBall_subset_closedBall hlt.le)
  have hd := allDense_necklaceRadius_five.2 p (hsub hp)
  apply (five_obstructions hr hlt (closedUnion r) (.inl rfl)).2.1
  refine ⟨p, hp, (denseOrbit_iff_openUnion_subset hr).mpr ?_⟩
  intro q hq
  have ho : IsOpen (openUnion r) := isOpen_ball.union isOpen_ball
  have hq' := hd (hsub (openUnion_subset_closedUnion _ hq))
  exact closure_mono (show orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) p ∩ openUnion r ⊆
      orbit 5 5 r r p from fun y hy ↦ (h y).mpr
        ⟨openUnion_subset_closedUnion _ hy.2, global_bound hy.1⟩)
    (ho.closure_inter ⟨hq', hq⟩)

end TDCSG.Five

end
