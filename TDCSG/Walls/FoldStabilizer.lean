/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Cloud
public import TDCSG.Supercritical.FiveEndpoint
import all TDCSG.Physics.CloudGlobal
import TDCSG.Physics.ExteriorCuts
import TDCSG.Walls.OrbitDensity
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Point stabilizers determine the point at the necklace radius and above

Even one-way inclusion of stabilizers forces equality of the points.
A rotation at its own centre preserves the distance to the other point.
Dense access to a punctured neighbourhood of that centre then bounds
the distance by the disk radius.
-/

@[expose] public section

open Set Metric Equiv TDCSG.CriticalRadius TDCSG.Supercritical

namespace TDCSG.Five

variable {r : ℝ} {p q : ℂ}

/-- Every motion of `p` forces motion of `q`, equivalently the stabilizer
of `q` is contained in that of `p`. -/
private def Sync (r : ℝ) (p q : ℂ) : Prop :=
  ∀ g : GG 5 5 r r, g.val q = q → g.val p = p

private theorem Sync.step (h : Sync r p q) (l : Letter) :
    Sync r (l.perm 5 r p) (l.perm 5 r q) := by
  let s : GG 5 5 r r := ⟨l.perm 5 r, l.perm_mem_GG 5 r⟩
  intro g
  have hh := h (s⁻¹ * g * s)
  change (s.val⁻¹ (g.val (s.val q)) = q → s.val⁻¹ (g.val (s.val p)) = p) at hh
  rw [Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq] at hh
  exact hh

private theorem idle_of_notMem {l : Letter} (hq : q ∉ closedBall l.center r) :
    l.perm 5 r q = q := by
  have hfix : diskPerm 5 l.center r q = q := diskRotation_of_notMem hq
  cases l
  · exact hfix
  · exact Perm.inv_eq_iff_eq.mpr hfix.symm
  · exact hfix
  · exact Perm.inv_eq_iff_eq.mpr hfix.symm

private theorem Sync.inside (h : Sync r p q) {l : Letter}
    (hp : p ∈ closedBall l.center r) (hne : p ≠ l.center) :
    q ∈ closedBall l.center r := by
  by_contra hq
  have he : l.perm 5 r p = p := h ⟨_, l.perm_mem_GG 5 r⟩ (idle_of_notMem hq)
  rw [Letter.perm_apply_of_mem hp, Letter.glob] at he
  apply mul_ne_zero (sub_ne_zero.mpr (Exterior.factor_ne_one (by decide : 1 < 5) l))
    (sub_ne_zero.mpr hne)
  linear_combination he

private theorem Sync.dist_step (h : Sync r p q) {l : Letter}
    (hp : p ∈ closedBall l.center r) : dist (l.perm 5 r p) (l.perm 5 r q) = dist p q := by
  by_cases he : p = l.center
  · have hf : l.perm 5 r p = p := by rw [Letter.perm_apply_of_mem hp, he]; simp [Letter.glob]
    rw [hf, he]
    by_cases hq : q ∈ closedBall l.center r
    · rw [Letter.perm_apply_of_mem hq, dist_comm, Letter.dist_glob, dist_comm]
    · rw [idle_of_notMem hq]
  rw [Letter.perm_apply_of_mem hp, Letter.perm_apply_of_mem (h.inside hp he),
    Letter.glob, Letter.glob, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub,
    norm_mul, Letter.norm_factor, one_mul, sub_sub_sub_cancel_right, dist_eq_norm]

private theorem Sync.walk (h : Sync r p q) {w : List Letter} (hw : WordValid 5 r w p p) :
    Sync r (globalWord 5 w p) (applyWord 5 r w q) ∧
      dist (globalWord 5 w p) (applyWord 5 r w q) = dist p q := by
  induction w generalizing p q with
  | nil => exact ⟨h, rfl⟩
  | cons l w ih =>
    obtain ⟨hp, -, ht⟩ := hw
    have hs := h.step l
    have hd := h.dist_step hp
    rw [Letter.perm_apply_of_mem hp] at hs hd
    obtain ⟨h₁, h₂⟩ := ih hs ht
    exact ⟨h₁, h₂.trans hd⟩

private theorem Sync.bound (h : Sync r p q) (hr : necklaceRadius 5 ≤ r)
    (hp : p ∈ closedUnion r) : dist p q ≤ r := by
  by_contra! hlt
  let ε := min 1 ((dist p q - r) / 3)
  have he : 0 < ε := lt_min zero_lt_one (by linarith)
  have he' : ε ≤ 1 := min_le_left ..
  have he'' : ε ≤ (dist p q - r) / 3 := min_le_right ..
  have hr' := two_lt_necklaceRadius_five.trans_le hr
  let y := leftCenter + (ε : ℂ)
  have hy : dist y leftCenter = ε := by
    rw [dist_eq_norm, show y - leftCenter = (ε : ℂ) by unfold y; ring,
      Complex.norm_real, Real.norm_of_nonneg he.le]
  have hym : y ∈ closedUnion r := .inl (mem_closedBall.mpr (by linarith))
  obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp ((allDense_five hr).2 p hp hym) ε he
  have hne : z ≠ leftCenter := by rintro rfl; linarith
  have hz' : dist z leftCenter < 2 * ε := by
    linarith [dist_triangle z y leftCenter, dist_comm y z]
  obtain ⟨w, hw, rfl⟩ := exists_valid_of_mem hz
  obtain ⟨hs, hd⟩ := h.walk hw
  have hq := hs.inside (l := .a) (mem_closedBall.mpr (by
    change dist _ leftCenter ≤ r; linarith)) hne
  change dist (applyWord 5 r w q) leftCenter ≤ r at hq
  linarith [dist_triangle_right (globalWord 5 w p) (applyWord 5 r w q) leftCenter]

private theorem Sync.valid (h : Sync r p q) (hd : dist p q ≤ r)
    {w : List Letter} (hw : WordValid 5 r w p p) : WordValid 5 r w q q := by
  induction w generalizing p q with
  | nil => trivial
  | cons l w ih =>
    obtain ⟨hp, -, ht⟩ := hw
    have hq : q ∈ closedBall l.center r := by
      by_cases he : p = l.center
      · rw [mem_closedBall, ← he, dist_comm]; exact hd
      exact h.inside hp he
    have hs := h.step l
    have hb := (h.dist_step hp).trans_le hd
    rw [Letter.perm_apply_of_mem hp, Letter.perm_apply_of_mem hq] at hs hb
    exact ⟨hq, hq, ih hs hb ht⟩

/-- Unrestricted fivefold words realizing pure translations send any point to a dense set. -/
theorem dense_translations (p : ℂ) :
    Dense {y | ∃ w, ∀ z, globalWord 5 w z = z + (y - p)} := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (Exterior.dense_globalWord five_admissible (-1)).exists_dist_lt
    (y - p - 1) hε
  obtain ⟨_, _, ht, he⟩ := globalWord_form w
  obtain ⟨v, hv⟩ := exists_globalWord_form 0 ht
  refine ⟨p + (globalWord 5 w (-1) + 1), ⟨v, fun z ↦ ?_⟩, ?_⟩
  · rw [hv, he, pow_zero, neg_add_cancel, mul_zero]
    ring
  · rw [dist_eq_norm] at hw ⊢
    convert hw using 2
    ring

private theorem Sync.translate (h : Sync r p q) (hr : necklaceRadius 5 ≤ r)
    (hp : p ∈ closedUnion r) (hq : q ∈ closedUnion r) :
    ∀ y ∈ closedUnion r, y + (q - p) ∈ closedUnion r := by
  have hr' : 0 < r := by linarith [two_lt_necklaceRadius_five]
  change closedUnion r ⊆ (fun y ↦ y + (q - p)) ⁻¹' closedUnion r
  have hc : IsClosed ((fun y ↦ y + (q - p)) ⁻¹' closedUnion r) :=
    (isClosed_closedUnion r).preimage (by fun_prop)
  nth_rw 1 [← closure_openUnion hr']
  refine closure_minimal ?_ hc
  have ho : IsOpen (openUnion r) := isOpen_ball.union isOpen_ball
  intro y hy
  refine closure_minimal ?_ hc (ho.closure_inter ⟨dense_translations p y, hy⟩)
  rintro z ⟨⟨w, hw⟩, hz⟩
  have he : globalWord 5 w p = z := by rw [hw]; ring
  obtain ⟨v, hv, heq⟩ := valid_word_of_mem_closedUnion hr hp w
    (by rw [he]; exact openUnion_subset_closedUnion _ hz)
  have hq' := h.valid (h.bound hr hp) hv
  have hh := closure_orbit_subset_closedUnion hq
    (subset_closure (applyWord_mem_orbit v (mem_orbit_self 5 5 r r q)))
  rw [IntervalWalk.applyWord_eq_globalWord_of_valid hq', heq, hw] at hh
  change z + (q - p) ∈ closedUnion r
  rwa [show z + (q - p) = q + (z - p) by ring]

/-- Two comparable point stabilizers in the closed union must come from
the same point, even at the exact necklace threshold. -/
theorem eq_of_stabilizer_inclusion (hr : necklaceRadius 5 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (h : ∀ g : GG 5 5 r r, g.val q = q → g.val p = p) :
    p = q := by
  have hc : IsCompact (closedUnion r) :=
    (isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)
  let f : ℂ → ℝ := fun z ↦ (z * star (q - p)).re
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn ⟨p, hp⟩ hf.continuousOn
  have hs := Sync.translate h hr hp hq x hx
  have hb : f (x + (q - p)) ≤ f x := hm hs
  unfold f at hb
  rw [add_mul, Complex.add_re, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hb
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q - p)] :
    ‖q - p‖ = 0))).symm

/-- On the entire closed union, the set of group elements fixing a point
determines it uniquely, including at the exact necklace threshold. -/
theorem stabilizer_injective (hr : necklaceRadius 5 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (h : ∀ g : GG 5 5 r r, g.val p = p ↔ g.val q = q) :
    p = q :=
  eq_of_stabilizer_inclusion hr hp hq fun g ↦ (h g).mpr

/-- One can prescribe which of two distinct sites stays fixed. -/
theorem exists_fix_move (hr : necklaceRadius 5 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    ∃ g : GG 5 5 r r, g.val p = p ∧ g.val q ≠ q := by
  by_contra! hh
  exact hne (eq_of_stabilizer_inclusion hr hq hp hh).symm

end TDCSG.Five

end
