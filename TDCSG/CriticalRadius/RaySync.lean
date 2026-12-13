/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RaySplit

/-!
# Resynchronization at the midpoint phase

For two starts with the same physical label, shift their phases in opposite directions
by half the difference of their pulled-back centres. The two physical evaluations agree
there. At a critical radius, arbitrarily close starts in every tail fail to rejoin along
even one branch active at the smaller midpoint radius.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- Starting at `i` and `j`, two nonempty segments end with the same physical label and
displacement, and at least one stays active at the midpoint phase and radius. -/
def SwitchRayResynchronizes (r : ℝ) (p : ℂ) (a c : ℕ → ℂ) (i j : ℕ) : Prop :=
  ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ c (i + m) = c (j + k) ∧
    a (i + m) - a i = a (j + k) - a j ∧
      ((∀ l ≤ m, dist (p - (a j - a i) / 2) (a (i + l)) ≤
        √(r ^ 2 - dist (a i) (a j) ^ 2 / 4)) ∨
       (∀ l ≤ k, dist (p + (a j - a i) / 2) (a (j + l)) ≤
        √(r ^ 2 - dist (a i) (a j) ^ 2 / 4)))

/-- Exchanging the starts interchanges the two midpoint phases. -/
theorem SwitchRayResynchronizes.symm {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} {i j : ℕ}
    (h : SwitchRayResynchronizes r p a c i j) : SwitchRayResynchronizes r p a c j i := by
  obtain ⟨m, k, hm, hk, hc, ha, hor⟩ := h
  refine ⟨k, m, hk, hm, hc.symm, ha.symm, ?_⟩
  rw [← neg_sub (a j) (a i), neg_div, sub_neg_eq_add, ← sub_eq_add_neg, dist_comm (a j)]
  exact hor.symm

/-- A block active at a new phase and radius preserves the orbit of its first evaluation. -/
private theorem IsSwitchRay.eval_block {n : ℕ} {r s : ℝ} {p q : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) {i m : ℕ} (ha : ∀ l ≤ m, dist q (a (i + l)) ≤ s) :
    c (i + m) + (q - a (i + m)) ∈ orbit n n s s (c i + (q - a i)) := by
  induction m with
  | zero => exact mem_orbit_self _ _ _ _ _
  | succ m ih =>
    obtain ⟨k, hk⟩ := h.step (i + m)
    apply (orbit_eq_of_mem (ih fun l hl ↦ ha l (Nat.le_succ_of_le hl))).subset
    exact CosetWalk.switch_eval_mem_orbit (h.center _) (h.center _)
      (ha m (Nat.le_succ m)) (ha _ le_rfl) hk

/-- A nonzero gap between starts with a common label persists at some later pair
which cannot resynchronize. -/
theorem IsSwitchRay.exists_not_resynchronizes_of_pair {n : ℕ} (hn : n ≠ 0) {p : ℂ}
    {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c) {i j : ℕ}
    (hne : a i ≠ a j) (hc : c i = c j) :
    ∃ u v, i ≤ u ∧ j ≤ v ∧ a v - a u = a j - a i ∧ c u = c v ∧
      ¬ SwitchRayResynchronizes (criticalRadius n) p a c u v := by
  let d := a j - a i
  let s := √(criticalRadius n ^ 2 - ‖d‖ ^ 2 / 4)
  let q := p - d / 2
  let x (u : ℕ) := c u + (q - a u)
  have hr : 0 < criticalRadius n :=
    zero_lt_one.trans_le (one_le_criticalRadius ⟨_, infinite_GG_of_infinite_orbit h.infinite_orbit⟩)
  have hs : s < criticalRadius n :=
    (Real.sqrt_lt' hr).2 (sub_lt_self _ (div_pos (sq_pos_of_pos
      (norm_pos_iff.2 (sub_ne_zero.2 hne.symm))) (by norm_num)))
  have hO : (orbit n n s s (x i)).Finite := by
    let _ := finite_GG_of_lt_criticalRadius hs
    rw [← image_reachableFrames_eq_orbit hn]
    have hcard := encard_reachableFrames_le_card (r := s) hn (x i)
    rw [← Nat.cast_mul] at hcard
    exact (finite_of_encard_le_coe hcard).image _
  -- Maximize the first index within a single subcritical orbit at the fixed gap.
  let S := {u | i ≤ u ∧ x u ∈ orbit n n s s (x i) ∧
    ∃ v ≥ j, a v - a u = d ∧ c u = c v}
  have hinj : Function.Injective fun u ↦ (c u, x u) := by
    intro u v huv
    obtain ⟨he, he'⟩ := Prod.mk.inj huv
    unfold x at he'
    rw [he, add_right_inj, sub_right_inj] at he'
    exact h.injective (Prod.ext he' he)
  have hC : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  have hS : S.Finite := ((hC.prod hO).preimage hinj.injOn).subset fun u hu ↦ ⟨h.center u, hu.2.1⟩
  have hi : i ∈ S := ⟨le_rfl, mem_orbit_self _ _ _ _ _, j, le_rfl, rfl, hc⟩
  obtain ⟨u, ⟨hu, hx, v, hv, hd, he⟩, hmax⟩ := S.exists_max_image id hS ⟨i, hi⟩
  refine ⟨u, v, hu, hv, hd, he, ?_⟩
  rintro ⟨m, k, hm, hk, hlabel, hdisp, hor⟩
  rw [dist_eq_norm', hd] at hor
  have hd' : a (v + k) - a (u + m) = d := by rw [← hd]; linear_combination -hdisp
  have heval (u v : ℕ) (hd : a v - a u = d) (he : c u = c v) :
      x u = c v + (p + d / 2 - a v) := by
    unfold x q
    rw [he, ← hd]
    ring
  have hmem : x (u + m) ∈ orbit n n s s (x u) := by
    rcases hor with hleft | hright
    · exact h.eval_block hleft
    · rw [heval _ _ hd' hlabel, heval _ _ hd he]
      exact h.eval_block hright
  have hu' : u + m ∈ S := ⟨hu.trans (Nat.le_add_right _ _), (orbit_eq_of_mem hx).subset hmem,
    v + k, hv.trans (Nat.le_add_right _ _), hd', hlabel⟩
  exact (Nat.lt_add_of_pos_right hm).not_ge (hmax _ hu')

/-- Any finite colouring gives arbitrarily close distinct starts of the same colour
and physical label, even after discarding a finite prefix. -/
theorem IsSwitchRay.exists_close_starts {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) {ι : Type*} {l : ℕ → ι} (hl : (range l).Finite)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ a i ≠ a j ∧ dist (a i) (a j) < ε ∧ c i = c j ∧ l i = l j := by
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall p r).totallyBounded (ε / 2) (half_pos hε)
  have hnear (i : ℕ) : ∃ b ∈ T, a i ∈ ball b (ε / 2) := by
    have hi : a i ∈ closedBall p r :=
      mem_closedBall.2 ((dist_comm _ _).trans_le (h.active i))
    obtain ⟨z, hz, hmem⟩ := mem_iUnion₂.1 (hcover hi)
    exact ⟨z, hz, hmem⟩
  choose b hb hdist using hnear
  have hC : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  have hmap : MapsTo (fun i ↦ (b i, c i, l i)) (Ici N)
      (T ×ˢ {leftCenter, rightCenter} ×ˢ range l) := fun i _ ↦ ⟨hb i, h.center i, mem_range_self i⟩
  obtain ⟨i, hi, j, hj, hij, he⟩ :=
    (Ici_infinite N).exists_ne_map_eq_of_mapsTo hmap (hT.prod (hC.prod hl))
  obtain ⟨hb', he'⟩ := Prod.mk.inj he
  obtain ⟨hc, hlabel⟩ := Prod.mk.inj he'
  have hne : a i ≠ a j := fun h' ↦ hij (h.injective (Prod.ext h' hc))
  have hclose : dist (a i) (a j) < ε := by
    have hdi := mem_ball.1 (hdist i)
    rw [hb'] at hdi
    exact (dist_triangle_right _ _ (b j)).trans_lt
      ((add_lt_add hdi (mem_ball.1 (hdist j))).trans_eq (add_halves ε))
  exact ⟨i, j, hi, hj, hne, hclose, hc, hlabel⟩

/-- In every tail of a critical switch ray there are arbitrarily close distinct starts
with the same physical label that cannot resynchronize at the midpoint radius. -/
theorem IsSwitchRay.exists_not_resynchronizes {n : ℕ} (hn : n ≠ 0) {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ a i ≠ a j ∧ dist (a i) (a j) < ε ∧ c i = c j ∧
      ¬ SwitchRayResynchronizes (criticalRadius n) p a c i j := by
  obtain ⟨i, j, hi, hj, hne, hclose, hc, _⟩ :=
    h.exists_close_starts (l := fun _ ↦ ()) finite_range_const N ε hε
  obtain ⟨u, v, hu, hv, hd, hc', hfail⟩ := h.exists_not_resynchronizes_of_pair hn hne hc
  have heq : dist (a u) (a v) = dist (a i) (a j) := by rw [dist_eq_norm', hd, ← dist_eq_norm']
  exact ⟨u, v, le_trans hi hu, le_trans hj hv, dist_pos.1 (heq.symm ▸ dist_pos.2 hne),
    heq.trans_lt hclose, hc', hfail⟩

end TDCSG.CriticalRadius

end
