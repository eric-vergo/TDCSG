/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.IntrinsicCost
public import TDCSG.Walls.Visible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Intrinsic cost of an observable fivefold wall

The upper bound applies to every physical word. For the converse, one exposed
terminal test gives a whole arc of discontinuities for the same word. Central
reflection exchanges the two disjoint families of centres.
-/

@[expose] public section

open Set Metric Topology TDCSG.Family TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Exterior

private theorem afterLetter_replicate (l : Letter) (u : ℕ) (w : List Letter) :
    afterLetter l (List.replicate u l ++ w) = afterLetter l w := by
  induction u with
  | zero => rfl
  | succ u ih => simp [List.replicate_succ, afterLetter, changes, ih]

private theorem switches_append (w : List Letter) (l : Letter) (v : List Letter) :
    switches (w ++ l :: v) = switches (w ++ [l]) + afterLetter l v := by
  cases w with
  | nil => simp [switches, afterLetter]
  | cons k w =>
    simp only [List.cons_append, switches]
    induction w generalizing k with
    | nil => simp [afterLetter]
    | cons i w ih =>
        rw [List.cons_append, List.cons_append, afterLetter, afterLetter, ih, add_assoc]

/-- The terminal test closes the last pair and the first letter incurs no charge. -/
theorem RunPairs.switches_snoc {allowed : ℕ → Prop} {n : ℕ} {w : List Letter}
    (h : RunPairs allowed [] n w) : switches (w ++ [.a]) = 2 * n := by
  induction h with
  | zero => rfl
  | @snoc m w u v _ hu hv _ _ ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    simp only [extend, List.append_assoc, List.replicate_succ,
      List.cons_append]
    rw [switches_append, ih, afterLetter_replicate, afterLetter, afterLetter_replicate]
    change 2 * m + (1 + (1 + 0)) = _
    omega

private def exchange : Letter → Letter
  | .a => .b
  | .aInv => .bInv
  | .b => .a
  | .bInv => .aInv

private theorem switches_exchange (w : List Letter) :
    switches (w.map exchange) = switches w := by
  cases w with
  | nil => rfl
  | cons l w =>
    simp only [List.map_cons, switches]
    induction w generalizing l with
    | nil => rfl
    | cons k w ih =>
      have he : changes (exchange l) (exchange k) = changes l k := by
        cases l <;> cases k <;> rfl
      rw [List.map_cons, afterLetter, afterLetter, he, ih]

private theorem run_exchange (r : ℝ) (w : List Letter) (x : ℂ) :
    run 5 r (w.map exchange) (-x) = -run 5 r w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    have hc : (exchange l).center = -l.center := by
      cases l <;> simp [exchange, Letter.center, leftCenter, rightCenter]
    have hf : (exchange l).factor 5 = l.factor 5 := by cases l <;> rfl
    have hs : step 5 r (exchange l) (-x) = -step 5 r l x := by
      simp only [step, hc, dist_neg_neg, Letter.glob, hf]
      split <;> ring
    rw [List.map_cons, run, hs, ih, run]

theorem Observable.neg {r : ℝ} {m : ℕ} {c : ℂ} (h : Observable r m c) :
    Observable r m (-c) := by
  obtain ⟨w, hw, hi⟩ := h
  refine ⟨w.map exchange, by rwa [switches_exchange], ?_⟩
  apply (hi.image (neg_injective.injOn)).mono
  rintro _ ⟨x, ⟨hx, hd⟩, rfl⟩
  refine ⟨by rwa [dist_neg_neg], fun he ↦ hd ?_⟩
  have ht : ContinuousAt (fun z ↦ -run 5 r (w.map exchange) (-z)) x :=
    (he.comp (continuousAt_id.neg)).neg
  simpa only [run_exchange, neg_neg] using ht

private theorem infinite_arc {U : Set ℂ} {c x : ℂ} {r : ℝ}
    (hr : 0 < r) (ho : IsOpen U) (hx : x ∈ U ∩ sphere c r) :
    (U ∩ sphere c r).Infinite := by
  have hd := mem_sphere.mp hx.2
  rw [dist_eq_norm] at hd
  have hn : x - c ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne hr.ne')
  let f : ℝ → ℂ := fun t ↦ c + (x - c) * (Circle.exp t : ℂ)
  have hf : Continuous f := by unfold f; fun_prop
  let s := Icc (-(Real.pi / 2)) (Real.pi / 2) ∩ f ⁻¹' U
  have hs : s ∈ 𝓝 (0 : ℝ) := Filter.inter_mem (Icc_mem_nhds (by linarith [Real.pi_pos])
    (by positivity)) ((ho.preimage hf).mem_nhds (by simpa [f] using hx.1))
  have hi : InjOn f s := by
    intro t ht u hu he
    apply Circle.exp_injOn_Icc (by linarith [Real.pi_pos] :
      Real.pi / 2 - -(Real.pi / 2) < 2 * Real.pi) ht.1 hu.1
    exact Subtype.ext (mul_left_cancel₀ hn (add_left_cancel he))
  apply ((infinite_of_mem_nhds 0 hs).image hi).mono
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨ht.2, by rw [mem_sphere, dist_eq_norm]; simp [f, hd]⟩

/-- Every exposed terminal jump supplies infinitely many discontinuities
of the same word on its test circle. -/
theorem VisibleCenter.observable {r : ℝ} {m : ℕ} {c : ℂ} (hr : 0 < r)
    (h : VisibleCenter r m c) : Observable r m c := by
  obtain ⟨n, hn, w, hw, rfl, x, hx, hc, _⟩ := h
  obtain ⟨U, ho, hu, hj⟩ := exposed_arc (by decide : 1 < 5) hr hx hc
  refine ⟨w ++ [.a], by rw [hw.switches_snoc]; omega, ?_⟩
  have hi := infinite_arc (c := pull 5 w .a) (x := x) hr ho hu
  apply hi.mono
  intro z hz
  exact ⟨hz.2, (hj z hz).2.2⟩

/-- Exact classification using the action of arbitrary words at the given switch budget. -/
theorem observable_iff {r : ℝ} (hr : 0 < r) (m : ℕ) (c : ℂ) :
    Observable r m c ↔ ∃ a : Label, weight a = 0 ∧ switchLength a ≤ 2 * m ∧
      (c = -1 + 2 * proj a ∨ c = -(-1 + 2 * proj a)) := by
  refine ⟨Observable.exists_label, ?_⟩
  rintro ⟨a, ha, hb, he⟩
  have h := ((visibleCenter_iff hr m _).mpr ⟨a, ha, hb, rfl⟩).observable hr
  rcases he with rfl | rfl
  · exact h
  · exact h.neg

/-- The two layers are disjoint. An integral vector projecting to zero
cannot have weight one. -/
theorem left_ne_right {a b : Label} (ha : weight a = 0) (hb : weight b = 0) :
    -1 + 2 * proj a ≠ -(-1 + 2 * proj b) := by
  intro he
  let d := basis 0 - (a + b)
  have hw : weight d = 1 := by simp [d, ha, hb]
  have hp : proj d = 0 := by
    unfold d
    rw [map_sub, map_add, proj_basis, dir_zero]
    linear_combination -he / 2
  have hs : proj (fun _ ↦ 1) = 0 := by
    simp only [proj_apply, Int.cast_one, one_mul, dir]
    rw [Fin.sum_univ_eq_sum_range, isPrimitiveRoot_zeta.geom_sum_eq_zero (by decide)]
  have h : (5 : ℕ) • d = (fun _ ↦ 1 : Label) := by
    apply eq_of_weight_proj
    · rw [map_nsmul, hw, weight_apply]
      simp
    · rw [map_nsmul, hp, smul_zero, hs]
  have hz := congrFun h 0
  change (5 : ℕ) • d 0 = (1 : ℤ) at hz
  rw [nsmul_eq_mul] at hz
  omega

theorem observable_left_iff {r : ℝ} (hr : 0 < r) (m : ℕ) (a : Label) (ha : weight a = 0) :
    Observable r m (-1 + 2 * proj a) ↔ switchLength a ≤ 2 * m := by
  rw [observable_iff hr]
  refine ⟨?_, fun h ↦ ⟨a, ha, h, .inl rfl⟩⟩
  rintro ⟨b, hb, hl, he | he⟩
  · have : a = b := eq_of_weight_proj (ha.trans hb.symm) (by linear_combination he / 2)
    rwa [this]
  · exact (left_ne_right ha hb he).elim

theorem observable_right_iff {r : ℝ} (hr : 0 < r) (m : ℕ) (a : Label) (ha : weight a = 0) :
    Observable r m (-(-1 + 2 * proj a)) ↔ switchLength a ≤ 2 * m := by
  rw [← observable_left_iff hr m a ha]
  exact ⟨fun h ↦ by simpa using h.neg, Observable.neg⟩

end TDCSG.Exterior

end
