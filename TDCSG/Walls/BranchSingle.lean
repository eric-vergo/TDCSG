/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ExteriorInfinity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Surviving jumps of completed words

If the unrestricted itinerary has one contact block, a nontrivial rotation in
that block survives every remaining test. The actual suffix on the boundary
can have a different itinerary. Only its injectivity matters there.
-/

@[expose] public section

open Set Metric Filter Topology TDCSG.Family

namespace TDCSG.Exterior.Branch

variable {n k : ℕ} {r : ℝ} {u v : List Letter} {l : Letter} {x : ℂ}

/-- An active limiting itinerary can be continued through a strictly active suffix. -/
theorem discontinuous_append (hu : x ∈ closure {z | Active n r u z})
    (hne : run n r u x ≠ globalWord n u x) (hv : Active n r v (globalWord n u x)) :
    ¬ ContinuousAt (run n r (u ++ v)) x := by
  have hh : x ∈ closure {z | Active n r (u ++ v) z} := by
    apply closure_mono (s := globalWord n u ⁻¹' {z | Active n r v z} ∩ {z | Active n r u z})
    · rintro z ⟨hz, hu'⟩
      rw [mem_ofPred_eq, active_append, Active.run_eq hu']
      exact ⟨hu', hz⟩
    exact ((isOpen_active n r v).preimage (isometry_global n u).continuous).inter_closure
      ⟨hv, hu⟩
  have hd : run n r (u ++ v) x ≠ globalWord n (u ++ v) x := by
    rw [run_append, globalWord_append, ← hv.run_eq]
    intro h
    apply hne
    simpa only [run_inverse] using congrArg (run n r (v.reverse.map inverseLetter)) h
  intro h
  have ht := (h.sub (isometry_global n (u ++ v)).continuous.continuousAt).eventually_ne
    (sub_ne_zero.mpr hd)
  obtain ⟨z, hz, hz'⟩ := ((mem_closure_iff_frequently.mp hh).and_eventually ht).exists
  exact hz' (sub_eq_zero.mpr (Active.run_eq hz))

theorem global_block (n k : ℕ) (l : Letter) (x : ℂ) :
    globalWord n (List.replicate k l) x = l.center + l.factor n ^ k * (x - l.center) := by
  induction k generalizing x with
  | zero => simp [globalWord]
  | succ k ih => rw [List.replicate_succ, globalWord, ih, Letter.glob, pow_succ]; ring

theorem run_block (n k : ℕ) (r : ℝ) (l : Letter) (x : ℂ) :
    run n r (List.replicate k l) x =
      if r < dist x l.center then globalWord n (List.replicate k l) x else x := by
  induction k generalizing x with
  | zero => simp [run, globalWord]
  | succ k ih =>
    rw [List.replicate_succ, run, globalWord, ih]
    by_cases h : r < dist x l.center <;> simp [step, h, Letter.dist_glob]

theorem factor_pow_eq_one (hn : 0 < n) (l : Letter) (k : ℕ) :
    l.factor n ^ k = 1 ↔ n ∣ k := by
  have h := Complex.isPrimitiveRoot_exp n hn.ne'
  cases l <;> simp only [Letter.factor, Complex.exp_neg] <;>
    first | exact h.pow_eq_one_iff_dvd k | exact h.inv.pow_eq_one_iff_dvd k

theorem run_block_eq_self (hn : 0 < n) (hk : n ∣ k) (r : ℝ) (l : Letter) (x : ℂ) :
    run n r (List.replicate k l) x = x := by
  simp [run_block, global_block, (factor_pow_eq_one hn _ _).mpr hk]

/-- A nonidentity block at the unique unrestricted contact forces a final jump. -/
theorem discontinuous_block_of_not_dvd (hn : 0 < n) (hk : ¬ n ∣ k) (hr : 0 < r)
    (hu : Active n r u x) (hc : dist x (pull n u l) = r)
    (hv : Active n r v (globalWord n (u ++ List.replicate k l) x)) :
    ¬ ContinuousAt (run n r (u ++ List.replicate k l ++ v)) x := by
  have hpos : 0 < k := Nat.pos_of_ne_zero fun h ↦ hk (h ▸ dvd_zero n)
  apply discontinuous_append _ _ hv
  · have he : {z | Active n r (u ++ List.replicate k l) z} =
        {z | Active n r (u ++ [l]) z} := by
      simp only [active_iff, walls_block n u l hpos, walls_snoc]
    rw [he]
    exact (contact_sides hr hu hc).1.1
  · rw [dist_pull] at hc
    have hd : globalWord n u x - l.center ≠ 0 :=
      sub_ne_zero.mpr (dist_pos.mp (hc.symm ▸ hr))
    rw [run_append, hu.run_eq, run_block, ite_eq_right (not_lt.mpr hc.le), globalWord_append,
      global_block]
    intro he
    apply hk
    apply (factor_pow_eq_one hn l k).mp
    apply mul_right_cancel₀ hd
    rw [one_mul]
    exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans he.symm)

theorem discontinuous_block (hk : 0 < k) (hkn : k < n) (hr : 0 < r)
    (hu : Active n r u x) (hc : dist x (pull n u l) = r)
    (hv : Active n r v (globalWord n (u ++ List.replicate k l) x)) :
    ¬ ContinuousAt (run n r (u ++ List.replicate k l ++ v)) x :=
  discontinuous_block_of_not_dvd (hk.trans hkn)
    (fun h ↦ hkn.not_ge (Nat.le_of_dvd hk h)) hr hu hc hv

theorem discontinuous_single (hn : 1 < n) (hr : 0 < r)
    (hu : Active n r u x) (hc : dist x (pull n u l) = r)
    (hv : Active n r v (globalWord n (u ++ [l]) x)) :
    ¬ ContinuousAt (run n r (u ++ [l] ++ v)) x :=
  discontinuous_block Nat.one_pos hn hr hu hc hv

end TDCSG.Exterior.Branch

end
