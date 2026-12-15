/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.FiniteFreedom
import TDCSG.CriticalRadius.ActiveTripleItinerary

/-!
# Checks for signed free-ball separation at order eight
-/

open Set Metric TDCSG.Physics.SpinWrap TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling

#print axioms freeBall
#print axioms mem_freeBall
#print axioms siteBound
#print axioms block_frame
#print axioms block_gap
#print axioms freeBall_card
#print axioms siteBound_le
#print axioms endpoint_bound
#print axioms fibre_bound
#print axioms matching_bound
#print axioms free_ball_cost
#print axioms spin_ball_cost
#print axioms distinguish_cost
#print axioms eventual_collision
#print axioms no_free_fibres
#print axioms no_free_orbit

example : (freeBall 20).card = 6973568801 := by
  have h := freeBall_card 20
  norm_num at h
  omega

example (x : Fin 3 → ℂ) (u : Bool → Word) (hu : ∀ i, (u i).length ≤ 8) :
    ¬InjOn (fun g j v ↦ FreeGroup.lift (fun i ↦ (eval 8 8 128 (u i)).2) g
      (frame (x j) v)) {g | g.toWord.length ≤ 100} := by
  intro hinj
  have h := spin_ball_cost (by decide : 3 ≤ Nat.lcm 8 8) (by norm_num) x u hu hinj
  norm_num [siteBound, show Nat.totient 8 = 4 by decide] at h

example (u : Bool → Word) (X : FreeGroup Bool ↪ ℂ)
    (hx : ∀ g, X g ∈ ball 0 (1 / 10))
    (hf : ∀ g : FreeGroup Bool, g.toWord.length ≤ 20 → ∀ v,
      FreeGroup.lift (fun i ↦ (eval 8 8 128 (u i)).2) g (frame (X 1) v) = frame (X g) v) :
    ∃ i, 2610 ≤ (u i).length := by
  by_contra! h
  have hu : ∀ i, (u i).length ≤ 2609 := by intro i; specialize h i; omega
  have hcost := distinguish_cost (by decide : 3 ≤ Nat.lcm 8 8) (by norm_num)
    (by norm_num) u hu X hx hf
  norm_num [siteBound, show Nat.totient 8 = 4 by decide] at hcost

section Recurrence

-- Equal active words at equal slopes constrain the distance between their start indices.
open Complex TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.ProjectionHeight
open TDCSG.CriticalRadius.ActiveTriple TDCSG.Supercritical
example {m n s t k : ℕ} {p : ℂ} {R : ℝ} (h : Admissible m n)
    (a : ActiveFrameRay m n p R) (hst : s < t) (he : (a.frame s).1 = (a.frame t).1)
    (hm : ∀ i ≤ k, a.center (s + i) = a.center (t + i)) :
    1 ≤ 2 * √(R ^ 2 - threshold m n k ^ 2) *
      (2 * ((t - s : ℕ) : ℝ)) ^ ((m.lcm n).totient / 2 - 1) := by
  have hP := three_le_lcm h
  have hN : m.lcm n ≠ 0 := by omega
  have hc : a.center s = a.center t := by simpa using hm 0 (Nat.zero_le _)
  have hnorm := norm_eq_one_of_pow_eq_one (a.pow_eq_one t) hN
  have hy : (a.frame s).2 ≠ (a.frame t).2 := fun hy ↦
    hst.ne (a.injective (Prod.ext he hy))
  have heq : ‖a.test s - a.test t‖ = dist (site a s) (site a t) := by
    simp only [ActiveFrameRay.test, pullbackCenter, hc, he, ← sub_div,
      sub_sub_sub_cancel_left, norm_div, hnorm, div_one, site, dist_eq_norm,
      add_sub_add_left_eq_sub]
    exact norm_sub_rev _ _
  have hne : a.test s - a.test t ≠ 0 := by
    rw [← norm_ne_zero_iff, heq, site, site, he, dist_eq_norm, add_sub_add_left_eq_sub]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  have hb := a.cyclotomicSize_test_sub (s := s) (L := t - s) (i := s) (j := t)
    hN le_rfl (by omega) hst.le (by omega)
  have hgap := hb.one_le_mul_pow hP hne
  rw [heq] at hgap
  exact hgap.trans (mul_le_mul_of_nonneg_right (site_bound h a a hm) (by positivity))

end Recurrence

private def size (k : ℕ) := 2 * 3 ^ k - 1

-- At radius 1/10 the patch bound after clearing denominators is (8kD + 7)².
private def blocks (k : ℕ) : ℕ :=
  (Nat.sqrt (25 * size k - 1) + 1 - 7 + (8 * k - 1)) / (8 * k)

-- Eight blocks per generator, physical radius 128. Use 8 slope or 16 phase labels.
private def probes (k labels : ℕ) : ℕ :=
  let bound := labels * (1 + 516 * (32 * k + 1)) ^ 2
  ((List.range (k + 1)).find? fun t ↦ size k ≤ bound ^ t).getD 0

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--check"] do
    throw (IO.userError "usage: FiniteFreedom.lean [--check]")
  IO.println "k   blocks in patch   planar probes   spin probes"
  for (k, b, a, s) in [(5, 3, 1, 1), (10, 22, 1, 1), (20, 2610, 1, 1),
      (40, 77047778, 2, 2), (100, 6345381691213569954352, 4, 4)] do
    let d := blocks k
    unless d == b && (8 * k * (d - 1) + 7) ^ 2 < 25 * size k &&
        25 * size k ≤ (8 * k * d + 7) ^ 2 && probes k 8 == a && probes k 16 == s do
      throw (IO.userError s!"failed check at {k}")
    IO.println s!"{k}   {d}   {a}   {s}"
  unless probes 1000 8 == 32 && probes 1000 16 == 31 do
    throw (IO.userError "failed probe check")
  IO.println "1000   -   32   31"
