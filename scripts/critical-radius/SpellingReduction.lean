/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.SpellingReductionMinimum

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Suspension TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling
open TDCSG.CriticalRadius.Sturmian.SpellingReduction

namespace SpellingReductionChecks

theorem two_five (w : Word) {d : ℂ} (hd : d ≠ 0) (hw : ∀ z, point 2 5 w z = z + d)
    (ht : turns w false = 0) :
    ∃ v : Word, Reduces 2 5 (w ++ [(false, 2)]) v ∧ turns v false = 2 ∧ v.length = w.length := by
  let t : Word := [(false, 2)]
  have h : point 2 5 [] = point 2 5 t := by
    have hr : root 2 ^ 2 = 1 := (isPrimitiveRoot_factor (by decide : 2 ≠ 0)).pow_eq_one
    funext z
    simp [point, t, rot, order, hr]
  have h' (z) : point 2 5 (w ++ t) z = z + d := by rw [point_append, ← h, point, hw]
  obtain ⟨v, hv, hl⟩ := SpellingReduction.erase (by decide) (by decide) hd h'
    (List.suffix_append w t) List.nil_suffix h
    (coprime_residues (by decide) (by decide) (by decide) h.symm false)
  exact ⟨v, hv, by simp [hv.sums, t, ht, turns], by simpa [t] using hl⟩

theorem spin_two_five (w : Word) {d : ℂ} (hd : d ≠ 0) (hw : ∀ z, point 2 5 w z = z + d)
    (ht : turns w false = 0) :
    ∃ v : Word, v.length = w.length ∧ turns v false = 2 ∧
      ∀ r : ℝ, 0 < r → ∀ p : ℂ, Active 2 5 r (w ++ [(false, 2)]) p →
        ∀ ψ : Family.SpinFiber,
          (eval 2 5 r v).2 (p, ψ) = (eval 2 5 r (w ++ [(false, 2)])).2 (p, ψ) := by
  obtain ⟨v, hv, he, hl⟩ := two_five w hd hw ht
  exact ⟨v, hl, he, fun _ hr _ hp ↦ hv.spin hr hp⟩

theorem identity_obstruction : ¬ Reduces 2 5 [(false, 2)] [] := by
  intro h
  have e := congrFun h.sums false
  norm_num [turns] at e

theorem seven (w : Word) {d : ℂ} (hd : d ≠ 0) (hw : ∀ z, point 7 7 w z = z + d) :
    ∃ v : Word, Reduces 7 7 w v ∧ v.length < (frames 7 7 v).ncard ∧
      ∀ u t : Word, u <:+ v → t <:+ v → point 7 7 u = point 7 7 t → u = t := by
  obtain ⟨v, hv, _, hs⟩ := exists_shortest 7 7 w
  have he : ∀ z, point 7 7 v z = z + d := by rw [hv.map_eq]; exact hw
  refine ⟨v, hv, hs.length_lt_prime (by decide) hd he, fun u t hu ht e ↦ ?_⟩
  exact hs.simple (by decide) (by decide) hd he hu ht e
    ((root_eq_iff (by decide : 7 ≠ 0) _ _).mpr (prime_residues (by decide) e false))

theorem seven_fourteen (w : Word) :
    {z | ∃ u : Word, point 7 14 u = point 7 14 w ∧ root 7 ^ turns u false = z}.ncard = 7 := by
  rw [ncard_residues (by decide) (by decide),
    multiplicity_of_not_prime_power (by decide) (by decide)]
  decide

theorem four_eight :
    ∃ u : Word, point 4 8 u = id ∧ (¬ (4 : ℤ) ∣ turns u false) ∧ (2 : ℤ) ∣ turns u false := by
  have h : Kernel 4 8 (-1) := by
    rw [kernel_iff (by decide) (by decide),
      multiplicity_prime_power (k := 2) (p := 2) (by decide) (by decide)]
    change (-1 : ℂ) ^ 2 = 1
    norm_num
  obtain ⟨u, hu, he⟩ := h
  refine ⟨u, hu, fun hd ↦ ?_, ?_⟩
  · have hh : IsPrimitiveRoot (root 4) 4 := isPrimitiveRoot_factor (by decide : 4 ≠ 0)
    rw [(hh.zpow_eq_one_iff_dvd _).mpr hd] at he
    norm_num at he
  · have e : point 4 8 u 1 = point 4 8 [] 1 := congrFun hu 1
    simpa [turns] using prime_power_residue (p := 2) (k := 2) (by decide)
      (m := 4) (n := 8) (by decide) false (by decide) (u := u) (v := []) e

theorem golden_two_five :
    ∃ h : ℂ, h ≠ 0 ∧ ∃ A : Set (ℂ → ℂ), A.Finite ∧
      Optimum 2 5 alpha (Prescribed 2 5
        (fun b z ↦ z + (if b then alpha - 1 else alpha) • h)
        (fun _ b ↦ if b then 0 else 2) A) A.ncard := by
  obtain ⟨hp, ho⟩ := alpha_mem_Ioo
  obtain ⟨h, w, hh, ht, hw⟩ := spell_mixed_pair (m := 2) (n := 5) (by decide) (by decide)
    hp ((alpha_mem_iff (by decide)).mpr (by decide))
  let A := frames 2 5 (w false) ∪ frames 2 5 (w true)
  have hA : A.Finite := (finite_frames _ _ _).union (finite_frames _ _ _)
  let t : Bool → ℤ := fun b ↦ if b then 0 else 2
  have adjust (b : Bool) := rebalance (m := 2) (n := 5) (w := w b) (by decide) (by decide)
    (d := (if b then alpha - 1 else alpha) • h)
    (smul_ne_zero (by cases b; exact hp.ne'; exact sub_ne_zero.mpr ho.ne) hh)
    (hw b) t (fun c ↦ by rw [ht]; cases c <;> decide)
  choose v _ ht' hv hf _ using adjust
  refine ⟨h, hh, A, hA, ?_⟩
  rw [← Nat.mul_one A.ncard]
  apply minimum_prescribed (by decide) (by decide) alpha_irrational hp ho hh
    (fun _ _ ↦ rfl) hA
  refine ⟨v, fun b ↦ ⟨(hv b).trans (funext (hw b)), ht' b, ?_⟩⟩
  rw [hf]
  cases b
  · exact Set.subset_union_left
  · exact Set.subset_union_right

theorem golden_attainment :
    (∃ R, IsLeast {r | Feasible 2 5 alpha Set.univ r} R) ↔
      ∃ H, BoundedSize 2 5 alpha Set.univ H := by
  obtain ⟨hp, ho⟩ := alpha_mem_Ioo
  obtain ⟨r, w, z, hz⟩ := (mixedTracks_iff (m := 2) (n := 5) (by decide) (by decide)
    alpha_irrational hp ho 0).mpr ((alpha_mem_iff (by decide)).mpr (by decide))
  exact attained_iff_bounded_size (by decide) alpha_irrational hp ho
    (fun _ _ _ _ ↦ Set.mem_univ _) ⟨r, w, Set.mem_univ _, 0, z, hz⟩

#print axioms rebalance
#print axioms SpellingReduction.erase
#print axioms Shortest.length_lt
#print axioms Shortest.length_lt_exact
#print axioms prime_power_residue
#print axioms kernel_prime_loop
#print axioms kernel_iff
#print axioms ncard_residues
#print axioms minimum_exact
#print axioms minimum_of_bounded_size
#print axioms attained_iff_bounded_size
#print axioms two_five
#print axioms spin_two_five
#print axioms identity_obstruction
#print axioms seven
#print axioms seven_fourteen
#print axioms four_eight
#print axioms golden_two_five
#print axioms golden_attainment

end SpellingReductionChecks
