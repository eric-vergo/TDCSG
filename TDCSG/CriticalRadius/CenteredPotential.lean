/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedPotential
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Exact folded potentials below the critical radius

On each component of the folded switch graph with a two-valued sign, subtract the
minimum of the signed potential. Finite group size bounds the number of vertices
in every component, so bounded edge differences give a uniformly bounded potential.
-/

@[expose] public section

open Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

/-- A switch changes the folded coordinate and reverses the sign. -/
private def switchGraph (n : ℕ) (r : ℝ) : SimpleGraph (ℂ × Bool) where
  Adj x y := ∃ k : ℕ, ‖x.1‖ ≤ r / 2 ∧ ‖y.1‖ ≤ r / 2 ∧
    y = (FoldedWalk.step n k x.1, !x.2)
  symm := by
    refine ⟨?_⟩
    rintro x y ⟨k, hx, hy, rfl⟩
    exact ⟨k, hy, hx, Prod.ext (by simp) (by simp)⟩
  loopless := by
    refine ⟨?_⟩
    rintro x ⟨k, _, _, h⟩
    have he := congrArg Prod.snd h
    obtain ⟨z, b⟩ := x
    cases b <;> contradiction

private theorem physical_mem_symmetrizedOrbit_of_reachable {n : ℕ} {r : ℝ}
    (hn : n ≠ 0) {x y : ℂ × Bool} (h : (switchGraph n r).Reachable x y) :
    FoldedWalk.physical y.1 ∈ FoldedWalk.symmetrizedOrbit n r (FoldedWalk.physical x.1) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl =>
    refine mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨mem_insert _ _, mem_orbit_self ..⟩⟩
  | tail _ hstep ih =>
    obtain ⟨k, hx, hy, rfl⟩ := hstep
    exact FoldedWalk.step_mem_symmetrizedOrbit hn hx hy ih

private theorem reachable_finite_and_ncard_le {n : ℕ} {r : ℝ} (hn : n ≠ 0)
    [Finite (GG n n r r)] (x : ℂ × Bool) :
    {y | (switchGraph n r).Reachable x y}.Finite ∧
      {y | (switchGraph n r).Reachable x y}.ncard ≤ 8 * Nat.card (GG n n r r) := by
  let p := FoldedWalk.physical x.1
  let seed : Fin 4 → ℂ := ![p, -p, conj p, -conj p]
  let cover (a : Fin 4 × GG n n r r × Bool) : ℂ × Bool :=
    (((a.2.1 : Equiv.Perm ℂ) (seed a.1) + 1) / 2, a.2.2)
  have hsubset : {y | (switchGraph n r).Reachable x y} ⊆ range cover := by
    intro y hy
    obtain ⟨q, hq⟩ := mem_iUnion.1 (physical_mem_symmetrizedOrbit_of_reachable hn hy)
    obtain ⟨hseed, g, hg, he⟩ := mem_iUnion.1 hq
    have hq' : ∃ i, seed i = q := by
      simp only [mem_insert_iff, mem_singleton_iff] at hseed
      rcases hseed with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    obtain ⟨i, hi⟩ := hq'
    refine ⟨(i, ⟨g, hg⟩, y.2), Prod.ext ?_ rfl⟩
    change (g (seed i) + 1) / 2 = y.1
    rw [hi, he, FoldedWalk.physical]
    ring
  refine ⟨(finite_range cover).subset hsubset, ?_⟩
  calc
    _ ≤ (range cover).ncard := ncard_le_ncard hsubset (finite_range cover)
    _ ≤ Nat.card (Fin 4 × GG n n r r × Bool) := Finite.card_range_le cover
    _ = _ := by simp; omega

private theorem abs_sub_le_of_walk {V : Type*} {G : SimpleGraph V} {P : V → ℝ} {C : ℝ}
    (hP : ∀ ⦃x y⦄, G.Adj x y → |P x - P y| ≤ C) {x y : V} (w : G.Walk x y) :
    |P x - P y| ≤ w.length * C := by
  induction w with
  | nil => simp
  | @cons x y z h w ih =>
    calc
      |P x - P z| ≤ |P x - P y| + |P y - P z| := by
        convert abs_add_le (P x - P y) (P y - P z) using 2
        ring
      _ ≤ C + w.length * C := add_le_add (hP h) ih
      _ = _ := by simp [Nat.cast_add]; ring

/-- When the disk group is finite, a solution of the unrestricted switch equations gives
a bounded exact potential on the folded disk. -/
theorem hasFoldedPotential_of_finite_GG {n : ℕ} {r : ℝ} {weight : ℂ → ℝ}
    (hn : n ≠ 0) (hfinite : Finite (GG n n r r))
    (h : ∃ g : ℂ → ℝ, ∀ (k : ℕ) z,
      g z + g (FoldedWalk.zeta n ^ k - z) = weight (FoldedWalk.zeta n ^ k)) :
    HasFoldedPotential n r 0 weight := by
  classical
  obtain ⟨g, hg⟩ := h
  let G := switchGraph n r
  let P (x : ℂ × Bool) : ℝ := if x.2 then -g x.1 else g x.1
  let C := ∑ i ∈ Finset.range n, |weight (FoldedWalk.zeta n ^ i)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hweight (k : ℕ) : |weight (FoldedWalk.zeta n ^ k)| ≤ C := by
    rw [pow_eq_pow_mod k (FoldedWalk.zeta_pow_order hn)]
    exact Finset.single_le_sum (f := fun i ↦ |weight (FoldedWalk.zeta n ^ i)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (Nat.mod_lt k (Nat.pos_of_ne_zero hn)))
  have hP : ∀ ⦃x y : ℂ × Bool⦄, G.Adj x y → |P x - P y| ≤ C := by
    intro x y hxy
    obtain ⟨k, _, _, rfl⟩ := hxy
    obtain ⟨z, b⟩ := x
    cases b
    · change |g z - -g (FoldedWalk.zeta n ^ k - z)| ≤ C
      simpa only [sub_neg_eq_add, hg] using hweight k
    · change |-g z - g (FoldedWalk.zeta n ^ k - z)| ≤ C
      rw [show -g z - g (FoldedWalk.zeta n ^ k - z) = -(g z + g (FoldedWalk.zeta n ^ k - z))
          from by ring, abs_neg, hg]
      exact hweight k
  let S (x : ℂ × Bool) := {y | G.Reachable x y}
  let B : ℝ := (8 * Nat.card (GG n n r r) : ℕ) * C
  have hfiniteS (x : ℂ × Bool) : (S x).Finite := (reachable_finite_and_ncard_le hn x).1
  -- A path visits each vertex at most once.
  have hbound {x y : ℂ × Bool} (hxy : G.Reachable x y) : |P x - P y| ≤ B := by
    obtain ⟨w, hw⟩ := hxy.exists_isPath
    have hlength := hw.support_nodup.length_le_ncard (hfiniteS x)
      fun v hv ↦ w.reachable_of_mem_support w.start_mem_support hv
    rw [SimpleGraph.Walk.length_support] at hlength
    have hcard : w.length ≤ 8 * Nat.card (GG n n r r) :=
      (Nat.le_succ _).trans (hlength.trans (reachable_finite_and_ncard_le hn x).2)
    exact (abs_sub_le_of_walk hP w).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC)
  let m (x : ℂ × Bool) := sInf (P '' S x)
  have hm_mem (x : ℂ × Bool) : m x ∈ P '' S x :=
    (show (P '' S x).Nonempty from ⟨P x, x, SimpleGraph.Reachable.refl x, rfl⟩).csInf_mem
      ((hfiniteS x).image P)
  have hm_eq {x y : ℂ × Bool} (hxy : G.Adj x y) : m x = m y := by
    have he : S x = S y :=
      Set.ext fun _ ↦ ⟨hxy.symm.reachable.trans, hxy.reachable.trans⟩
    unfold m
    rw [he]
  let Q (x : ℂ × Bool) := P x - m x
  have hQ (x : ℂ × Bool) : |Q x| ≤ B := by
    obtain ⟨y, hy, he⟩ := hm_mem x
    change |P x - m x| ≤ B
    rw [← he]
    exact hbound hy
  let F (z : ℂ) := (Q (z, false) - Q (z, true)) / 2
  refine ⟨F, B, fun z _ ↦ ?_, fun k z hz hw ↦ ?_⟩
  · change |(Q (z, false) - Q (z, true)) / 2| ≤ B
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
    linarith only [abs_sub (Q (z, false)) (Q (z, true)), hQ (z, false), hQ (z, true)]
  · let w := FoldedWalk.zeta n ^ k - z
    -- The two copies of a switch match opposite signs, so their centering terms cancel.
    have hfalse : m (z, false) = m (w, true) := hm_eq ⟨k, hz, hw, rfl⟩
    have htrue : m (z, true) = m (w, false) := hm_eq ⟨k, hz, hw, rfl⟩
    change |F z + F w - weight (FoldedWalk.zeta n ^ k)| ≤ 0
    have he : F z + F w - weight (FoldedWalk.zeta n ^ k) = 0 := by
      simp only [F, Q, P, Bool.false_eq_true, ite_false, ite_true]
      linarith only [hfalse, htrue, show g z + g w = _ from hg k z]
    rw [he, abs_zero]

/-- Below the critical radius, every additive observable has a bounded exact folded
potential. -/
theorem hasFoldedPotential_of_lt_criticalRadius {n : ℕ} {r : ℝ}
    (hn : n ≠ 0) (hr : r < criticalRadius n) (f : ℂ →+ ℝ) :
    HasFoldedPotential n r 0 f := by
  exact hasFoldedPotential_of_finite_GG hn (finite_GG_of_lt_criticalRadius hr)
    ⟨f, fun k z ↦ by rw [← map_add, add_sub_cancel]⟩

/-- The critical radius is the supremum of radii admitting bounded exact folded potentials
for every additive observable. -/
theorem criticalRadius_eq_sSup_hasFoldedPotential {n : ℕ}
    (hinf : (infiniteRadii n).Nonempty) :
    criticalRadius n = sSup {r | ∀ f : ℂ →+ ℝ, HasFoldedPotential n r 0 f} := by
  let S := {r | ∀ f : ℂ →+ ℝ, HasFoldedPotential n r 0 f}
  have hmem {r : ℝ} (hr : r < criticalRadius n) : r ∈ S :=
    hasFoldedPotential_of_lt_criticalRadius (order_ne_zero_of_nonempty hinf) hr
  have hub : ∀ r ∈ S, r ≤ criticalRadius n := by
    intro r hr
    apply le_criticalRadius_of_hasFoldedPotential hinf
    intro f ε hε
    obtain ⟨F, B, hB, hF⟩ := hr f
    exact ⟨F, B, hB, fun k z hz hw ↦ (hF k z hz hw).trans hε.le⟩
  change criticalRadius n = sSup S
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨criticalRadius n - 1, hmem (sub_lt_self _ zero_lt_one)⟩ hub ?_
  intro r hr
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  exact ⟨s, hmem hs, hrs⟩

end TDCSG.CriticalRadius

end
