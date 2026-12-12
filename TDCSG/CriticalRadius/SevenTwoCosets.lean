/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetInterior
public import TDCSG.CriticalRadius.SevenDirectionGeometry
public import TDCSG.CriticalRadius.SplitExamples

import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Algebra.Module.Cardinality
import TDCSG.CriticalRadius.OrbitSphere
import TDCSG.CriticalRadius.SevenChordCopy
import TDCSG.CriticalRadius.SevenDirections
import TDCSG.CriticalRadius.SevenLocalCopy

/-!
# The order-seven obstruction to a two-coset cover

At or below the longest chord between seventh roots, an infinite-range switch walk
visits at least three cosets of any dense subgroup with a proper integer height.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

private theorem exists_strict_switch_ray {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ x y : ℕ → ℂ, Function.Injective (fun i ↦ (x i, y i)) ∧
      range (fun i ↦ (x i, y i)) ⊆ range (fun i ↦ (a i, c i)) ∧
      (∀ i, dist p (x i) < r) ∧
      ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (x (i + 1) - x i) = y (i + 1) - y i := by
  obtain ⟨x, y, hinj, hsub, hxy⟩ :=
    exists_injective_switch_walk_in_range (n := 7) (by decide) hinf hcenter hactive hstep
  have hx (i : ℕ) : dist p (x i) ≤ r := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    obtain ⟨ha, _⟩ : a j = x i ∧ c j = y i := Prod.mk.inj hj
    rw [← ha]
    exact hactive j
  have hy (i : ℕ) : y i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    obtain ⟨_, hc⟩ : a j = x i ∧ c j = y i := Prod.mk.inj hj
    rw [← hc]
    exact hcenter j
  let q (i : ℕ) := y i + (p - x i)
  have hq (i : ℕ) : q i ∈ orbit 7 7 r r (q 0) := by
    induction i with
    | zero => exact mem_orbit_self _ _ _ _ _
    | succ i ih =>
      obtain ⟨k, hk⟩ := hxy i
      rw [← orbit_eq_of_mem ih]
      exact CosetWalk.switch_eval_mem_orbit (n := 7) (hy i) (hy (i + 1)) (hx i) (hx (i + 1)) hk
  let B := {i : ℕ | dist p (x i) = r}
  let T := orbit 7 7 r r (q 0) ∩ (sphere leftCenter r ∪ sphere rightCenter r)
  have hT : T.Finite := by
    rw [show T = (orbit 7 7 r r (q 0) ∩ sphere leftCenter r) ∪
      (orbit 7 7 r r (q 0) ∩ sphere rightCenter r) from inter_union_distrib_left _ _ _]
    exact (finite_orbit_inter_sphere ..).union (finite_orbit_inter_sphere ..)
  have hf : Function.Injective (fun i ↦ (q i, y i)) := by
    intro i j he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    apply hinj (Prod.ext ?_ h₂)
    dsimp only [q] at h₁
    linear_combination h₂ - h₁
  have hB : B.Finite := by
    have hprod := hT.prod ((finite_singleton rightCenter).insert leftCenter)
    refine (hprod.preimage hf.injOn).subset ?_
    intro i hi
    have hdist : dist (q i) (y i) = r := by
      rw [dist_eq_norm, show q i - y i = p - x i by dsimp [q]; ring, ← dist_eq_norm]
      exact hi
    have hmem : q i ∈ sphere (y i) r := mem_sphere.2 hdist
    refine ⟨⟨hq i, ?_⟩, hy i⟩
    rcases mem_insert_iff.1 (hy i) with he | he
    · exact .inl (he ▸ hmem)
    · exact .inr ((mem_singleton_iff.1 he) ▸ hmem)
  obtain ⟨N, hN⟩ := hB.bddAbove
  refine ⟨fun i ↦ x (N + 1 + i), fun i ↦ y (N + 1 + i), ?_, ?_, ?_, fun i ↦ hxy _⟩
  · intro i j he
    exact Nat.add_left_cancel (hinj he)
  · rintro _ ⟨i, rfl⟩
    exact hsub (mem_range_self (N + 1 + i))
  · intro i
    exact (hx _).lt_of_ne fun he ↦ (show ¬ N + 1 + i ≤ N by omega) (hN he)

private theorem center_eq_two_ahead {x y z : ℂ}
    (hx : x ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hy : y ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hz : z ∈ ({leftCenter, rightCenter} : Set ℂ)) (hxy : x ≠ y) (hyz : y ≠ z) : z = x := by
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | contradiction

private theorem center_difference {x y : ℂ}
    (hx : x ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hy : y ∈ ({leftCenter, rightCenter} : Set ℂ)) (hxy : x ≠ y) : y - x = 2 ∨ y - x = -2 := by
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | contradiction | norm_num [leftCenter, rightCenter]

private theorem exists_switch_directions {a c : ℕ → ℂ}
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ k : ℕ → Fin 7, ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ) := by
  choose k hk using hstep
  refine ⟨fun i ↦ ⟨k i % 7, Nat.mod_lt _ (by decide)⟩, fun i ↦ ?_⟩
  rw [← pow_eq_pow_mod _ (FoldedWalk.zeta_pow_order (n := 7) (by decide)), ← hk i]
  change a (i + 1) - a i = (Letter.factor 7 .a ^ k i * (a (i + 1) - a i)) * ζ ^ k i
  rw [mul_right_comm, FoldedWalk.factor_pow_mul_zeta_pow, one_mul]

private theorem range_direction_ncard_le_four {a c : ℕ → ℂ} {k : ℕ → Fin 7}
    (hdir : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (hsign : ∀ i, c (i + 1) - c i = 2 ∨ c (i + 1) - c i = -2)
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {A : Finset ℂ} (hA : A.card ≤ 2) (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H) :
    (range k).ncard ≤ 4 := by
  classical
  have hcover : ∃ u v : ℂ, A ⊆ {u, v} := by
    by_cases h₂ : A.card = 2
    · obtain ⟨u, v, -, huv⟩ := Finset.card_eq_two.1 h₂
      exact ⟨u, v, huv.le⟩
    · obtain ⟨u, hu⟩ := Finset.card_le_one_iff_subset_singleton.1 (by omega : A.card ≤ 1)
      exact ⟨u, u, by simpa using hu⟩
  obtain ⟨u, v, huv⟩ := hcover
  choose b hb hmem using hcoset
  have hrep (i : ℕ) : ∃ m : ℤ, b (i + 1) - b i = m • (v - u) := by
    have hb' (j : ℕ) : b j = u ∨ b j = v := by simpa using huv (hb j)
    rcases hb' (i + 1) with he | he <;> rcases hb' i with he' | he'
    · exact ⟨0, by simp [he, he']⟩
    · exact ⟨-1, by simp [he, he', neg_sub]⟩
    · exact ⟨1, by simp [he, he']⟩
    · exact ⟨0, by simp [he, he']⟩
  refine (ncard_le_ncard ?_).trans (ncard_seven_directions_le_four h hproper (v - u))
  rintro _ ⟨i, rfl⟩
  obtain ⟨m, hm⟩ := hrep i
  have hdiff : a (i + 1) - a i - m • (v - u) ∈ H := by
    convert H.sub_mem (hmem (i + 1)) (hmem i) using 1
    rw [← hm]
    ring
  rcases hsign i with hs | hs
  · exact ⟨m, by simpa only [hdir i, hs] using hdiff⟩
  · refine ⟨-m, ?_⟩
    convert H.neg_mem hdiff using 1
    rw [hdir i, hs, neg_zsmul]
    ring

private theorem norm_two_mul_of_sign {d z : ℂ} (hd : d = 2 ∨ d = -2) : ‖d * z‖ = 2 * ‖z‖ := by
  rcases hd with rfl | rfl <;> simp

private theorem isClosed_range_add_int_mul (x d : ℝ) : IsClosed (range fun m : ℤ ↦ x + m * d) := by
  by_cases hd : d = 0
  · simp [hd]
  let e := (Homeomorph.mulLeft₀ d hd).trans (Homeomorph.addLeft x)
  have he : IsClosed (e '' range ((↑) : ℤ → ℝ)) := e.isClosed_image.2 Real.isClosed_range_intCast
  rw [← range_comp'] at he
  simpa [e, mul_comm d] using he

private theorem interior_closure_range_eq_empty_of_two_projections {a c : ℕ → ℂ}
    {k : ℕ → Fin 7} {U : ℂ} (hU : U ≠ 0) {s t : ℝ}
    (hproj : ∀ i, (U * ζ ^ (k (i + 1) : ℕ)).re = s ∨ (U * ζ ^ (k (i + 1) : ℕ)).re = t)
    (hdir : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hsign : ∀ i, c (i + 1) - c i = 2 ∨ c (i + 1) - c i = -2) :
    interior (closure (range a)) = ∅ := by
  let F (z : ℂ) := (U * z).re
  let y (i : ℕ) := F (a (i + 1)) - s * (c (i + 1)).re
  have hinc (i : ℕ) : ∃ m : ℤ, y (i + 1) - y i = m * (t - s) := by
    let j := i + 1
    let d := c (j + 1) - c j
    have hdim : d.im = 0 := by
      rcases hsign j with hs | hs <;> simp [d, hs]
    have hreal : F (a (j + 1)) - F (a j) = d.re * (U * ζ ^ (k j : ℕ)).re := by
      change (U * a (j + 1)).re - (U * a j).re = _
      rw [← sub_re, ← mul_sub, hdir j]
      change (U * (d * ζ ^ (k j : ℕ))).re = _
      rw [mul_left_comm, mul_re, hdim, zero_mul, sub_zero]
    have hy : y (i + 1) - y i = d.re * ((U * ζ ^ (k j : ℕ)).re - s) := by
      change F (a (j + 1)) - s * (c (j + 1)).re - (F (a j) - s * (c j).re) = _
      dsimp only [d] at hreal ⊢
      rw [sub_re] at hreal ⊢
      linear_combination hreal
    rcases hproj i with hp | hp
    · exact ⟨0, by simp [hy, j, hp]⟩
    · rcases hsign j with hs | hs
      · exact ⟨2, by simp [hy, j, d, hs, hp]⟩
      · exact ⟨-2, by simp [hy, j, d, hs, hp]⟩
  have hy (i : ℕ) : ∃ m : ℤ, y i = y 0 + m * (t - s) := by
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn⟩ := hinc i
      exact ⟨m + n, by push_cast; linear_combination hm + hn⟩
  let T (x : ℝ) := range fun m : ℤ ↦ x + m * (t - s)
  let S := insert (F (a 0)) (T (y 0 - s) ∪ T (y 0 + s))
  have hS_closed : IsClosed S := by
    change IsClosed (insert (F (a 0)) (T (y 0 - s) ∪ T (y 0 + s)))
    rw [← singleton_union]
    exact isClosed_singleton.union
      ((isClosed_range_add_int_mul ..).union (isClosed_range_add_int_mul ..))
  have hS_count : S.Countable := ((countable_range _).union (countable_range _)).insert _
  have hS : interior S = ∅ := interior_eq_empty_iff_dense_compl.2 (hS_count.dense_compl ℝ)
  have hF : Continuous F := continuous_re.comp (continuous_const.mul continuous_id)
  have hopen : IsOpenMap F := isOpenMap_re.comp (Homeomorph.mulLeft₀ U hU).isOpenMap
  have hsubset : closure (range a) ⊆ F ⁻¹' S := by
    refine closure_minimal ?_ (hS_closed.preimage hF)
    rintro _ ⟨i, rfl⟩
    cases i with
    | zero => exact mem_insert _ _
    | succ i =>
      obtain ⟨m, hm⟩ := hy i
      change F (a (i + 1)) - s * (c (i + 1)).re = _ at hm
      apply mem_insert_of_mem
      rcases mem_insert_iff.1 (hcenter (i + 1)) with hc | hc
      · rw [hc] at hm
        exact Or.inl ⟨m, by simp [leftCenter] at hm; linarith⟩
      · rw [mem_singleton_iff.1 hc] at hm
        exact Or.inr ⟨m, by simp [rightCenter] at hm; linarith⟩
  refine eq_empty_of_subset_empty ((interior_mono hsubset).trans ?_)
  rw [← hopen.preimage_interior_eq_interior_preimage hF, hS, preimage_empty]

/-- An infinite-range order-seven walk covered by at most two dense proper-height cosets
contains an injective ray strictly inside the active disk. It uses at most four directions,
and no nonzero real projection puts all directions from its second step onward in two values. -/
theorem exists_nonprojecting_switch_ray {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} {A : Finset ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hA : A.card ≤ 2) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ (x y : ℕ → ℂ) (k : ℕ → Fin 7), Function.Injective (fun i ↦ (x i, y i)) ∧
      (∀ i, y i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (x i) < r) ∧
      (∀ i, x (i + 1) - x i = (y (i + 1) - y i) * ζ ^ (k i : ℕ)) ∧
      (∀ i, y i ≠ y (i + 1)) ∧ (range k).ncard ≤ 4 ∧
      ¬ ∃ U : ℂ, U ≠ 0 ∧ ∃ s t : ℝ, ∀ i,
        (U * ζ ^ (k (i + 1) : ℕ)).re = s ∨ (U * ζ ^ (k (i + 1) : ℕ)).re = t := by
  obtain ⟨x, y, hinj, hsub, hstrict, hxy⟩ := exists_strict_switch_ray hinf hcenter hactive hstep
  have hy (i : ℕ) : y i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    obtain ⟨_, hc⟩ : a j = x i ∧ c j = y i := Prod.mk.inj hj
    rw [← hc]
    exact hcenter j
  have hxcoset (i : ℕ) : ∃ b ∈ A, x i - b ∈ H := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    obtain ⟨ha, _⟩ : a j = x i ∧ c j = y i := Prod.mk.inj hj
    rw [← ha]
    exact hcoset j
  have hxinf : (range x).Infinite := by
    intro hfin
    refine infinite_range_of_injective hinj
      ((hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, hy i⟩
  obtain ⟨k, hk⟩ := exists_switch_directions hxy
  have hyne (i : ℕ) : y i ≠ y (i + 1) := by
    intro he
    have hx : x (i + 1) = x i := by simpa [← he, sub_eq_zero] using hk i
    exact Nat.succ_ne_self i (hinj (Prod.ext hx he.symm))
  have hsign (i : ℕ) : y (i + 1) - y i = 2 ∨ y (i + 1) - y i = -2 :=
    center_difference (hy i) (hy (i + 1)) (hyne i)
  refine ⟨x, y, k, hinj, hy, hstrict, hk, hyne,
    range_direction_ncard_le_four hk hsign h hproper hA hxcoset, ?_⟩
  rintro ⟨U, hU, s, t, hproj⟩
  have hinterior := (interior_closures_nonempty_of_dense_coset_walk h hdense hproper hxinf
    hxcoset hy (fun i ↦ (hstrict i).le) hxy).1
  exact hinterior.ne_empty (interior_closure_range_eq_empty_of_two_projections hU hproj hk hy hsign)

/-- Every finite cover of an infinite-range order-seven switch walk by translates of a
dense subgroup with a proper integer height uses at least three representatives at or
below the longest chord between seventh roots. -/
theorem three_le_card_dense_coset_cover {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} {A : Finset ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ ‖1 - ζ ^ 3‖) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    3 ≤ A.card := by
  by_contra! hA
  obtain ⟨x, y, k, hinj, hy, hstrict, hk, hyne, hcard, hproj⟩ :=
    exists_nonprojecting_switch_ray h hdense hproper (by omega : A.card ≤ 2) hinf
      hcoset hcenter hactive hstep
  let d (i : ℕ) := y (i + 1) - y i
  let v (i : ℕ) := ζ ^ (k i : ℕ)
  have hsign (i : ℕ) : d i = 2 ∨ d i = -2 := center_difference (hy i) (hy (i + 1)) (hyne i)
  have hback (i : ℕ) : y (i + 2) = y i :=
    center_eq_two_ahead (hy i) (hy (i + 1)) (hy (i + 2)) (hyne i) (hyne (i + 1))
  have hneg (i : ℕ) : d (i + 1) = -d i := by
    change y (i + 2) - y (i + 1) = -(y (i + 1) - y i)
    rw [hback, neg_sub]
  have hpair (i : ℕ) : x (i + 2) - x i = d i * (v i - v (i + 1)) := by
    calc
      _ = (x (i + 2) - x (i + 1)) + (x (i + 1) - x i) := by ring
      _ = d (i + 1) * v (i + 1) + d i * v i := by rw [hk (i + 1), hk i]
      _ = _ := by rw [hneg]; ring
  have hne (i : ℕ) : k i ≠ k (i + 1) := by
    intro he
    have hx : x (i + 2) = x i := by simpa [v, he, sub_eq_zero] using hpair i
    have hi := hinj (Prod.ext hx (hback i))
    omega
  have hbound {i j : ℕ} : ‖x j - x i‖ < 2 * r := by
    rw [← dist_eq_norm]
    have hdist := dist_triangle (x j) p (x i)
    rw [dist_comm (x j) p] at hdist
    linarith [hstrict i, hstrict j]
  have hpair_lt (i : ℕ) : ‖v i - v (i + 1)‖ < r := by
    have hb := hbound (i := i) (j := i + 2)
    rw [hpair i, norm_two_mul_of_sign (hsign i)] at hb
    linarith
  have htriple_lt (i : ℕ) : ‖v i - v (i + 1) + v (i + 2)‖ ≤ r := by
    have htotal : x (i + 3) - x i = d i * (v i - v (i + 1) + v (i + 2)) := by
      calc
        _ = (x (i + 3) - x (i + 2)) + (x (i + 2) - x i) := by ring
        _ = d (i + 2) * v (i + 2) + d i * (v i - v (i + 1)) := by rw [hk (i + 2), hpair i]
        _ = _ := by rw [hneg (i + 1), hneg i]; ring
    have hb := hbound (i := i) (j := i + 3)
    rw [htotal, norm_two_mul_of_sign (hsign i)] at hb
    linarith
  exact hproj (exists_two_direction_projections_of_lt hcard hr hne hpair_lt htriple_lt)

/-- At or below the longest chord between seventh roots, an infinite-range order-seven
switch walk visits at least three distinct cosets of any dense subgroup with a proper
integer height. -/
theorem three_le_encard_switch_cosets {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ ‖1 - ζ ^ 3‖) (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    3 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  classical
  let Q := range fun i ↦ (a i : ℂ ⧸ H)
  change 3 ≤ Q.encard
  by_cases hQ : Q.Finite
  · choose b hb using fun q : ℂ ⧸ H ↦ QuotientAddGroup.mk_surjective q
    let A := hQ.toFinset.image b
    have hcoset (i : ℕ) : ∃ z ∈ A, a i - z ∈ H :=
      ⟨b (a i : ℂ ⧸ H), Finset.mem_image.2 ⟨_, hQ.mem_toFinset.2 (mem_range_self i), rfl⟩,
        QuotientAddGroup.eq_iff_sub_mem.1 (hb (a i : ℂ ⧸ H)).symm⟩
    have hcard :=
      three_le_card_dense_coset_cover h hdense hproper hr hinf hcoset hcenter hactive hstep
    rw [hQ.encard_eq_coe_toFinset_card]
    exact_mod_cast hcard.trans Finset.card_image_le
  · simp [Infinite.encard_eq hQ]

private theorem closePair_le_longest_chord : (1.623576492 : ℝ) ≤ ‖1 - ζ ^ 3‖ :=
  (by norm_num : (1.623576492 : ℝ) ≤ 1.9).trans one_point_nine_lt_norm_one_sub_zeta_cube.le

/-- At the order-seven critical radius, any infinite-range switch walk visits at least
three distinct cosets of every dense subgroup with a proper integer height. -/
theorem three_le_encard_switch_cosets_criticalRadius {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius 7)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    3 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard :=
  three_le_encard_switch_cosets h hdense hproper
    (criticalRadius_le_chordCopy.trans closePair_le_longest_chord) hinf hcenter hactive hstep

/-- At the certified radius `1.623576492`, any infinite-range switch walk visits at least
three distinct cosets of every dense subgroup with a proper integer height. The theorem
`hasDenseCosetWalk_closePair` supplies a finite dense coset cover at this radius. -/
theorem three_le_encard_switch_cosets_closePair {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ 1.623576492)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    3 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard :=
  three_le_encard_switch_cosets h hdense hproper closePair_le_longest_chord
    hinf hcenter hactive hstep

/-- At the original order-seven candidate radius, any infinite-range switch walk visits
at least three distinct cosets of every dense subgroup with a proper integer height. -/
theorem three_le_encard_switch_cosets_candidate {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ candidate)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    3 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard :=
  three_le_encard_switch_cosets h hdense hproper
    (candidate_bounds.2.le.trans ((by norm_num : (1.63 : ℝ) ≤ 1.9).trans
      one_point_nine_lt_norm_one_sub_zeta_cube.le)) hinf hcenter hactive hstep

end TDCSG.Seven

end
