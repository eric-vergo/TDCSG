/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetOrders
public import TDCSG.CriticalRadius.RestrictedLines

import TDCSG.CriticalRadius.FamilyCosetCover

/-!
# Restricted orbits supported on dense cosets

An infinite restricted orbit covered by finitely many cosets of dense subgroups with
proper integer heights gives a dense coset walk. Conversely, a dense coset walk gives
such an orbit by including the intermediate rotations of its switches.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- `S` is covered by finitely many cosets of dense subgroups with proper integer heights.
The subgroups may differ from one coset to another. -/
def CoveredByDenseCosets (S : Set ℂ) : Prop :=
  ∃ T : Finset (ℂ × AddSubgroup ℂ),
    (∀ t ∈ T, Dense (t.2 : Set ℂ) ∧ ∃ h : t.2 →+ ℤ,
      ∀ (B : ℤ) (R : ℝ), {z : t.2 | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
    ∀ x ∈ S, ∃ t ∈ T, x - t.1 ∈ t.2

private theorem CoveredByDenseCosets.mono {S T : Set ℂ} (hT : CoveredByDenseCosets T)
    (hST : S ⊆ T) : CoveredByDenseCosets S := by
  obtain ⟨A, hA, hcover⟩ := hT
  exact ⟨A, hA, fun x hx ↦ hcover x (hST hx)⟩

private theorem CoveredByDenseCosets.union {S T : Set ℂ} (hS : CoveredByDenseCosets S)
    (hT : CoveredByDenseCosets T) : CoveredByDenseCosets (S ∪ T) := by
  classical
  obtain ⟨A, hA, hS⟩ := hS
  obtain ⟨B, hB, hT⟩ := hT
  refine ⟨A ∪ B, fun t ht ↦ (Finset.mem_union.1 ht).elim (hA t) (hB t), fun x hx ↦ ?_⟩
  rcases hx with hx | hx
  · obtain ⟨t, ht, hxt⟩ := hS x hx
    exact ⟨t, Finset.mem_union_left _ ht, hxt⟩
  · obtain ⟨t, ht, hxt⟩ := hT x hx
    exact ⟨t, Finset.mem_union_right _ ht, hxt⟩

private theorem CoveredByDenseCosets.iUnion {ι : Type*} [Finite ι] {S : ι → Set ℂ}
    (h : ∀ i, CoveredByDenseCosets (S i)) : CoveredByDenseCosets (⋃ i, S i) := by
  classical
  let := Fintype.ofFinite ι
  choose T hT hcover using h
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 ht
    exact hT i t hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht, hxt⟩ := hcover i x hi
    exact ⟨t, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩, hxt⟩

/-- Nonzero complex affine maps preserve a finite cover by dense cosets with proper heights. -/
theorem CoveredByDenseCosets.affine_image {S : Set ℂ} (hS : CoveredByDenseCosets S)
    (b : ℂ) {C : ℂ} (hC : C ≠ 0) : CoveredByDenseCosets ((fun z ↦ b + C * z) '' S) := by
  classical
  obtain ⟨T, hT, hcover⟩ := hS
  let e := ContinuousAddEquiv.mulLeft (Units.mk0 C hC)
  let f (t : ℂ × AddSubgroup ℂ) : ℂ × AddSubgroup ℂ :=
    (b + C * t.1, t.2.map (e.toAddEquiv : ℂ →+ ℂ))
  refine ⟨T.image f, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hdense, h, hproper⟩ := hT s hs
    let u := e.toAddEquiv.addSubgroupMap s.2
    refine ⟨e.surjective.denseRange.dense_image e.continuous hdense, h.comp u.symm.toAddMonoidHom,
      fun B R ↦ ?_⟩
    refine ((hproper B (R / ‖C‖)).image u).subset ?_
    intro z hz
    refine ⟨u.symm z, ⟨hz.1, ?_⟩, u.apply_symm_apply z⟩
    have he (y : s.2) : ‖(u y : ℂ)‖ = ‖C‖ * ‖(y : ℂ)‖ := norm_mul _ _
    rw [le_div_iff₀ (norm_pos_iff.2 hC), mul_comm, ← he, u.apply_symm_apply]
    exact hz.2
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hxt⟩ := hcover x hx
    refine ⟨f t, Finset.mem_image_of_mem _ ht, ⟨x - t.1, hxt, ?_⟩⟩
    change C * (x - t.1) = b + C * x - (b + C * t.1)
    ring

private theorem CoveredByDenseCosets.rotation_image {S : Set ℂ} (hS : CoveredByDenseCosets S)
    (n : ℕ) (c : ℂ) : CoveredByDenseCosets (rotation n c '' S) := by
  have he : rotation n c = fun z ↦ c - exp (-(2 * π * I / n)) * c +
      exp (-(2 * π * I / n)) * z := by
    ext z
    unfold rotation
    ring
  rw [he]
  exact hS.affine_image _ (exp_ne_zero _)

/-- Allowing a bounded number of global rotations preserves a finite dense coset cover. -/
theorem CoveredByDenseCosets.rotationImages {S : Set ℂ} (hS : CoveredByDenseCosets S)
    (n k : ℕ) : CoveredByDenseCosets (rotationImages n S k) := by
  induction k with
  | zero => exact hS
  | succ _ ih => exact ih.union ((ih.rotation_image n leftCenter).union
      (ih.rotation_image n rightCenter))

private theorem hasDenseCosetWalk_of_infinite_restrictedOrbit {n : ℕ} {r : ℝ} {K : Set ℂ}
    {p : ℂ} (hK : CoveredByDenseCosets K) (hp : (restrictedOrbit n r K p).Infinite) :
    HasDenseCosetWalk n r := by
  classical
  have hn : n ≠ 0 := by
    rintro rfl
    refine hp ((finite_singleton p).subset fun x hx ↦ ?_)
    change RestrictedReach 0 r K p x at hx
    induction hx with
    | self => exact mem_singleton _
    | step _ _ _ _ ih => rwa [rotation_zero]
  obtain ⟨a, c, _, hinf, hc, hactive, hstep, _, heval⟩ :=
    SwitchWalk.exists_of_infinite_restrictedOrbit hn hp
  let F (i : CosetWalk.DiskCenter × ↑(nthRootsFinset n (1 : ℂ))) (x : ℂ) : ℂ :=
    p + (i.2 : ℂ)⁻¹ * i.1 + (-(i.2 : ℂ)⁻¹) * x
  have hcover : CoveredByDenseCosets (range a) := by
    refine (CoveredByDenseCosets.iUnion (S := fun i ↦ F i '' K) fun i ↦
      hK.affine_image _ (neg_ne_zero.2 (inv_ne_zero (ne_zero_of_mem_nthRootsFinset
        one_ne_zero i.2.2)))).mono ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨z, hz, hj⟩ := heval j
    refine mem_iUnion.2 ⟨(⟨c j, hc j⟩, ⟨z, hz⟩), _, hj, ?_⟩
    have hz₀ := ne_zero_of_mem_nthRootsFinset one_ne_zero hz
    dsimp only [F]
    rw [neg_mul, ← sub_eq_add_neg, mul_add, ← sub_sub, add_sub_cancel_right, ← mul_assoc,
      inv_mul_cancel₀ hz₀, one_mul, sub_sub_cancel]
  obtain ⟨T, hT, hcover⟩ := hcover
  obtain ⟨t, A, p', a', c', hinf', hcover', hc', hactive', hstep'⟩ :=
    exists_infinite_switch_walk_of_finite_family_coset_cover hn (fun t : T ↦ t.1.2)
      (fun t ↦ t.1.1) hinf (fun j ↦ by
        obtain ⟨t, ht, hj⟩ := hcover (a j) (mem_range_self j)
        exact ⟨⟨t, ht⟩, hj⟩) hc hactive hstep
  obtain ⟨hdense, h, hproper⟩ := hT t.1 t.2
  refine ⟨p', a', c', A, t.1.2, h, hdense, hproper, hinf', fun j ↦ ?_, hc', hactive', hstep'⟩
  obtain ⟨b, hb, z, he⟩ := hcover' j
  exact ⟨b, hb, by rw [he, add_sub_cancel_left]; exact z.2⟩

private theorem switch_eval_restrictedReach {n : ℕ} {r : ℝ} {p s a b c d : ℂ} {S : Set ℂ}
    (hn : n ≠ 0) (hc : c ∈ CosetWalk.DiskCenter) (hd : d ∈ CosetWalk.DiskCenter)
    (ha : dist p a ≤ r) (hb : dist p b ≤ r)
    {k : ℕ} (hstep : exp (-(2 * π * I / n)) ^ k * (b - a) = d - c)
    (hxS : c + (p - a) ∈ S)
    (hx : RestrictedReach n r (rotationImages n S n) s (c + (p - a))) :
    RestrictedReach n r (rotationImages n S n) s (d + (p - b)) := by
  let j := k % n
  have hj : j ≤ n := (Nat.mod_lt k (Nat.pos_of_ne_zero hn)).le
  have hs : exp (-(2 * π * I / n)) ^ j * (b - a) = d - c := by
    rw [show j = k % n from rfl, ← pow_eq_pow_mod k (exp_rotationAngle_pow_self hn)]
    exact hstep
  have he := CosetWalk.diskPerm_pow_switch_eq ha hb hs
  rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at he
  change (diskRotation n c r)^[j] (c + (p - a)) = (diskRotation n d r)^[j] (d + (p - b)) at he
  obtain ⟨hy, hyS⟩ := restrictedReach_iterate_diskRotation hc (m := 0) (k := j)
    (by simpa only [zero_add] using hj) hx hxS
  rw [he] at hy hyS
  simp only [zero_add] at hyS
  have hbound : j + (n - j) ≤ n := by omega
  have hz := (restrictedReach_iterate_diskRotation hd (k := n - j) hbound hy hyS).1
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hj, iterate_diskRotation_self hn] at hz

private theorem HasDenseCosetWalk.exists_infinite_restrictedOrbit {n : ℕ} {r : ℝ}
    (h : HasDenseCosetWalk n r) :
    ∃ (K : Set ℂ) (p : ℂ), CoveredByDenseCosets K ∧ (restrictedOrbit n r K p).Infinite := by
  classical
  have hn := h.order_ne_zero
  obtain ⟨p, a, c, A, H, h, hdense, hproper, hinf, hcoset, hc, hactive, hstep⟩ := h
  let x (i : ℕ) := c i + (p - a i)
  have ha : CoveredByDenseCosets (range a) := by
    refine ⟨A.image (fun b ↦ (b, H)), ?_, ?_⟩
    · intro t ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨hdense, h, hproper⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨b, hb, hbi⟩ := hcoset i
      exact ⟨(b, H), Finset.mem_image_of_mem _ hb, hbi⟩
  have hx : CoveredByDenseCosets (range x) := by
    let F (d : CosetWalk.DiskCenter) (z : ℂ) : ℂ := d + p + (-1) * z
    refine (CoveredByDenseCosets.iUnion (S := fun d ↦ F d '' range a) fun d ↦
      ha.affine_image _ (neg_ne_zero.2 one_ne_zero)).mono ?_
    rintro _ ⟨i, rfl⟩
    exact mem_iUnion.2 ⟨⟨c i, hc i⟩, a i, mem_range_self i, by
      simp [F, x, sub_eq_add_neg, add_assoc]⟩
  have hxinf : (range x).Infinite := by
    intro hxfin
    apply hinf
    refine (((finite_singleton rightCenter).insert leftCenter).image2
      (fun d y ↦ d + p - y) hxfin).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, hc i, x i, mem_range_self i, by dsimp [x]; ring⟩
  refine ⟨rotationImages n (range x) n, x 0, hx.rotationImages n n, hxinf.mono ?_⟩
  rintro _ ⟨i, rfl⟩
  change RestrictedReach n r (rotationImages n (range x) n) (x 0) (x i)
  induction i with
  | zero => exact .self (rotationImages_mono n (range x) (Nat.zero_le n) (mem_range_self 0))
  | succ i ih =>
    obtain ⟨k, hk⟩ := hstep i
    exact switch_eval_restrictedReach hn (hc i) (hc (i + 1)) (hactive i) (hactive (i + 1)) hk
      (mem_range_self i) ih

/-- Dense coset walks are equivalent to infinite restricted orbits on finitely many cosets
of dense subgroups with proper integer heights. -/
theorem hasDenseCosetWalk_iff_exists_infinite_restrictedOrbit {n : ℕ} {r : ℝ} :
    HasDenseCosetWalk n r ↔
      ∃ (K : Set ℂ) (p : ℂ), CoveredByDenseCosets K ∧ (restrictedOrbit n r K p).Infinite :=
  ⟨HasDenseCosetWalk.exists_infinite_restrictedOrbit,
    fun ⟨_, _, hK, hp⟩ ↦ hasDenseCosetWalk_of_infinite_restrictedOrbit hK hp⟩

end TDCSG.CriticalRadius

end
