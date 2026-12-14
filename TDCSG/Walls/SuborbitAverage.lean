/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SuborbitBasic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.GroupTheory.CosetCover

/-!
# Exact stabilizer averages on finite supports

The compression of a stabilizer average is constant on the intersections
of its finite orbits with the support and vanishes on its infinite orbits.
-/

public section

open MulAction
open scoped Pointwise

namespace TDCSG.Suborbit

/-- Avoid finitely many prescribed images of points with infinite orbits. -/
private theorem exists_smul_ne {M Y ι : Type*} [Group M] [MulAction M Y] [Finite ι]
    (x y : ι → Y) (hx : ∀ i, (orbit M (x i)).Infinite) :
    ∃ g : M, ∀ i, g • x i ≠ y i := by
  classical
  let _ := Fintype.ofFinite ι
  by_contra! h
  let s : Finset ι := Finset.univ.filter fun i ↦ y i ∈ orbit M (x i)
  let a (i : ι) : M := if hi : y i ∈ orbit M (x i) then (mem_orbit_iff.mp hi).choose else 1
  have hcover : ⋃ i ∈ s, a i • (stabilizer M (x i) : Set M) = Set.univ := by
    refine Set.eq_univ_of_forall fun g ↦ ?_
    obtain ⟨i, hi⟩ := h g
    have hy : y i ∈ orbit M (x i) := ⟨g, hi⟩
    have ha : a i • x i = y i := by
      rw [show a i = (mem_orbit_iff.mp hy).choose by simp [a, hy]]
      exact (mem_orbit_iff.mp hy).choose_spec
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, ?_⟩
    rw [mem_leftCoset_iff, SetLike.mem_coe, mem_stabilizer_iff, mul_smul, hi, ← ha, inv_smul_smul]
  obtain ⟨i, _, hfinite⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcover
  exact hfinite.index_ne_zero ((index_stabilizer M (x i)).trans (hx i).ncard)

open Classical in
/-- The uniform sum on a finite orbit pushes forward to a uniform sum on
its image under any equivariant map. -/
private theorem sum_orbit_indicator {M Y Z : Type*} [Group M] [MulAction M Y] [MulAction M Z]
    {u : Y} [Fintype (orbit M u)] (φ : Y → Z) (hφ : ∀ (g : M) v, φ (g • v) = g • φ v)
    (x : Z) :
    (∑ t : orbit M u, if φ t.val = x then (1 : ℂ) else 0) =
      if x ∈ orbit M (φ u) then (Fintype.card (orbit M u) : ℂ) *
        ((orbit M (φ u)).ncard : ℂ)⁻¹ else 0 := by
  classical
  have hz (t : orbit M u) : φ t.val ∈ orbit M (φ u) := by
    obtain ⟨g, hg⟩ := t.property
    exact ⟨g, (hφ g u).symm.trans (congrArg φ hg)⟩
  by_cases hx : x ∈ orbit M (φ u)
  · have hfin : (orbit M (φ u)).Finite := by
      apply (Set.finite_range (fun t : orbit M u ↦ φ t.val)).subset
      rintro y ⟨g, rfl⟩
      exact ⟨⟨g • u, mem_orbit u g⟩, hφ g u⟩
    let _ := hfin.fintype
    have hcard : ((orbit M (φ u)).ncard : ℂ) = (Fintype.card (orbit M (φ u)) : ℂ) := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have hpos : (orbit M (φ u)).ncard ≠ 0 :=
      ((Set.ncard_pos hfin).mpr (nonempty_orbit (φ u))).ne'
    have hconst (y : orbit M (φ u)) :
        (∑ t : orbit M u, if φ t.val = y.val then (1 : ℂ) else 0) =
          ∑ t : orbit M u, if φ t.val = x then (1 : ℂ) else 0 := by
      have hy : (y : Z) ∈ orbit M x := (orbit_eq_iff.mpr hx).symm ▸ y.property
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp hy
      let e : Equiv.Perm (orbit M u) := MulAction.toPerm g
      rw [← Equiv.sum_comp e (fun t ↦ if φ t.val = y.val then (1 : ℂ) else 0)]
      simp [e, hg.symm, hφ, smul_left_cancel_iff]
    have htotal : (∑ y : orbit M (φ u), ∑ t : orbit M u,
        if φ t.val = y.val then (1 : ℂ) else 0) = (Fintype.card (orbit M u) : ℂ) := by
      rw [Finset.sum_comm]
      have hone (t : orbit M u) : (∑ y : orbit M (φ u),
          if φ t.val = y.val then (1 : ℂ) else 0) = 1 := by
        let z : orbit M (φ u) := ⟨φ t.val, hz t⟩
        simpa only [← Subtype.coe_inj, z] using Fintype.sum_ite_eq z (fun _ ↦ (1 : ℂ))
      simp [hone]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard] at htotal
    rw [ite_eq_left hx, ← htotal, mul_comm (((orbit M (φ u)).ncard : ℂ)),
      mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos), mul_one]
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro t _
    exact ite_eq_right (show φ t.val ≠ x from fun h ↦ hx (h ▸ hz t))

variable {X : Type*} {k n : ℕ} {G : Subgroup (Equiv.Perm X)} {f : Fin k ↪ X}

open Classical in
/-- A uniform average of finitely many permutations realizes the exact
compression of a subgroup's orbit averages on the listed sites. -/
theorem exists_uniform_orbit_average (H : Subgroup (Equiv.Perm X)) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : Fin m → H,
      (Matrix.of fun i j ↦
        if f i ∈ orbit H (f j) then ((orbit H (f j)).ncard : ℂ)⁻¹ else 0) =
        (m : ℂ)⁻¹ • ∑ a, kernel f (g a).val := by
  classical
  let I := {i : Fin k // (orbit H (f i)).Finite}
  let u : I → X := fun i ↦ f i.val
  have hu : (orbit H u).Finite := by
    refine (Set.Finite.pi (fun i : I ↦ i.property)).subset ?_
    rintro _ ⟨g, rfl⟩ i _
    exact mem_orbit (u i) g
  let _ : Fintype (orbit H u) := hu.fintype
  choose τ hτ using fun t : orbit H u ↦ mem_orbit_iff.mp t.property
  let J := {i : Fin k // (orbit H (f i)).Infinite}
  let x (p : orbit H u × J × Fin k) : X := τ p.1 • f p.2.1.val
  let y (p : orbit H u × J × Fin k) : X := f p.2.2
  obtain ⟨g, hg⟩ := exists_smul_ne (M := H) x y (fun p ↦ by
    simpa only [x, orbit_smul] using p.2.1.property)
  have : Nonempty (orbit H u) := ⟨⟨u, mem_orbit_self u⟩⟩
  have hcard : (Fintype.card (orbit H u) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (Matrix.of fun i j ↦
        if f i ∈ orbit H (f j) then ((orbit H (f j)).ncard : ℂ)⁻¹ else 0) =
      (Fintype.card (orbit H u) : ℂ)⁻¹ • ∑ t : orbit H u, kernel f (g * τ t).val := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, kernel]
    change _ = (Fintype.card (orbit H u) : ℂ)⁻¹ * ∑ t : orbit H u,
      if (g * τ t) • f j = f i then 1 else 0
    by_cases hj : (orbit H (f j)).Finite
    · let j' : I := ⟨j, hj⟩
      have hterm (t : orbit H u) : (g * τ t) • f j = (g • t).val j' := by
        simpa only [mul_smul, orbit.coe_smul, Pi.smul_apply] using
          congrArg (g • ·) (congrFun (hτ t) j')
      simp_rw [hterm]
      have hperm : (∑ t : orbit H u, if (g • t).val j' = f i then (1 : ℂ) else 0) =
          ∑ t : orbit H u, if t.val j' = f i then (1 : ℂ) else 0 :=
        Equiv.sum_comp (MulAction.toPerm g)
          (fun (t : orbit H u) ↦ if t.val j' = f i then 1 else 0)
      rw [hperm, sum_orbit_indicator (M := H) (u := u) (fun v ↦ v j') (fun _ _ ↦ rfl) (f i)]
      change (if f i ∈ orbit H (f j) then ((orbit H (f j)).ncard : ℂ)⁻¹ else 0) =
        (Fintype.card (orbit H u) : ℂ)⁻¹ * (if f i ∈ orbit H (f j) then
          (Fintype.card (orbit H u) : ℂ) * ((orbit H (f j)).ncard : ℂ)⁻¹ else 0)
      split_ifs
      · rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
      · rw [mul_zero]
    · have hzero (t : orbit H u) : (g * τ t) • f j ≠ f i := by
        simpa only [x, y, mul_smul] using hg (t, ⟨j, hj⟩, i)
      have hinf : (orbit H (f j)).Infinite := hj
      simp [hzero, hinf.ncard]
  let e := (Fintype.equivFin (orbit H u)).symm
  refine ⟨_, Fintype.card_pos, fun a ↦ g * τ (e a), ?_⟩
  rw [heq, Equiv.sum_comp e (fun t ↦ kernel f (g * τ t).val)]

private theorem block_apply_eq_ite (B : Finset (Fin k)) (i j : Fin k) :
    block B i j = if i ∈ B ∧ j ∈ B then 1 else 0 := by
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;>
    simp [block, indicator, Matrix.vecMulVec_apply, Pi.star_apply, hi, hj]

/-- On the listed sites, averaging the stabilizer of `f q` gives the singleton
block at `q` and blocks of weight at most `1 / n` at the other sites. -/
theorem exists_average (hsep : Separated G f n) (hn : 1 < n) (q : Fin k) :
    ∃ w : Finset (Fin k) → ℝ, (∀ B, 0 ≤ w B) ∧
      (∀ i, (∑ B : Finset (Fin k), if i ∈ B then w B else 0) ≤
        if i = q then 0 else (n : ℝ)⁻¹) ∧
      block {q} + ∑ B : Finset (Fin k), (w B : ℂ) • block B ∈
        Submodule.span ℂ (Set.range (fun g : G ↦ kernel f g.val)) := by
  classical
  let H := G ⊓ stabilizer (Equiv.Perm X) (f q)
  let B (i : Fin k) := Finset.univ.filter fun j ↦ f j ∈ orbit H (f i)
  have hmem (i j : Fin k) : i ∈ B j ↔ f i ∈ orbit H (f j) := by simp [B]
  have hself (i : Fin k) : i ∈ B i := (hmem i i).mpr (mem_orbit_self _)
  have horbit {i j : Fin k} (h : i ∈ B j) : orbit H (f i) = orbit H (f j) :=
    orbit_eq_iff.mpr ((hmem i j).mp h)
  have hblock {i j : Fin k} (h : i ∈ B j) : B i = B j :=
    Finset.ext fun l ↦ (hmem l i).trans (horbit h ▸ (hmem l j).symm)
  have hqOrbit : orbit H (f q) = {f q} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact mem_stabilizer_iff.mp g.property.2
  have hqBlock : B q = {q} := by
    ext i
    rw [hmem, hqOrbit, Set.mem_singleton_iff, Finset.mem_singleton, f.injective.eq_iff]
  let w (K : Finset (Fin k)) : ℝ := if h : ∃ j, j ≠ q ∧ K = B j then
    ((orbit H (f h.choose)).ncard : ℝ)⁻¹ else 0
  have hwpos (K : Finset (Fin k)) : 0 ≤ w K := by
    unfold w
    split <;> positivity
  have hwq : w (B q) = 0 := by
    apply dite_eq_right
    rintro ⟨j, hj, h⟩
    have hjmem := hself j
    rw [← h, hqBlock, Finset.mem_singleton] at hjmem
    exact hj hjmem
  have hwne {i : Fin k} (hi : i ≠ q) : w (B i) = ((orbit H (f i)).ncard : ℝ)⁻¹ := by
    have hex : ∃ j, j ≠ q ∧ B i = B j := ⟨i, hi, rfl⟩
    rw [show w (B i) = _ by exact dite_eq_left hex]
    rw [horbit (hex.choose_spec.2 ▸ hself i : i ∈ B hex.choose)]
  have hwzero {i : Fin k} {K : Finset (Fin k)} (hi : i ∈ K) (hK : K ≠ B i) : w K = 0 := by
    apply dite_eq_right
    rintro ⟨j, _, rfl⟩
    exact hK (hblock hi).symm
  refine ⟨w, hwpos, ?_, ?_⟩
  · intro i
    rw [Finset.sum_eq_single_of_mem (B i) (Finset.mem_univ _) (fun K _ hK ↦ by
      by_cases hi : i ∈ K
      · simp [hi, hwzero hi hK]
      · simp [hi])]
    rw [ite_eq_left (hself i)]
    by_cases hi : i = q
    · subst i
      simp [hwq]
    · rw [ite_eq_right hi, hwne hi]
      rcases (orbit H (f i)).finite_or_infinite with hfin | hinf
      · obtain ⟨g, hg, hinj⟩ := hsep i q hi
        have hcard : n ≤ (orbit H (f i)).ncard := by
          have hsubset : Set.range (fun a ↦ (g a).val (f i)) ⊆ orbit H (f i) := by
            rintro _ ⟨a, rfl⟩
            exact ⟨⟨(g a).val, (g a).property, mem_stabilizer_iff.mpr (hg a)⟩, rfl⟩
          simpa [Set.ncard_range_of_injective hinj] using Set.ncard_le_ncard hsubset hfin
        have hnpos : 0 < n := Nat.zero_lt_of_lt hn
        exact (inv_le_inv₀ (by exact_mod_cast hnpos.trans_le hcard) (by exact_mod_cast hnpos)).2
          (by exact_mod_cast hcard)
      · simp [hinf.ncard]
  · have hsum (i j : Fin k) :
        (∑ K : Finset (Fin k), (w K : ℂ) • block K) i j =
          if i ∈ B j then (w (B j) : ℂ) else 0 := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, block_apply_eq_ite]
      rw [Finset.sum_eq_single_of_mem (B j) (Finset.mem_univ _) (fun K _ hK ↦ by
        by_cases hj : j ∈ K
        · simp [hwzero hj hK]
        · simp [hj])]
      by_cases hi : i ∈ B j <;> simp [hi, hself]
    have heq : block {q} + ∑ K : Finset (Fin k), (w K : ℂ) • block K =
        Matrix.of (fun i j ↦
          if f i ∈ orbit H (f j) then ((orbit H (f j)).ncard : ℂ)⁻¹ else 0) := by
      ext i j
      rw [Matrix.add_apply, hsum, Matrix.of_apply, block_apply_eq_ite]
      by_cases hj : j = q
      · subst j
        simp [hwq, hqOrbit, f.injective.eq_iff]
      · rw [hwne hj]
        simp [hj, hmem]
    obtain ⟨m, _, g, hg⟩ := exists_uniform_orbit_average (f := f) H
    rw [heq, hg]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ Submodule.subset_span ?_)
    exact ⟨⟨(g a).val, (g a).property.1⟩, rfl⟩

end TDCSG.Suborbit
