/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HingeSpinBasic

/-! # Positional words and mixed three-cycles on a hinge register -/

@[expose] public section

open Equiv

namespace TDCSG.Physics.HingeSpin.Register

open SpinMask

noncomputable section

variable {ι : Type*} [Fintype ι] {N M : ℕ} {R : ℝ}
variable (P : Register ι N M R)

/-- The permutations of the registered sites induced by actual disk words. -/
def positionGroup : Subgroup (Perm ι) where
  carrier := {p | ∃ w : Word, ∀ i, (eval N M R w).1 (P.site i) = P.site (p i)}
  one_mem' := ⟨[], fun _ ↦ rfl⟩
  mul_mem' := by
    rintro p q ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u ++ v, fun i ↦ by
      simp only [eval_append, Prod.fst_mul, Perm.mul_apply, hv, hu]⟩
  inv_mem' := by
    rintro p ⟨w, hw⟩
    refine ⟨undo w, fun i ↦ ?_⟩
    rw [eval_undo, Prod.fst_inv]
    apply (eval N M R w).1.injective
    rw [Perm.inv_def, Perm.inv_def, (eval N M R w).1.apply_symm_apply, hw, p.apply_symm_apply]

theorem mem_positionGroup {p : Perm ι} :
    p ∈ P.positionGroup ↔
      ∃ w : Word, ∀ i, (eval N M R w).1 (P.site i) = P.site (p i) := Iff.rfl

theorem turn_mem_positionGroup (b : Bool) : P.turn b ∈ P.positionGroup :=
  ⟨[(b, 1)], fun i ↦ by simpa only [zpow_one] using P.step_zpow b 1 i⟩

theorem positionGroup_eq_closure : P.positionGroup = Subgroup.closure (Set.range P.turn) := by
  apply le_antisymm
  · rintro p ⟨w, hw⟩
    let G := Subgroup.closure (Set.range P.turn)
    have h (v : Word) : ∃ q ∈ G, ∀ i, (eval N M R v).1 (P.site i) = P.site (q i) := by
      induction v with
      | nil => exact ⟨1, G.one_mem, fun _ ↦ rfl⟩
      | cons a v ih =>
        obtain ⟨b, k⟩ := a
        obtain ⟨q, hq, hstep⟩ := ih
        refine ⟨P.turn b ^ k * q, G.mul_mem (G.zpow_mem (Subgroup.subset_closure ⟨b, rfl⟩) k)
          hq, fun i ↦ ?_⟩
        rw [show (b, k) :: v = [(b, k)] ++ v from rfl, eval_append, Prod.fst_mul,
          Perm.mul_apply, Perm.mul_apply, hstep, P.step_zpow]
    obtain ⟨q, hq, hv⟩ := h w
    convert hq using 1
    exact Equiv.ext fun i ↦ P.injective ((hw i).symm.trans (hv i))
  · rw [Subgroup.closure_le]
    rintro _ ⟨b, rfl⟩
    exact P.turn_mem_positionGroup b

private theorem active_pow (b : Bool) (k : ℕ) (i : ι) :
    P.active b ((P.turn b ^ k) i) ↔ P.active b i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, P.active_turn, ih]

private theorem not_active_other (b : Bool) {i : ι} (hi : P.active b i)
    (hij : i ≠ P.joint) : ¬ P.active (!b) i := by
  intro h
  apply hij
  apply (P.overlap i).mp
  cases b
  · exact ⟨hi, h⟩
  · exact ⟨h, hi⟩

private theorem active_or_other (b : Bool) (i : ι) : P.active b i ∨ P.active (!b) i := by
  cases b
  · exact P.cover i
  · exact (P.cover i).symm

private theorem exists_active_ne_joint (b : Bool) (hb : 2 ≤ order N M b) :
    ∃ i, P.active b i ∧ i ≠ P.joint := by
  by_contra! h
  have hcard : Nat.card {i // P.active b i} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨P.joint, P.active_joint b⟩, fun i ↦ Subtype.ext (h i i.property)⟩
  change Nat.card {i // dist (P.site i) (SpinMask.center b) < R} = 1 at hcard
  rw [P.card_active] at hcard
  omega

/-- Powers sending the joint to opposite sides have a three-cycle as their commutator. -/
theorem mixed_cycle_mem_positionGroup [DecidableEq ι] (b : Bool) {x y : ι}
    (hx : P.active b x) (hxj : x ≠ P.joint)
    (hy : P.active (!b) y) (hyj : y ≠ P.joint) :
    swap P.joint y * swap P.joint x ∈ P.positionGroup := by
  obtain ⟨k, hk⟩ := P.reachable b x hx
  obtain ⟨l, hl⟩ := P.reachable (!b) y hy
  let a := P.turn b ^ k
  let c := P.turn (!b) ^ l
  have ha : a ∈ P.positionGroup := P.positionGroup.pow_mem (P.turn_mem_positionGroup b) k
  have hc : c ∈ P.positionGroup := P.positionGroup.pow_mem (P.turn_mem_positionGroup (!b)) l
  have hcomm : a * c * a⁻¹ * c⁻¹ ∈ P.positionGroup :=
    P.positionGroup.mul_mem (P.positionGroup.mul_mem (P.positionGroup.mul_mem ha hc)
      (P.positionGroup.inv_mem ha)) (P.positionGroup.inv_mem hc)
  change a P.joint = x at hk
  change c P.joint = y at hl
  have af (i : ι) (hi : ¬ P.active b i) : a i = i :=
    Perm.pow_apply_eq_self_of_apply_eq_self (P.turn_fixed b i hi) k
  have cf (i : ι) (hi : ¬ P.active (!b) i) : c i = i :=
    Perm.pow_apply_eq_self_of_apply_eq_self (P.turn_fixed (!b) i hi) l
  have acancel (i : ι) : a (a⁻¹ i) = i := a.apply_symm_apply i
  have ccancel (i : ι) : c (c⁻¹ i) = i := c.apply_symm_apply i
  have afi (i : ι) (hi : ¬ P.active b i) : a⁻¹ i = i := by
    apply a.injective
    rw [acancel, af i hi]
  have cfi (i : ι) (hi : ¬ P.active (!b) i) : c⁻¹ i = i := by
    apply c.injective
    rw [ccancel, cf i hi]
  have a_in (i : ι) (hi : P.active b i) : P.active b (a⁻¹ i) := by
    rw [← P.active_pow b k (a⁻¹ i)]
    simpa only [show P.turn b ^ k = a from rfl, acancel] using hi
  have c_in (i : ι) (hi : P.active (!b) i) : P.active (!b) (c⁻¹ i) := by
    rw [← P.active_pow (!b) l (c⁻¹ i)]
    simpa only [show P.turn (!b) ^ l = c from rfl, ccancel] using hi
  have an (i : ι) (hi : i ≠ x) : a⁻¹ i ≠ P.joint := by
    intro hj
    exact hi (by rw [← hk, ← hj, acancel])
  have cn (i : ι) (hi : i ≠ y) : c⁻¹ i ≠ P.joint := by
    intro hj
    exact hi (by rw [← hl, ← hj, ccancel])
  have cy (i : ι) (hi : P.active b i) (hij : i ≠ P.joint) : ¬ P.active (!b) i :=
    P.not_active_other b hi hij
  have ax (i : ι) (hi : P.active (!b) i) (hij : i ≠ P.joint) : ¬ P.active b i := by
    simpa only [Bool.not_not] using P.not_active_other (!b) hi hij
  have hax : a⁻¹ x = P.joint := a.symm_apply_eq.mpr hk.symm
  have hcy : c⁻¹ y = P.joint := c.symm_apply_eq.mpr hl.symm
  have hxy : x ≠ y := fun h ↦ cy x hx hxj (h ▸ hy)
  convert hcomm using 1
  ext i
  simp only [Perm.mul_apply]
  obtain rfl | hij := eq_or_ne i P.joint
  · rw [swap_apply_left, swap_apply_of_ne_of_ne hxj hxy,
      afi _ (ax _ (c_in _ (P.active_joint (!b))) (cn _ hyj.symm)), ccancel, hk]
  obtain rfl | hix := eq_or_ne i x
  · rw [swap_apply_right, swap_apply_left, cfi _ (cy _ hx hxj), hax, hl, af _ (ax _ hy hyj)]
  obtain rfl | hiy := eq_or_ne i y
  · rw [swap_apply_of_ne_of_ne hyj hxy.symm, swap_apply_right, hcy,
      cf _ (cy _ (a_in _ (P.active_joint b)) (an _ hxj.symm)),
      acancel]
  rw [swap_apply_of_ne_of_ne hij hix, swap_apply_of_ne_of_ne hij hiy]
  rcases P.active_or_other b i with hi | hi
  · rw [cfi _ (cy _ hi hij), cf _ (cy _ (a_in _ hi) (an _ hix)), acancel]
  · rw [afi _ (ax _ (c_in _ hi) (cn _ hiy)), ccancel, af _ (ax _ hi hij)]

variable [DecidableEq ι]

private theorem same_side_cycle_mem (b : Bool) (hb : 2 ≤ order N M (!b)) {x y : ι}
    (hx : P.active b x) (hxj : x ≠ P.joint) (hy : P.active b y) (hyj : y ≠ P.joint)
    (hxy : x ≠ y) : swap P.joint y * swap P.joint x ∈ P.positionGroup := by
  obtain ⟨z, hz, hzj⟩ := P.exists_active_ne_joint (!b) hb
  have hxz : x ≠ z := fun h ↦ P.not_active_other b hx hxj (h ▸ hz)
  have hyz : y ≠ z := fun h ↦ P.not_active_other b hy hyj (h ▸ hz)
  let c := swap P.joint z * swap P.joint x
  have hc : c ∈ P.positionGroup := P.mixed_cycle_mem_positionGroup b hx hxj hz hzj
  have hd := P.mixed_cycle_mem_positionGroup b hy hyj hz hzj
  have hj : c P.joint = x := by
    simp only [c, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hxj hxz]
  have hcz : c z = P.joint := by
    simp only [c, Perm.mul_apply, swap_apply_of_ne_of_ne hzj hxz.symm, swap_apply_right]
  have hcy : c y = y := by
    simp only [c, Perm.mul_apply, swap_apply_of_ne_of_ne hyj hxy.symm,
      swap_apply_of_ne_of_ne hyj hyz]
  have hconj := P.positionGroup.mul_mem (P.positionGroup.mul_mem hc hd)
    (P.positionGroup.inv_mem hc)
  suffices h : c * (swap P.joint z * swap P.joint y) * c⁻¹ = swap P.joint y * swap P.joint x
    from h ▸ hconj
  calc
    _ = swap (c P.joint) (c z) * swap (c P.joint) (c y) := by
      rw [swap_apply_apply, swap_apply_apply]
      group
    _ = _ := by
      rw [hj, hcz, hcy, swap_comm x P.joint]
      have hswap := swap_apply_apply (swap P.joint x) P.joint y
      rw [swap_apply_left, swap_apply_of_ne_of_ne hyj hxy.symm, swap_inv] at hswap
      rw [hswap, ← mul_assoc, ← mul_assoc, swap_mul_self, one_mul]

/-- Every three-cycle through the joint is induced by a disk word. -/
theorem joint_cycle_mem_positionGroup (hN : 2 ≤ N) (hM : 2 ≤ M) {x y : ι}
    (hxj : x ≠ P.joint) (hyj : y ≠ P.joint) :
    swap P.joint y * swap P.joint x ∈ P.positionGroup := by
  by_cases hxy : x = y
  · subst y
    simp [P.positionGroup.one_mem]
  rcases P.cover x with hx | hx <;> rcases P.cover y with hy | hy
  · exact P.same_side_cycle_mem false hM hx hxj hy hyj hxy
  · exact P.mixed_cycle_mem_positionGroup false hx hxj hy hyj
  · exact P.mixed_cycle_mem_positionGroup true hx hxj hy hyj
  · exact P.same_side_cycle_mem true hN hx hxj hy hyj hxy

end
end TDCSG.Physics.HingeSpin.Register
end
