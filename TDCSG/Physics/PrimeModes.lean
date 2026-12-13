/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CloudGlobal
public import TDCSG.Physics.Lattice
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Prime quotients of the fivefold translations

Write a shift as 2E x with x in ℤ[ζ]. For prime p classify additive maps f to 𝔽ₚ
satisfying f(ζ x) = a f(x).

* Each nonzero map is a scalar times evaluation at a root of Φ₅.
* With f(1) = 1 the count is one for p = 5, four for 5 ∣ p − 1 and zero otherwise.
* Each normalized map gives an index p kernel. Every coset has arbitrarily small
  representatives realized by strict words above the critical radius.
-/

@[expose] public section

noncomputable section

open Polynomial Filter
open scoped goldenRatio Topology

namespace TDCSG.Five.PrimeModes

/-- Coefficients of the global translations in units of the chord. -/
abbrev Order := Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

/-- The fivefold rotation on the coefficients acts by multiplication by this element. -/
def rot : Order := ⟨zeta, Algebra.subset_adjoin (Set.mem_singleton _)⟩

/-- Integral power basis of the chord coefficients. -/
def basis := Algebra.adjoin.powerBasis' (isPrimitiveRoot_zeta.isIntegral (by decide))

theorem basis_gen : basis.gen = rot := Algebra.adjoin.powerBasis'_gen _

variable {p : ℕ} [hp : Fact p.Prime]

/-- A normalized additive reading of the shifts with a scalar rotation action. -/
def Reading (p : ℕ) :=
  {f : Order →+ ZMod p // f 1 = 1 ∧ ∃ a : ZMod p, ∀ x, f (rot * x) = a * f x}

/-- The possible rotation multipliers, including the exceptional characteristic. -/
def multipliers (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  if p = 5 then {1} else primitiveRoots 5 (ZMod p)

theorem eval_iff (a : ZMod p) :
    aeval a (minpoly ℤ basis.gen) = 0 ↔ a ∈ multipliers p := by
  have he : minpoly ℤ basis.gen = cyclotomic 5 ℤ := by
    rw [basis_gen, ← minpoly.algebraMap_eq (B := Order) (B' := ℂ) Subtype.val_injective]
    exact (cyclotomic_eq_minpoly isPrimitiveRoot_zeta (by decide)).symm
  rw [he, aeval_def, ← eval_map, map_cyclotomic, multipliers]
  split
  · subst p
    rw [Finset.mem_singleton]
    constructor
    · intro h
      have he := congrArg (eval a) (cyclotomic_prime_mul_X_sub_one (ZMod 5) 5)
      simpa [h, ZMod.pow_card, sub_eq_zero] using he.symm
    · rintro rfl
      rw [cyclotomic_prime, eval_finsetSum]
      simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_ofNat, mul_one]
      exact_mod_cast (ZMod.natCast_eq_zero_iff 5 5).mpr dvd_rfl
  · rename_i h
    have : NeZero (5 : ZMod p) := ⟨by
      exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 5 p).mp
        (mt (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 5)).mp h))⟩
    rw [mem_primitiveRoots (by decide), ← isRoot_cyclotomic_iff]
    rfl

/-- Evaluation in the residue field, defined on the actual complex subring. -/
def reduce (a : ↥(multipliers p)) : Order →ₐ[ℤ] ZMod p :=
  basis.lift a.val ((eval_iff a.val).mpr a.property)

@[simp] theorem reduce_rot (a : ↥(multipliers p)) : reduce a rot = a.val :=
  by rw [← basis_gen, reduce, PowerBasis.lift_gen]

private theorem on_powers {f : Order →+ ZMod p} {a : ZMod p}
    (h : ∀ x, f (rot * x) = a * f x) (i : ℕ) : f (rot ^ i) = a ^ i * f 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', h, ih, pow_succ', mul_assoc]

private theorem expansion {f : Order →+ ZMod p} {a : ZMod p}
    (h : ∀ x, f (rot * x) = a * f x) (x : Order) :
    f x = (∑ i, (basis.basis.repr x i : ZMod p) * a ^ (i : ℕ)) * f 1 := by
  conv => lhs; rw [← basis.basis.sum_repr x]
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul, basis.basis_eq_pow, mul_assoc]
  rw [basis_gen, on_powers h]

private theorem mem_of_ne_zero {f : Order →+ ZMod p} {a : ZMod p}
    (h : ∀ x, f (rot * x) = a * f x) (hf : f 1 ≠ 0) : a ∈ multipliers p := by
  have h5 : rot ^ 5 = 1 := Subtype.ext zeta_pow_five
  have ha : a ^ 5 = 1 := by
    apply mul_right_cancel₀ hf
    rw [← on_powers h, h5, one_mul]
  rw [multipliers]
  split
  · subst p
    rw [Finset.mem_singleton, ← ZMod.pow_card a]
    exact ha
  · rename_i hne
    have hn : a ≠ 1 := by
      intro he
      subst a
      have hz : 1 + rot + rot ^ 2 + rot ^ 3 + rot ^ 4 = 0 :=
        Subtype.ext one_add_zeta_add
      have ht := congrArg f hz
      rw [map_add, map_add, map_add, map_add, map_zero, on_powers h, on_powers h,
        on_powers h, show f rot = f 1 by simpa using h 1] at ht
      have hz' : ((5 : ℕ) : ZMod p) * f 1 = 0 := by
        simp only [one_pow, one_mul] at ht
        convert ht using 1
        push_cast
        ring
      exact hne ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 5)).mp
        ((ZMod.natCast_eq_zero_iff 5 p).mp ((mul_eq_zero.mp hz').resolve_right hf)))
    rw [mem_primitiveRoots (by decide)]
    have ho := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one ha)
    rw [← ho.resolve_left (mt orderOf_eq_one_iff.mp hn)]
    exact IsPrimitiveRoot.orderOf _

/-- A nonzero reading is forced to be a nonzero multiple of evaluation. -/
theorem classify {f : Order →+ ZMod p} {a : ZMod p} (hf : f ≠ 0)
    (h : ∀ x, f (rot * x) = a * f x) :
    f 1 ≠ 0 ∧ ∃ ha : a ∈ multipliers p, ∀ x, f x = reduce ⟨a, ha⟩ x * f 1 := by
  have h1 : f 1 ≠ 0 := by
    intro hz
    apply hf
    ext x
    rw [expansion h x, hz, mul_zero, AddMonoidHom.zero_apply]
  have ha := mem_of_ne_zero h h1
  let g := reduce ⟨a, ha⟩
  have hg : ∀ x, g.toLinearMap.toAddMonoidHom (rot * x) =
      a * g.toLinearMap.toAddMonoidHom x := by
    intro x
    change g (rot * x) = a * g x
    rw [map_mul, reduce_rot]
  refine ⟨h1, ha, fun x ↦ ?_⟩
  have he : g x = _ := expansion hg x
  change g x = _ * g 1 at he
  rw [map_one, mul_one] at he
  rw [expansion h x, ← he]

/-- Reading the multiplier and evaluating at it are inverse constructions. -/
def readingEquiv : Reading p ≃ ↥(multipliers p) where
  toFun f := ⟨f.val rot, by
    obtain ⟨h1, a, ha⟩ := f.property
    rw [show f.val rot = a by simpa [h1] using ha 1]
    exact mem_of_ne_zero ha (by rw [h1]; exact one_ne_zero)⟩
  invFun a := ⟨(reduce a).toLinearMap.toAddMonoidHom, map_one (reduce a), a.val, by
    intro x
    exact (map_mul (reduce a) rot x).trans (by rw [reduce_rot]; rfl)⟩
  left_inv f := by
    obtain ⟨h1, a, ha⟩ := f.property
    have hn : f.val ≠ 0 := fun hz ↦ one_ne_zero (h1.symm.trans (by rw [hz]; rfl))
    obtain ⟨_, hm, he⟩ := classify hn ha
    apply Subtype.ext
    ext x
    change reduce ⟨f.val rot, _⟩ x = f.val x
    have ht : f.val rot = a := by simpa [h1] using ha 1
    subst a
    rw [he x, h1, mul_one]
  right_inv a := Subtype.ext (reduce_rot a)

theorem primitive_iff :
    (∃ a : ZMod p, IsPrimitiveRoot a 5) ↔ 5 ∣ p - 1 := by
  constructor
  · rintro ⟨a, ha⟩
    exact ha.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (ha.ne_zero (by decide)))
  · intro h
    rw [← ZMod.card_units p] at h
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 5 h
    exact ⟨u, IsPrimitiveRoot.coe_units_iff.mpr (hu ▸ IsPrimitiveRoot.orderOf u)⟩

/-- The exact number of normalized readings for every rational prime. -/
theorem card_reading :
    Nat.card (Reading p) = if p = 5 then 1 else if 5 ∣ p - 1 then 4 else 0 := by
  rw [Nat.card_congr readingEquiv, Nat.card_eq_fintype_card, Fintype.card_coe, multipliers]
  split
  · exact Finset.card_singleton _
  · split
    · rename_i hd
      obtain ⟨a, ha⟩ := primitive_iff.mpr hd
      rw [ha.card_primitiveRoots]
      decide
    · rename_i hd
      apply Finset.card_eq_zero.mpr
      exact Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
        hd (primitive_iff.mp ⟨a, (mem_primitiveRoots (by decide)).mp ha⟩)

/-- Existence of a scalar mode, including the ramified prime. -/
theorem nonempty_reading :
    Nonempty (Reading p) ↔ p = 5 ∨ 5 ∣ p - 1 := by
  have : Finite (Reading p) := Finite.of_equiv _ readingEquiv.symm
  have h := Nat.card_pos_iff (α := Reading p)
  rw [and_iff_left this] at h
  rw [← h, card_reading]
  split_ifs <;> simp_all

/-- Normalization prevents overcounting the same quotient by a change of scalar. -/
theorem ker_injective : Function.Injective (fun f : Reading p ↦ f.val.ker) := by
  intro f g h
  apply Subtype.ext
  ext x
  let n := (f.val x).val
  have hx : x - n • (1 : Order) ∈ f.val.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, f.property.1, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val, sub_self]
  change f.val.ker = g.val.ker at h
  rw [h, AddMonoidHom.mem_ker, map_sub, map_nsmul, g.property.1, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val, sub_eq_zero] at hx
  exact hx.symm

/-- The kernel quotient has exactly p elements, with its additive structure. -/
def quotientEquiv (f : Reading p) : (Order ⧸ f.val.ker) ≃+ ZMod p :=
  QuotientAddGroup.quotientKerEquivOfSurjective f.val fun a ↦ by
    refine ⟨a.val • (1 : Order), ?_⟩
    rw [map_nsmul, f.property.1, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

open Cyc
local notation "E" => embed pointE

/-- Half of each physical translation lies on the weight-zero lattice. In particular
the reading of a shift is attached to an unambiguous lattice point. -/
theorem unique_label (x : Order) :
    ∃! l : Label, Label.weight l = 0 ∧ Label.proj l = E * x.val := by
  let d (i : Fin basis.dim) : Label :=
    Label.basis (Fin.ofNat 5 i.val + 1) - Label.basis (Fin.ofNat 5 i.val + 2)
  have hd (i : Fin basis.dim) : Label.proj (d i) = E * (basis.basis i).val := by
    have he : E = zeta - zeta ^ 2 := by simp [embed, pointE, sub_eq_add_neg]
    rw [basis.basis_eq_pow, basis_gen, he]
    simp only [d, map_sub, Label.proj_basis, dir_add]
    simp only [dir, Fin.val_ofNat, zeta_pow_mod]
    change zeta ^ i.val * zeta ^ 1 - zeta ^ i.val * zeta ^ 2 =
      (zeta - zeta ^ 2) * zeta ^ i.val
    ring
  let l := ∑ i, basis.basis.repr x i • d i
  have hw : Label.weight l = 0 := by
    simp only [l, map_sum, map_zsmul, d, map_sub, Label.weight_basis, sub_self, smul_zero,
      Finset.sum_const_zero]
  have he : Label.proj l = E * x.val := by
    conv => rhs; rw [← basis.basis.sum_repr x]
    change _ = E * Order.val (∑ i, basis.basis.repr x i • basis.basis i)
    simp only [l, map_sum, map_zsmul, hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
    rfl
  exact ⟨l, ⟨hw, he⟩, fun _ h ↦ Label.eq_of_weight_proj (h.1.trans hw.symm)
    (h.2.trans he.symm)⟩

private def tau : Order := rot + rot ^ 4

private theorem tau_val : tau.val = ((φ - 1 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, ← zeta_add_zeta_pow_four]
  rfl

private theorem tau_unit : IsUnit tau := by
  refine IsUnit.of_mul_eq_one (-(rot ^ 2 + rot ^ 3)) ?_
  apply Subtype.ext
  change tau.val * -(zeta ^ 2 + zeta ^ 3) = 1
  rw [tau_val, zeta_sq_add_zeta_cube, neg_neg]
  norm_cast
  linear_combination Real.goldenRatio_sq

theorem reading_eq (f : Reading p) (x : Order) :
    f.val x = reduce (readingEquiv f) x := by
  exact (congrArg (fun g : Reading p ↦ g.val x) (readingEquiv.symm_apply_apply f)).symm

/-- Every residue occurs at arbitrarily small nonzero physical displacements.
The exponent step p − 1 preserves the residue of the coefficient. -/
theorem small_shift (f : Reading p) (b : ZMod p) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Order, f.val x = b ∧ 0 < ‖2 * E * x.val‖ ∧ ‖2 * E * x.val‖ < ε := by
  let n := b.val + p
  have hn : 0 < n := Nat.add_pos_right _ hp.out.pos
  have hs := (tendsto_chordScale.mul_const (n : ℂ)).norm.eventually_lt_const
    (show ‖(0 : ℂ) * (n : ℂ)‖ < ε by simpa)
  obtain ⟨k, hk⟩ := eventually_atTop.mp hs
  have hstep : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hb := hk (k * (p - 1)) (Nat.le_mul_of_pos_right _ hstep)
  refine ⟨tau ^ (k * (p - 1)) * n, ?_, ?_⟩
  · rw [reading_eq, map_mul, map_pow, map_natCast, Nat.mul_comm, pow_mul,
      ZMod.pow_card_sub_one_eq_one (tau_unit.map (reduce (readingEquiv f))).ne_zero]
    simp [n]
  · have he : 2 * E * (tau ^ (k * (p - 1)) * (n : Order) : Order).val =
        chordScale (k * (p - 1)) * n := by
      change 2 * E * Order.val (tau ^ (k * (p - 1)) * (n : Order)) = _
      rw [map_mul, map_pow, map_natCast, chordScale]
      change 2 * E * (tau.val ^ _ * (n : ℂ)) = _
      rw [tau_val]
      ring
    rw [he]
    exact ⟨norm_pos_iff.mpr (mul_ne_zero (chordScale_ne_zero _) (by exact_mod_cast hn.ne')), hb⟩

/-- One strict radius and one neighbourhood work for all residues simultaneously.
Each word acts by the stated translation throughout that neighbourhood. -/
theorem strict_words {r ρ : ℝ} (hρ : 0 < ρ) (hr : 2 * ρ < r - criticalRadius 5) :
    ∃ s < r, ∀ (f : Reading p) (b : ZMod p), ∃ (x : Order) (w : List Letter),
      f.val x = b ∧ 0 < ‖2 * E * x.val‖ ∧ ‖2 * E * x.val‖ < ρ ∧
        (∀ z, globalWord 5 w z = z + 2 * E * x.val) ∧
        ∀ y : ℂ, ‖y‖ ≤ ρ → WordValid 5 s w (-E + y) (-E + y) := by
  obtain ⟨s, hs, hw⟩ := cyclotomic_words hr
  refine ⟨s, hs, fun f b ↦ ?_⟩
  obtain ⟨x, hx, hn, hb⟩ := small_shift f b hρ
  obtain ⟨w, he, hv⟩ := hw x.val x.property hb.le
  exact ⟨x, w, hx, hn, hb, he, hv⟩

/-- The degree predicted by the rotation multiplier away from characteristic five. -/
def period (p : ℕ) : ℕ := if p % 5 = 1 then 1 else if p % 5 = 4 then 2 else 4

theorem order_eq_period (hne : p ≠ 5) : orderOf (p : ZMod 5) = period p := by
  have hn : (p : ZMod 5) ≠ 0 := fun hz ↦ hne
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp.out).mp
      ((ZMod.natCast_eq_zero_iff p 5).mp hz)).symm
  have he (x : ZMod 5) (hx : x ≠ 0) :
      orderOf x = if x.val = 1 then 1 else if x.val = 4 then 2 else 4 := by
    rw [orderOf_eq_iff (by split <;> first | decide | split <;> decide)]
    fin_cases x <;> first | exact (hx rfl).elim | decide +revert
  simpa only [ZMod.val_natCast, period] using he p hn

/-- In characteristic p each primitive fifth root returns at exactly the multiples
of this period under iteration of the field Frobenius. -/
theorem frobenius_return (hne : p ≠ 5) {K : Type*} [Field K] [CharP K p]
    {u : K} (hu : IsPrimitiveRoot u 5) (m : ℕ) :
    iterateFrobenius K p m u = u ↔ period p ∣ m := by
  rw [iterateFrobenius_def, ← order_eq_period hne, orderOf_dvd_iff_pow_eq_one,
    ← Nat.cast_pow, ← Nat.cast_one (R := ZMod 5), ZMod.natCast_eq_natCast_iff]
  have he : u ^ (p ^ m % 5) = u ^ (p ^ m) := by
    rw [hu.eq_orderOf, pow_mod_orderOf]
  rw [← he]
  change _ ↔ p ^ m % 5 = 1
  exact ⟨fun h ↦ hu.pow_inj (Nat.mod_lt _ (by decide)) (by decide : 1 < 5)
    (by rwa [pow_one]), fun h ↦ by rw [h, pow_one]⟩

end TDCSG.Five.PrimeModes

end

end
