/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Phase
public import TDCSG.Continuation.Holonomy
public import TDCSG.Continuation.AnalyticHull
public import TDCSG.Continuation.GermRadius

/-!
# Taylor transport of binary and phase labels
-/

@[expose] public section

open TDCSG.Continuation TDCSG.Supercritical TDCSG.Family
open scoped Real

namespace TDCSG.Tensor

noncomputable section

variable {x y : ℂ} {r : ℝ}

/-- A single Taylor term with its specified centre. -/
def termGerm (x c : ℂ) (n : ℕ) : HolGerm x :=
  HolGerm.of (show AnalyticAt ℂ (fun z ↦ (z - x) ^ n * c) x from
    ((analyticAt_id.sub analyticAt_const).pow n).mul analyticAt_const)

theorem coeff_termGerm (x c : ℂ) (n j : ℕ) :
    (termGerm x c n).coeff j = if j = n then c else 0 := by
  unfold termGerm
  refine congrFun (HolGerm.coeff_eq _ (c := fun i ↦ if i = n then c else 0) ?_) j
  apply Filter.Eventually.of_forall
  intro z
  convert hasSum_single (α := ℂ) n _ using 1
  · simp
  · intro i hi
    simp [hi]

/-- The two bits select the constant and the fifth degree monomial. -/
def bitGerm (x : ℂ) (b : Bool) := termGerm x 1 (if b then 5 else 0)

theorem bitGerm_injective (x : ℂ) : Function.Injective (bitGerm x) := by
  intro a b h
  have he := congrArg (fun p : HolGerm x ↦ p.coeff 0) h
  clear h
  cases a <;> cases b <;> simp_all [bitGerm, coeff_termGerm]

theorem transport_bitGerm (m : Motion 5 r x y) (b : Bool) :
    m.transport (bitGerm x b) = bitGerm y b := by
  apply HolGerm.coeff_injective
  funext i
  rw [coeff_transport, bitGerm, bitGerm, coeff_termGerm, coeff_termGerm]
  by_cases hi : i = (if b then 5 else 0)
  · subst i
    cases b <;> simp [inv_pow, m.slope_pow (by decide)]
  · simp [hi]

/-- Even for a closed or analytically extended arrow, the global affine word gives the
same bit transport. Only its realization at a possibly larger radius is used. -/
theorem represented_bitGerm {g : ℂ → ℂ} (h : Active 5 r g x ∨ Hull 5 r g x) :
    ∃ s, ∃ m : Motion 5 s x (g x), m.act = g ∧
      ∀ b, m.transport (bitGerm x b) = bitGerm (g x) b := by
  have hw : ∃ w, globalWord 5 w = g := by
    rcases h with ⟨w,hg,_⟩ | hh
    · exact ⟨w,hg⟩
    · exact hh.word
  obtain ⟨w,rfl⟩ := hw
  have ha : Active 5 (wordCost 5 w x) (globalWord 5 w) x :=
    ⟨w,rfl,(wordCost_le_iff (wordCost_nonneg 5 w x)).mp le_rfl⟩
  obtain ⟨m,hm⟩ := (strict_active_iff_motion (by decide : 5 ≠ 0)).mp
    ⟨_, lt_add_one _, ha⟩
  exact ⟨_,m,hm,transport_bitGerm m⟩

/-- The positive primitive fifth root raised to the residue label. -/
def phase (a : ZMod 5) : ℂ := Complex.exp (2 * π * Complex.I / 5) ^ a.val

private theorem primitive : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / 5)) 5 := by
  simpa using Complex.isPrimitiveRoot_exp 5 (by decide)

theorem phase_injective : Function.Injective phase := by
  intro a b h
  exact ZMod.val_injective _ (primitive.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

theorem phase_add (a b : ZMod 5) : phase (a + b) = phase a * phase b := by
  simp only [phase, ZMod.val_add, ← pow_eq_pow_mod _ primitive.pow_eq_one, pow_add]

theorem exists_phase (m : Motion 5 r x y) : ∃ k, phase k = m.slope := by
  obtain ⟨i,hi,h⟩ := primitive.eq_pow_of_pow_eq_one (m.slope_pow (by decide))
  exact ⟨i, by simpa only [phase, ZMod.val_natCast, Nat.mod_eq_of_lt hi] using h⟩

/-- The sign comes from precomposition with the inverse motion. -/
theorem transport_phase_iff (m : Motion 5 r x y) {k : ZMod 5} (hk : phase k = m.slope)
    (a b : ZMod 5) :
    m.transport (termGerm x (phase a) 1) = termGerm y (phase b) 1 ↔ b + k = a := by
  have he : phase a * m.slope⁻¹ = phase b ↔ b + k = a := by
    rw [mul_inv_eq_iff_eq_mul₀ (m.slope_ne_zero (by decide)), ← hk, ← phase_add,
      phase_injective.eq_iff, eq_comm]
  constructor
  · intro h
    apply he.mp
    simpa only [coeff_transport, coeff_termGerm, ite_true, pow_one] using
      congrArg (fun p : HolGerm y ↦ p.coeff 1) h
  · intro h
    apply HolGerm.coeff_injective
    funext j
    rw [coeff_transport, coeff_termGerm, coeff_termGerm]
    by_cases hj : j = 1
    · simpa [hj] using he.mpr h
    · simp [hj]

variable {F : Type*} {z : F → ℂ} (M : ∀ i j, Set (Motion 5 r (z i) (z j)))

/-- Read all selected slopes in the same cyclic coordinate. -/
def gains (i j : F) (k : ZMod 5) : Prop := ∃ m ∈ M i j, phase k = m.slope

theorem solves_gains_iff (a : F → ZMod 5) :
    Solves (gains M) a ↔ ∀ i j, ∀ m ∈ M i j,
      m.transport (termGerm (z i) (phase (a i)) 1) = termGerm (z j) (phase (a j)) 1 := by
  constructor
  · intro h i j m hm
    obtain ⟨k,hk⟩ := exists_phase m
    exact (transport_phase_iff m hk _ _).mpr (h i j k ⟨m,hm,hk⟩)
  · rintro h i j k ⟨m,hm,hk⟩
    exact (transport_phase_iff m hk _ _).mp (h i j m hm)

theorem phaseTensor_zero_of_primitive {i : F} {m : Motion 5 r (z i) (z i)}
    (hm : m ∈ M i i) (h : IsPrimitiveRoot m.slope 5) : phaseTensor (gains M) = 0 := by
  obtain ⟨k,hk⟩ := exists_phase m
  apply phaseTensor_zero_of_loop (gains M) (i := i) (k := k) ⟨m,hm,hk⟩
  rintro rfl
  exact h.ne_one (by decide) (by simpa [phase] using hk.symm)

/-- View the corner loop at a marked point identified with the upper corner. -/
def cornerLoop (hr : √5 - 1 < r) (h : x = necklacePoint 5) : Motion 5 r x x :=
  h.symm ▸ fiveLoop hr

theorem cornerLoop_primitive (hr : √5 - 1 < r) (h : x = necklacePoint 5) :
    IsPrimitiveRoot (cornerLoop hr h).slope 5 := by
  subst x
  exact fiveLoop_primitive hr

theorem fiveLoop_zero (hr : √5 - 1 < r) {i : F} (h : z i = necklacePoint 5)
    (hm : cornerLoop hr h ∈ M i i) : phaseTensor (gains M) = 0 :=
  phaseTensor_zero_of_primitive M hm (cornerLoop_primitive hr h)

end

end TDCSG.Tensor
