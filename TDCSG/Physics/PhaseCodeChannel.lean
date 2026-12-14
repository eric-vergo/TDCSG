/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseCodeSpace

/-!
# Erasing the unit control

Decoders are arbitrary finite isometries followed by discarding their
environment. After perfect correction every branch amplitude is scalar
on the logical space, including each Fourier combination of branches.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.PhaseSector

namespace TDCSG.Physics.PhaseCode

variable {q K : ℕ} [NeZero q] {B : Type} [Fintype B]

/-- Rows of a decoding isometry, indexed by environment and logical output.
Completeness holds on the entire residue space. -/
structure Decoder (q K : ℕ) [NeZero q] (B : Type) [Fintype B] where
  row : B → Fin K → Register q
  complete : ∀ x y, ∑ e, ∑ k, ⟪x, row e k⟫_ℂ * ⟪row e k, y⟫_ℂ = ⟪x, y⟫_ℂ

variable {J : Fin K → Register q} {D : Decoder q K B}

/-- Environment amplitude for input column i and output k, before the common
division by the square root of the number of units. -/
def amp (J : Fin K → Register q) (D : Decoder q K B) (i k : Fin K) :
    EuclideanSpace ℂ ((ZMod q)ˣ × B) :=
  WithLp.toLp 2 fun t ↦ ⟪D.row t.2 k, rotate t.1 (J i)⟫_ℂ

/-- Output entry (k,l) on the logical matrix unit |i⟩⟨j|. The inner product
traces over both the erased unit and the discarded decoder environment. -/
def entry (J : Fin K → Register q) (D : Decoder q K B) (i j k l : Fin K) : ℂ :=
  ⟪amp J D j l, amp J D i k⟫_ℂ / q.totient

/-- Exact correction on all logical matrix units. -/
def Recovers (J : Fin K → Register q) (D : Decoder q K B) : Prop :=
  ∀ i j k l, entry J D i j k l = if i = k ∧ j = l then 1 else 0

/-- A single decoding channel sees just the residue register. -/
def Correctable (J : Fin K → Register q) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (D : Decoder q K B), Recovers J D

/-- Equality holds entrywise with an untouched reference of arbitrary index type. -/
theorem Recovers.reference (h : Recovers J D) {R : Type*}
    (ρ : Matrix (Fin K × R) (Fin K × R) ℂ) (k l : Fin K) (r s : R) :
    ∑ i, ∑ j, ρ (i, r) (j, s) * entry J D i j k l = ρ (k, r) (l, s) := by
  unfold Recovers at h
  simp [h, ite_and, mul_ite]

private theorem totient_ne (q : ℕ) [NeZero q] : (q.totient : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'

private theorem Recovers.gram (h : Recovers J D) (i j k l : Fin K) :
    ⟪amp J D j l, amp J D i k⟫_ℂ = if i = k ∧ j = l then (q.totient : ℂ) else 0 := by
  simpa [ite_mul] using (div_eq_iff (totient_ne q)).mp (h i j k l)

/-- No information about the input column remains in the joint environment. -/
theorem Recovers.scalar [NeZero K] (h : Recovers J D) (u : (ZMod q)ˣ)
    (e : B) (i k : Fin K) :
    ⟪D.row e k, rotate u (J i)⟫_ℂ =
      if i = k then amp J D 0 0 (u, e) else 0 := by
  have ha : amp J D i k = if i = k then amp J D 0 0 else 0 := by
    split_ifs with hi
    · subst k
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h.gram, h.gram, h.gram, h.gram]
      simp
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [h.gram]; simp [hi])
  simpa [amp, apply_ite (fun v : EuclideanSpace ℂ ((ZMod q)ˣ × B) ↦ v (u, e))]
    using congrArg (fun v ↦ v.ofLp (u, e)) ha

private def weightAmp [NeZero K] (J : Fin K → Register q) (D : Decoder q K B)
    (ψ : Label q) (e : B) : ℂ := ⟪D.row e 0, part ψ (J 0)⟫_ℂ

private theorem Recovers.part_scalar [NeZero K] (h : Recovers J D) (ψ : Label q)
    (e : B) (i k : Fin K) :
    ⟪D.row e k, part ψ (J i)⟫_ℂ =
      if i = k then weightAmp J D ψ e else 0 := by
  simp only [part_eq_sum, inner_smul_right, inner_sum, h.scalar]
  by_cases hi : i = k <;>
    simp [hi, weightAmp, part_eq_sum, inner_smul_right, inner_sum, amp]

/-- The necessary scalar Gram identities follow from actual channel recovery. -/
theorem Recovers.part_gram [NeZero K] (h : Recovers J D) (ψ : Label q) (i j : Fin K) :
    ⟪part ψ (J i), part ψ (J j)⟫_ℂ =
      if i = j then ⟪part ψ (J 0), part ψ (J 0)⟫_ℂ else 0 := by
  rw [← D.complete, ← D.complete (part ψ (J 0))]
  simp_rw [← inner_conj_symm (part _ _) (D.row _ _)]
  by_cases hi : i = j <;>
    simp [h.part_scalar, hi, mul_ite]

/-- Scalar branch amplitudes also suffice. Completeness fixes their normalization. -/
theorem recovers_of_scalar [NeZero K] (hJ : Orthonormal ℂ J)
    (c : (ZMod q)ˣ → B → ℂ)
    (hc : ∀ u e i k, ⟪D.row e k, rotate u (J i)⟫_ℂ = if i = k then c u e else 0) :
    Recovers J D := by
  have he (u : (ZMod q)ˣ) : ∑ e, c u e * conj (c u e) = 1 := by
    have h := D.complete (rotate u (J 0)) (rotate u (J 0))
    rw [rotate_inner, orthonormal_iff_ite.mp hJ] at h
    simp_rw [← inner_conj_symm (rotate _ _) (D.row _ _), hc] at h
    simpa [ite_mul, mul_ite, mul_comm] using h
  intro i j k l
  rw [entry, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, amp, WithLp.ofLp_toLp, hc]
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [hi, hj, he, ZMod.card_units_eq_totient]

/-- Fill unused input directions with separate environment labels and a fixed
logical output. Each specified family of K orthogonal rows shares a label. -/
theorem exists_decoder [NeZero K] {S : Type} [Finite S] (F : S × Fin K → Register q)
    (hF : Orthonormal ℂ F) :
    ∃ (B : Type) (_ : Fintype B) (D : Decoder q K B) (c : S → B → ℂ),
      ∀ s e i k, ⟪D.row e k, F (s, i)⟫_ℂ = if i = k then c s e else 0 := by
  classical
  let := Fintype.ofFinite S
  let T := Fin (Module.finrank ℂ (Register q) - Fintype.card (S × Fin K))
  let I := (S × Fin K) ⊕ T
  let f : (S × Fin K) ⊕ T → Register q := Sum.elim F (fun _ ↦ 0)
  have hc : Module.finrank ℂ (Register q) = Fintype.card I := by
    rw [Fintype.card_sum, Fintype.card_fin,
      Nat.add_sub_of_le hF.linearIndependent.fintype_card_le_finrank]
  have ho : Orthonormal ℂ ((Set.range Sum.inl).domRestrict f) := by
    let g : Set.range (Sum.inl : S × Fin K → I) → S × Fin K :=
      fun t ↦ t.property.choose
    have hg (t : Set.range (Sum.inl : S × Fin K → I)) : Sum.inl (g t) = t.val :=
      t.property.choose_spec
    have hi : Function.Injective g := fun x y h ↦
      Subtype.ext ((hg x).symm.trans ((congrArg Sum.inl h).trans (hg y)))
    convert hF.comp g hi using 1
    funext t
    change f t.val = F (g t)
    rw [← hg t]
    rfl
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hc ho
  have hb' (s : S × Fin K) : b (.inl s) = F s := hb _ (Set.mem_range_self s)
  let row : S ⊕ T → Fin K → Register q :=
    Sum.elim (fun s k ↦ b (.inl (s, k))) (fun t k ↦ if k = 0 then b (.inr t) else 0)
  have hrow (x y : Register q) : ∑ e, ∑ k, ⟪x, row e k⟫_ℂ * ⟪row e k, y⟫_ℂ = ⟪x, y⟫_ℂ := by
    simpa [I, Fintype.sum_sum_type, Fintype.sum_prod_type, row, apply_ite, ite_mul, mul_ite]
      using b.sum_inner_mul_inner x y
  refine ⟨S ⊕ T, inferInstance, ⟨row, hrow⟩, fun s e ↦ if e = .inl s then 1 else 0, ?_⟩
  intro s e i k
  rw [← hb']
  cases e <;> by_cases hi : i = k <;> by_cases hk : k = 0 <;>
    simp [I, row, hk, hi, orthonormal_iff_ite.mp b.orthonormal, Ne.symm, eq_comm]
  grind

end TDCSG.Physics.PhaseCode
