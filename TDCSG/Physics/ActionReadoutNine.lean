/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutSign

/-!
# Six independent signed sums per logical dimension

The remaining finite input for the converse is a cover of the distinguished
sector by short strings and 315 orbits. No decoder or choice of amplitudes
enters this input.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Smoothing.SquareLift

namespace TDCSG.Physics.ActionReadout.Square.Nine

local instance : Fintype planar.group := Fintype.ofFinite _

/-- Project the output of p to the distinguished diagonal sector. -/
private def column (a : Space X) (p : Planar) : Space X :=
  component planar (fun d ↦ character origin d.val) (lift p) a

private theorem column_at (a : Space X) (p : Planar) {y : X} (hy : Occupied y) :
    column a p y = Fintype.card planar.group * act 9 (lift p) a y := by
  have he (d : planar.group) : conj (character origin d) *
      (act 9 (lift p) a y * character y d) = act 9 (lift p) a y := by
    rw [hy d, mul_left_comm, Complex.conj_mul']
    simp
  simp [column, component, WithLp.ofLp_sum, act_append, act_diagonal, he]

private theorem column_zero (a : Space X) (p : Planar) {y : X} (hy : ¬Occupied y) :
    column a p y = 0 := by
  by_contra he
  exact hy (component_support (D := planar) (χ := fun d ↦ character origin d)
    (fun d e ↦ character_add _ _ _) (fun _ ↦ norm_character _ _) (lift p) a y he)

private def signed (a : Space X) (s : Site) : Space X :=
  ∑ p : Planar, if source (lift p) = s then weight (lift p) • column a p else 0

private theorem signed_at (a : Space X) (s : Site) {y : X} (hy : Occupied y) :
    signed a s y = Fintype.card planar.group *
      ∑ p : Planar, if source (lift p) = s then weight (lift p) * act 9 (lift p) a y else 0 := by
  simp only [signed, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split <;> simp [column_at _ _ hy, mul_left_comm]

private theorem sum_transport (e : Equiv.Perm Planar) (f g : Planar → ℂ) (c d : ℂ)
    (hf : ∀ p, f (e p) = c * g p) :
    d * ∑ p, f p = c * (d * ∑ p, g p) := by
  rw [← Equiv.sum_comp e, mul_left_comm c d]
  apply congrArg (d * ·)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hf p

private theorem signed_move (a : Space X) (s : Site) (w : Word) (hw : perm w 0 = 0)
    {y : X} (hy : Occupied y) :
    signed a s (perm w ∘ y) = (weight w * gain w y) * signed a s y := by
  rw [signed_at _ _ (occupied_move hy w hw), signed_at _ _ hy]
  refine sum_transport (transport w) _ _ _ _ (fun p ↦ ?_)
  rw [transport_source _ hw, transport_value w hw p hy, mul_ite, mul_zero]

private theorem signed_short (a : Space X) (s : Site) {y : X} (hy : Occupied y)
    (t : Site) (ht : t ≠ 0) (hs : ∀ i, y i = 0 ∨ y i = t) : signed a s y = 0 := by
  obtain ⟨w, hw, he, hz⟩ := cancel_short t ht y hs
  have h := signed_move a s w hw hy
  rw [he, hz, neg_one_mul] at h
  have heq : (2 : ℂ) * signed a s y = 0 := by rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
  exact (mul_eq_zero.mp heq).resolve_left (by norm_num)

private theorem signed_zero (a : Space X) (s : Site) {y : X} (hy : ¬Occupied y) :
    signed a s y = 0 := by
  simp only [signed, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun p _ ↦ by split <;> simp [column_zero _ _ hy]

variable {I : Type*} {J : I → Space X}

private theorem independent [Finite I] (h : Readout projective J) :
    LinearIndependent ℂ (fun z : Site × I ↦ signed (J z.2) z.1) := by
  let := Fintype.ofFinite I
  have he (p : Planar) : Extends projective planar origin (lift p)
      (fun d ↦ character origin d) := by
    intro d hd
    exact Finset.prod_congr rfl fun i _ ↦ congrArg root (hd.2 _ _)
  have hi : LinearIndependent ℂ (fun z : Planar × I ↦ column (J z.2) z.1) :=
    component_independent h (pure_projective J origin)
      (fun _ ↦ norm_character _ _) lift lift_injective he
  rw [Fintype.linearIndependent_iff]
  intro f hf
  let g (z : Planar × I) := f (source (lift z.1), z.2) * weight (lift z.1)
  have hg : ∑ z : Planar × I, g z • column (J z.2) z.1 = 0 := by
    rw [← hf, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [signed, Finset.smul_sum]
    conv_rhs => arg 2; ext s; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext p; rw [Finset.sum_comm]
    simp [g, smul_ite, mul_smul]
  rintro ⟨s, i⟩
  obtain ⟨p, hp⟩ := source_surjective s
  have hz := Fintype.linearIndependent_iff.mp hi g hg (p, i)
  simpa [g, hp, weight_ne] using hz

/-- A purely combinatorial covering condition. Every long string in the
distinguished sector is a planar image of a listed representative. -/
def Covers (T : Finset X) : Prop := ∀ y : X, Occupied y →
  (∃ t : Site, t ≠ 0 ∧ ∀ i, y i = 0 ∨ y i = t) ∨
  ∃ z ∈ T, Occupied z ∧ ∃ w : Word, perm w 0 = 0 ∧ perm w ∘ z = y

/-- The short strings add no dimensions to this bound, no matter how many
of them occur in the sector. -/
theorem signed_bound [Fintype I] (h : Readout projective J) {T : Finset X} (ht : Covers T) :
    6 * Fintype.card I ≤ T.card := by
  suffices Fintype.card (Site × I) ≤ Fintype.card T by simpa [Site]
  apply coordinate_bound _ (independent h) (fun z : T ↦ z.val)
  intro y
  by_cases hy : Occupied y
  · rcases ht y hy with ⟨t, hne, hs⟩ | ⟨z, hz, ho, w, hw, rfl⟩
    · exact Or.inl fun _ ↦ signed_short _ _ hy t hne hs
    · exact Or.inr ⟨⟨z, hz⟩, _, fun _ ↦ signed_move _ _ w hw ho⟩
  · exact Or.inl fun _ ↦ signed_zero _ _ hy

/-- Sharp nine-slot converse given the orbit count in the distinguished sector. -/
theorem nine_upper [Fintype I] (h : Readout projective J)
    (hc : ∃ T : Finset X, Covers T ∧ T.card ≤ 315) : Fintype.card I ≤ 52 := by
  obtain ⟨T, ht, hT⟩ := hc
  have := signed_bound h ht
  omega

end TDCSG.Physics.ActionReadout.Square.Nine
