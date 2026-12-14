/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusTransport

/-!
# Independent signed sums in each extension

Group the projected columns by preimage of the reference under the
planar stabilizer. Opposite sign kills all short coordinates at once.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census

local instance : Fintype planar.group := Fintype.ofFinite _

variable {t k : ℕ} {z : Slots t} {B : Erasure} {x y : Slots k} {ψ : Frequency B}
variable {I : Type*} {J : I → Space (Slots k)}

def column (z : Slots t) (a : Space (Slots k)) (p : Planar) : Space (Slots k) :=
  component planar (fun d ↦ character z d.val) (lift p) a

private theorem column_at (a : Space (Slots k)) (p : Planar) (hy : Matches y z) :
    column z a p y = Fintype.card planar.group * act k (lift p) a y := by
  have he (d : planar.group) : conj (character z d) *
      (act k (lift p) a y * character y d) = act k (lift p) a y := by
    rw [hy d, mul_left_comm, Complex.conj_mul']
    simp
  simp [column, component, WithLp.ofLp_sum, act_append, act_diagonal, he]

private theorem column_zero (a : Space (Slots k)) (p : Planar) (hy : ¬Matches y z) :
    column z a p y = 0 := by
  by_contra he
  exact hy (component_support (D := planar) (χ := fun d ↦ character z d)
    (fun _ _ ↦ character_add _ _ _) (fun _ ↦ norm_character _ _) (lift p) a y he)

abbrev Sources (B : Erasure) (x : Slots k) (z : Slots t) :=
  (stabilizer B x).image (fun p ↦ source z (lift p))

def block (z : Slots t) (p : stabilizer B x) : Sources B x z :=
  ⟨_, mem_image.mpr ⟨p.val, p.property, rfl⟩⟩

theorem block_surjective (B : Erasure) (x : Slots k) (z : Slots t) :
    Function.Surjective (block (B := B) (x := x) z) := by
  intro s
  obtain ⟨p, hp, he⟩ := mem_image.mp s.property
  exact ⟨⟨p, hp⟩, Subtype.ext he⟩

/-- Sum in one block, with a common normalization at the output. -/
def signed (a : Space (Slots k)) (s : Sources B x z) : Space (Slots k) :=
  ∑ p : stabilizer B x, if block z p = s then
    weight z (lift p.val) • column z a p.val else 0

theorem signed_zero (a : Space (Slots k)) (s : Sources B x z) (hy : ¬Matches y z) :
    signed a s y = 0 := by
  simp only [signed, WithLp.ofLp_sum, Finset.sum_apply]
  exact sum_eq_zero fun p _ ↦ by split <;> simp [column_zero _ _ hy]

private theorem signed_at (a : Space (Slots k)) (s : Sources B x z) (hy : Matches y z) :
    signed a s y = Fintype.card planar.group * ∑ p : stabilizer B x,
      if block z p = s then weight z (lift p.val) * act k (lift p.val) a y else 0 := by
  simp only [signed, WithLp.ofLp_sum, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  split <;> simp [column_at _ _ hy, mul_left_comm]

theorem Marker.signed_move (hz : Marker B x ψ z) (a : Space (Slots k)) (s : Sources B x z)
    (w : Word) (hw : perm w ∘ z = z) (hy : Matches y z) :
    signed a s (perm w ∘ y) = (weight z w * gain w y) * signed a s y := by
  let e : Equiv.Perm (stabilizer B x) := Equiv.ofBijective
    (fun p ↦ ⟨Nine.transport w p.val, hz.transport_mem w hw _ p.property⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h ↦
      Subtype.ext ((Nine.transport w).injective (congrArg Subtype.val h)))
  rw [signed_at _ _ (hy.move w hw), signed_at _ _ hy, ← Equiv.sum_comp e,
    mul_left_comm (weight z w * gain w y)]
  apply congrArg ((Fintype.card planar.group : ℂ) * ·)
  rw [mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have he : block z (e p) = block z p := Subtype.ext (transport_source w hw _)
  rw [he]
  split
  · exact transport_value w hw _ hy a
  · rw [mul_zero]

theorem Marker.signed_short (hz : Marker B x ψ z) (a : Space (Slots k)) (s : Sources B x z)
    (hy : y ∈ sector B x ψ) (hf : ¬Free y) : signed a s y = 0 := by
  obtain ⟨w, hs, hw, he, hg, hg'⟩ := hz.cancel hy hf
  have h := hz.signed_move a s w hw ((hz.mem _).mp hy)
  have ht : weight z w * gain w y = -1 := by simp [weight, hs, source_fixed _ hw, hg, hg']
  rw [he, ht, neg_one_mul] at h
  have heq : (2 : ℂ) * signed a s y = 0 := by rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
  exact (mul_eq_zero.mp heq).resolve_left (by norm_num)

theorem Marker.independent [Finite I] (hz : Marker B x ψ z) (h : Readout B J)
    (hp : Pure B J x) :
    LinearIndependent ℂ (fun r : Sources B x z × I ↦ signed (J r.2) r.1) := by
  classical
  let := Fintype.ofFinite I
  have he (p : stabilizer B x) : Extends B planar x (lift p.val)
      (fun d ↦ character z d.val) := by
    intro d hd
    exact ((mem_filter.mp p.property).2 ⟨_, hd⟩).trans (hz.restrict ⟨_, hd⟩).symm
  have hi : LinearIndependent ℂ (fun r : (stabilizer B x) × I ↦ column z (J r.2) r.1.val) :=
    component_independent (D := planar) (χ := fun d ↦ character z d.val) h hp
      (fun _ ↦ norm_character _ _) (fun p : stabilizer B x ↦ lift p.val)
      (lift_injective.comp Subtype.val_injective) he
  rw [Fintype.linearIndependent_iff]
  intro f hf
  let g (r : (stabilizer B x) × I) := f (block z r.1, r.2) * weight z (lift r.1.val)
  have hg : ∑ r : (stabilizer B x) × I, g r • column z (J r.2) r.1.val = 0 := by
    rw [← hf, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [signed, Finset.smul_sum]
    conv_rhs => arg 2; ext s; rw [sum_comm]
    conv_rhs => rw [sum_comm]
    conv_rhs => arg 2; ext p; rw [sum_comm]
    simp [g, smul_ite, mul_smul]
  rintro ⟨s, i⟩
  obtain ⟨p, hp⟩ := block_surjective B x z s
  have hh := Fintype.linearIndependent_iff.mp hi g hg (p, i)
  simpa [g, hp, weight_ne] using hh

end TDCSG.Physics.ActionReadout.Square.Census
