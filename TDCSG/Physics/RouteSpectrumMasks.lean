/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumBasic

/-! # Exact tests on full spin fibres of a strict hinge -/

@[expose] public section

namespace TDCSG.Physics.RouteSpectrum

open SpinMask HingeSpin LiftSpan
open scoped symmDiff

variable {ι J : Type*} [Fintype ι] {N M : ℕ} {R : ℝ}

noncomputable section

/-- The linear functional associated to a coloring of the sites. -/
def reading (c : ι → ZMod 2) : Module.Dual (ZMod 2) (ι → ZMod 2) :=
  ∑ i, c i • LinearMap.proj i

theorem reading_apply (c x : ι → ZMod 2) :
    reading c x = ∑ i, x i * c i := by
  simp [reading, LinearMap.sum_apply, mul_comm]

/-- The allowed input mask space, with the total parity check at two even orders. -/
def eligible (N M : ℕ) (ι : Type*) [Fintype ι] : Submodule (ZMod 2) (ι → ZMod 2) :=
  if Odd N ∨ Odd M then ⊤ else LinearMap.ker (reading 1)

theorem mem_eligible (x : ι → ZMod 2) :
    x ∈ eligible N M ι ↔ Odd N ∨ Odd M ∨ ∑ i, x i = 0 := by
  unfold eligible
  split_ifs <;> simp_all [LinearMap.mem_ker, reading_apply, ← or_assoc]

variable [DecidableEq ι]

/-- Encode an input sign change as a vector over the binary field. -/
def bits (S : Finset ι) (i : ι) : ZMod 2 := if i ∈ S then 1 else 0

omit [Fintype ι] in
theorem bits_surjective [Finite ι] : Function.Surjective (bits (ι := ι)) := by
  let := Fintype.ofFinite ι
  intro x
  refine ⟨Finset.univ.filter (fun i ↦ x i = 1), ?_⟩
  funext i
  simp only [bits, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (by decide +kernel : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a) _

theorem reading_bits (c : ι → ZMod 2) (S : Finset ι) :
    reading c (bits S) = ∑ i ∈ S, c i := by
  simp [reading_apply, bits]

theorem bits_mem_eligible (S : Finset ι) :
    bits S ∈ eligible N M ι ↔ Odd N ∨ Odd M ∨ Even S.card := by
  have h := reading_bits 1 S
  simp only [reading_apply, Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [mem_eligible, h, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

omit [Fintype ι] in
private theorem bits_symmDiff (S T : Finset ι) : bits (S ∆ T) = bits S - bits T := by
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [bits, Finset.mem_symmDiff, hs, ht]

variable (P : Register ι N M R) {r w : Word}

/-- Translate the active-set test to a common spin reference. The offset must be
measured on the input fibres, before the reference word acts. -/
theorem accepts_iff {T : Finset ι} (h : P.relativeSign r w T) (S : Finset ι) :
    (∃ u, Edited N M u r ∧ P.relativeSign u w S) ↔
      ∀ c, Compatible (columns N M R P.site r) c → reading c (bits S) = reading c (bits T) := by
  have ht (u : Word) : P.relativeSign u w S ↔ P.relativeSign u r (S ∆ T) := by
    unfold Register.relativeSign
    apply forall_congr'
    intro i
    apply forall_congr'
    intro v
    rw [h]
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [Finset.mem_symmDiff, hs, ht]
  simp_rw [ht, coloring_iff, ← reading_bits, bits_symmDiff, map_sub, sub_eq_zero]

/-- Every possible spin lift over the positional target of `w` is reached by
editing one of the specified words. -/
def Covers (w : Word) (r : J → Word) (A : Finset J) : Prop :=
  ∀ S, Odd N ∨ Odd M ∨ Even S.card →
    ∃ j ∈ A, ∃ u, Edited N M u (r j) ∧ P.relativeSign u w S

/-- All remaining constraints come from compatible colorings, even when different
routes have different codimensions. The certificate lives on the eligible masks. -/
theorem covers_iff {r : J → Word} {T : J → Finset ι}
    (h : ∀ j, P.relativeSign (r j) w (T j)) (A : Finset J) :
    Covers P w r A ↔
      ∀ c : A → ι → ZMod 2, (∀ j : A, Compatible (columns N M R P.site (r j)) (c j)) →
        ∃ B : Finset A, ∑ j ∈ B, (reading (c j)).domRestrict (eligible N M ι) = 0 ∧
          ∑ j ∈ B, (reading (c j) (bits (T j)) + 1) = 1 := by
  rw [← cover_all_iff (fun j c ↦ Compatible (columns N M R P.site (r j)) c)
    (fun _ c ↦ (reading c).domRestrict (eligible N M ι))
    (fun j c ↦ reading c (bits (T j))) A]
  unfold Covers
  simp_rw [fun j ↦ accepts_iff P (h j)]
  constructor
  · rintro H ⟨x, hx⟩
    obtain ⟨S, rfl⟩ := bits_surjective x
    exact H S ((bits_mem_eligible _).mp hx)
  exact fun H S hS ↦ H ⟨bits S, (bits_mem_eligible _).mpr hS⟩

/-- Minimum number of shortest signed-block routes needed for all spin lifts.
The first condition proves the block cost against every signed word. -/
def Minimum (w : Word) (d k : ℕ) : Prop :=
  let target := fun u : Word ↦ ∀ i, (eval N M R u).1 (P.site i) = (eval N M R w).1 (P.site i)
  (∀ u, target u → d ≤ u.length) ∧
    IsLeast {n | ∃ r : Fin n → Word, (∀ j, target (r j) ∧ (r j).length = d) ∧
      Covers P w r .univ} k

end
end TDCSG.Physics.RouteSpectrum
end
