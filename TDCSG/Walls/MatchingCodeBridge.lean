/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MatchingCodeObstruction

/-!
# From collective monomials to the five-slot obstruction

Only triple permutations and diagonal characters separating different multisets
are needed. The proof filters one competing triple at a time.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace TDCSG.MatchingCode.Five

abbrev TripleWord (α : Type*) := Color → α
abbrev Action (α : Type*) := Equiv.Perm α → (α → ℂ) → Prop

variable {α : Type*}

/-- Triple characters multiply the phases of their letters. -/
def gain (φ : α → ℂ) (x : TripleWord α) : ℂ := ∏ i, φ (x i)

/-- Conditions on the available collective relative operators. -/
structure Rich (G : Action α) : Prop where
  identity : G (Equiv.refl α) (fun _ ↦ 1)
  nonzero : ∀ π φ, G π φ → ∀ a, φ a ≠ 0
  permute : ∀ f : TripleWord α, Function.Injective f → ∀ ρ : Equiv.Perm Color,
    ∃ π φ, G π φ ∧ ∀ i, π (f i) = f (ρ i)
  separate : ∀ f g : TripleWord α, (¬ ∃ r : Row, g = f ∘ read r) →
    ∃ ψ : α → ℂ, gain ψ f ≠ gain ψ g ∧ ∀ π φ, G π φ → G π (fun a ↦ φ a * ψ a)

variable [Fintype α] {G : Action α} {V : Code α}

/-- Necessary same-erased-letter tests against relative monomial operators.
Here π acts on the ket. -/
def CollectiveKL (G : Action α) (V : Code α) : Prop :=
  ∀ σ a b π φ, G π φ → ScalarForm (fun i j ↦ ∑ x : TripleWord α,
    gain φ x * (conj (test V σ a b (π (x 0)) (π (x 1)) (π (x 2)) i) *
      test V σ a b (x 0) (x 1) (x 2) j))

private theorem filtered (h : Rich G) (f : TripleWord α) (π : Equiv.Perm α)
    (A : TripleWord α → Bool → Bool → ℂ)
    (hA : ∀ φ, G π φ → ScalarForm (fun i j ↦ ∑ x, gain φ x * A x i j))
    (s : Finset (TripleWord α)) :
    ∃ W : TripleWord α → ℂ, W f ≠ 0 ∧ (∀ r : Row, W (f ∘ read r) = W f) ∧
      (∀ g ∈ s, (¬ ∃ r : Row, g = f ∘ read r) → W g = 0) ∧
      ∀ φ, G π φ → ScalarForm (fun i j ↦ ∑ x, W x * gain φ x * A x i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 1, one_ne_zero, fun _ ↦ rfl, by simp, by simpa only [one_mul] using hA⟩
  | @insert g s _ ih =>
    obtain ⟨W, hw, he, hz, hc⟩ := ih
    by_cases hg : ∃ r : Row, g = f ∘ read r
    · refine ⟨W, hw, he, ?_, hc⟩
      intro x hx hn
      rcases mem_insert.mp hx with rfl | hx
      · exact (hn hg).elim
      exact hz _ hx hn
    obtain ⟨ψ, hψ, hmul⟩ := h.separate _ _ hg
    refine ⟨fun x ↦ W x * (gain ψ x - gain ψ g), mul_ne_zero hw (sub_ne_zero.mpr hψ),
      ?_, ?_, ?_⟩
    · intro r
      have hr : gain ψ (f ∘ read r) = gain ψ f :=
        Fintype.prod_equiv (Equiv.ofBijective _ (read_bijective r)) _ _ (fun _ ↦ rfl)
      simp only [he, hr]
    · intro x hx hn
      rcases mem_insert.mp hx with rfl | hx
      · simp
      simp only [hz x hx hn, zero_mul]
    · intro φ hφ
      have H (i j : Bool) :
          (∑ x, W x * (gain ψ x - gain ψ g) * gain φ x * A x i j) =
          (∑ x, W x * gain (fun a ↦ φ a * ψ a) x * A x i j) -
          gain ψ g * ∑ x, W x * gain φ x * A x i j := by
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        simp only [gain, prod_mul_distrib]
        ring
      obtain ⟨hd, ho⟩ := hc φ hφ
      obtain ⟨hd', ho'⟩ := hc _ (hmul π φ hφ)
      unfold ScalarForm
      simp only [H, hd, hd', ho, ho', mul_zero, sub_zero, and_self]

private theorem projected (h : Rich G) (f : TripleWord α) (π : Equiv.Perm α)
    (φ : α → ℂ) (hπ : G π φ) (A : TripleWord α → Bool → Bool → ℂ)
    (hA : ∀ ψ, G π ψ → ScalarForm (fun i j ↦ ∑ x, gain ψ x * A x i j))
    {ι : Type*} [Fintype ι] (u : ι → TripleWord α) (hu : Function.Injective u)
    (hr : ∀ x, x ∈ Set.range u ↔ ∃ r : Row, x = f ∘ read r) :
    ScalarForm (fun i j ↦ ∑ k, A (u k) i j) := by
  obtain ⟨W, hw, he, hz, hc⟩ := filtered h f π A hA univ
  have hn := mul_ne_zero hw (show gain φ f ≠ 0 from
    prod_ne_zero_iff.mpr fun i _ ↦ h.nonzero _ _ hπ _)
  have H (i j) :
      W f * gain φ f * ∑ k, A (u k) i j = ∑ x, W x * gain φ x * A x i j := by
    rw [mul_sum]
    refine Fintype.sum_of_injective u hu _ _ ?_ ?_
    · intro x hx
      rw [hz x (mem_univ _) (mt (hr x).mpr hx), zero_mul, zero_mul]
    · intro k
      obtain ⟨r, hr'⟩ := (hr (u k)).mp ⟨k, rfl⟩
      have hφ : gain φ (f ∘ read r) = gain φ f :=
        Fintype.prod_equiv (Equiv.ofBijective _ (read_bijective r)) _ _ (fun _ ↦ rfl)
      rw [hr', he, hφ]
  obtain ⟨hd, ho⟩ := hc φ hπ
  exact ⟨mul_left_cancel₀ hn ((H _ _).trans (hd.trans (H _ _).symm)),
    (mul_eq_zero.mp ((H _ _).trans ho)).resolve_left hn⟩

theorem Rich.tests (h : Rich G) (hv : CollectiveKL G V) : Tests V := by
  constructor
  · intro σ a b c
    let f : TripleWord α := fun _ ↦ c
    have he := projected h f _ _ h.identity
      (fun x i j ↦ gram (test V σ a b (x 0) (x 1) (x 2)) i j)
      (hv σ a b _) (fun _ : Unit ↦ f) (Function.injective_of_subsingleton _) (by
        intro x
        constructor
        · rintro ⟨_, rfl⟩
          exact ⟨(false, 0), rfl⟩
        · rintro ⟨_, rfl⟩
          exact ⟨(), rfl⟩)
    simpa [f] using he
  · intro σ a b c d e h₁ h₂ h₃ ρ
    let f : TripleWord α := ![c, d, e]
    have hf : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f, h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm]
    obtain ⟨π, φ, hπ, hρ⟩ := h.permute f hf ρ.symm
    have hi : Function.Injective (fun r ↦ (f ∘ ρ) ∘ read r) := by
      intro r s he
      exact read_ext _ _ fun i ↦ ρ.injective (hf (congrFun he i))
    have he := projected h (f ∘ ρ) π φ hπ
      (fun x i j ↦ conj (test V σ a b (π (x 0)) (π (x 1)) (π (x 2)) i) *
        test V σ a b (x 0) (x 1) (x 2) j)
      (hv σ a b π) _ hi (by intro x; simp [Set.mem_range, eq_comm])
    simp only [Function.comp_apply, hρ, Equiv.symm_apply_apply] at he
    exact he

/-- Under separating collective monomials, even the same-erased-letter tests
force both columns of every purported five-register qubit to vanish. -/
theorem Rich.zero (h : Rich G) (hv : CollectiveKL G V) (x : Fin 5 → α) : V x = 0 :=
  obstruction α V (h.tests hv) x

end TDCSG.MatchingCode.Five
