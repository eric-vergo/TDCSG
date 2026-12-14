/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Localization.Module

/-!
# Prime logarithms and finite roofs

A rational vector space of times can contain nonzero multiples of prime logarithms
for at most its dimension many distinct primes. For closed paths with edge times
the relevant bound is the dimension of the rational cycle space.
-/

@[expose] public section

noncomputable section

open Module Real

namespace TDCSG.Physics.Spectral

private theorem prime_product (s : Finset Nat.Primes) (a : Nat.Primes → ℕ) :
    exp (∑ p ∈ s, (a p : ℝ) * log (p : ℕ)) = ↑(∏ p ∈ s, (p : ℕ) ^ a p) := by
  rw [exp_sum, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [exp_nat_mul, exp_log (by exact_mod_cast p.property.pos), Nat.cast_pow]

private theorem prime_exponent (s : Finset Nat.Primes) (a : Nat.Primes → ℕ)
    {p : Nat.Primes} (hp : p ∈ s) :
    (∏ q ∈ s, (q : ℕ) ^ a q).factorization p = a p := by
  rw [Nat.factorization_prod_apply (fun q _ ↦ pow_ne_zero _ q.property.ne_zero),
    Finset.sum_eq_single_of_mem p hp]
  · exact Nat.factorization_pow_self p.property
  · intro q _ h
    rw [q.property.factorization_pow, Finsupp.single_eq_of_ne (mt Subtype.ext (Ne.symm h))]

/-- Clear denominators, split the integer relation by sign, and compare prime exponents. -/
theorem linearIndependent_log_primes :
    LinearIndependent ℚ (fun p : Nat.Primes ↦ log (p : ℕ)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s a ha p hp
  have h : (∑ q ∈ s, ((a q).toNat : ℝ) * log (q : ℕ)) =
      ∑ q ∈ s, ((-a q).toNat : ℝ) * log (q : ℕ) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← ha]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← sub_mul, zsmul_eq_mul]
    congr 1
    exact_mod_cast (show ((a q).toNat : ℤ) - (-a q).toNat = a q by omega)
  have he := congrArg exp h
  rw [prime_product s (fun q ↦ (a q).toNat), prime_product s (fun q ↦ (-a q).toNat),
    Nat.cast_inj] at he
  have hf := congrArg (fun n : ℕ ↦ n.factorization p) he
  rw [prime_exponent s _ hp, prime_exponent s _ hp] at hf
  omega

variable {ι : Type*} [Fintype ι] {p : ι → ℕ}

/-- The multipliers may vary in sign and size. The primes must be distinct. -/
theorem prime_card_le_finrank (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (S : Submodule ℚ ℝ) [Module.Finite ℚ S]
    (h : ∀ i, ∃ k : ℤ, k ≠ 0 ∧ (k : ℝ) * log (p i) ∈ S) :
    Fintype.card ι ≤ finrank ℚ S := by
  have hm (i : ι) : log (p i) ∈ S := by
    obtain ⟨k, hk, he⟩ := h i
    apply (S.smul_mem_iff (show (k : ℚ) ≠ 0 by exact_mod_cast hk)).mp
    rwa [Rat.smul_def, Rat.cast_intCast]
  let v : ι → S := fun i ↦ ⟨log (p i), hm i⟩
  have hv : LinearIndependent ℚ v :=
    .of_comp S.subtype (linearIndependent_log_primes.comp (fun i ↦ ⟨p i, hp i⟩)
      (fun _ _ he ↦ hi (congrArg Subtype.val he)))
  exact hv.fintype_card_le_finrank

variable {E V : Type*} [Fintype E]

/-- Arbitrary real times, including repeated or rationally dependent entries. -/
theorem prime_card_le_menu (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (t : E → ℝ)
    (h : ∀ i, ∃ k : ℤ, k ≠ 0 ∧ (k : ℝ) * log (p i) ∈ Submodule.span ℚ (Set.range t)) :
    Fintype.card ι ≤ Fintype.card E := by
  have := Module.Finite.span_of_finite ℚ (Set.finite_range t)
  exact (prime_card_le_finrank hp hi _ h).trans (finrank_range_le_card t)

variable [Fintype V]

/-- A directed edge contributes one arrival and one departure. -/
def incidence (src dst : E → V) : (E → ℚ) →ₗ[ℚ] (V → ℚ) :=
  (Pi.basisFun ℚ E).constr ℚ fun e ↦ Pi.basisFun ℚ V (dst e) - Pi.basisFun ℚ V (src e)

/-- Rational circulations on a finite directed multigraph, allowing loops. -/
def cycleSpace (src dst : E → V) := LinearMap.ker (incidence src dst)

/-- Sum of the edge vectors along a walk, with multiplicities. -/
def edgeCounts (e : ℕ → E) (n : ℕ) : E → ℚ :=
  ∑ j ∈ Finset.range n, Pi.basisFun ℚ E (e j)

theorem incidence_edgeCounts {src dst : E → V} {e : ℕ → E} {n : ℕ}
    (h : ∀ j < n, dst (e j) = src (e (j + 1))) :
    incidence src dst (edgeCounts e n) =
      Pi.basisFun ℚ V (src (e n)) - Pi.basisFun ℚ V (src (e 0)) := by
  rw [edgeCounts, map_sum, ← Finset.sum_range_sub (fun j ↦ Pi.basisFun ℚ V (src (e j)))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [incidence, Basis.constr_basis, h j (Finset.mem_range.mp hj)]

/-- A common change of units and an arbitrary telescoping correction on the states
do not increase the bound. The state potential need not factor through the vertices. -/
theorem prime_card_le_cycles (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (src dst : E → V) (t : E → ℝ) (c : ℝ)
    (h : ∀ i, ∃ (k : ℤ) (n : ℕ) (e : ℕ → E) (u : ℕ → ℝ), k ≠ 0 ∧
      src (e n) = src (e 0) ∧ (∀ j < n, dst (e j) = src (e (j + 1))) ∧ u n = u 0 ∧
      k * log (p i) = ∑ j ∈ Finset.range n, (c * t (e j) + (u (j + 1) - u j))) :
    Fintype.card ι ≤ finrank ℚ (cycleSpace src dst) := by
  let L := (Pi.basisFun ℚ E).constr ℚ fun e ↦ c * t e
  let T := L.comp (cycleSpace src dst).subtype
  refine le_trans (prime_card_le_finrank hp hi (LinearMap.range T) ?_) T.finrank_range_le
  intro i
  obtain ⟨k, n, e, u, hk, hc, he, hu, ht⟩ := h i
  have hm : edgeCounts e n ∈ cycleSpace src dst := by
    change incidence src dst (edgeCounts e n) = 0
    rw [incidence_edgeCounts he, hc, sub_self]
  refine ⟨k, hk, ⟨⟨edgeCounts e n, hm⟩, ?_⟩⟩
  change L (edgeCounts e n) = _
  rw [ht, Finset.sum_add_distrib, Finset.sum_range_sub, hu, sub_self, add_zero,
    edgeCounts, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Basis.constr_basis _ _ _ _

/-- On a weakly connected graph the cycle rank is edges minus vertices plus one.
Connectivity means any property holding at a root and invariant across edges holds everywhere. -/
theorem cycleSpace_rank (src dst : E → V) (root : V)
    (h : ∀ P : V → Prop, P root → (∀ e, P (src e) ↔ P (dst e)) → ∀ v, P v) :
    finrank ℚ (cycleSpace src dst) + Fintype.card V = Fintype.card E + 1 := by
  let B := Pi.basisFun ℚ V
  let R := LinearMap.range (incidence src dst)
  have ht : R ⊔ Submodule.span ℚ {B root} = ⊤ := by
    apply top_unique
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    let S := R ⊔ Submodule.span ℚ {B root}
    refine h (fun x ↦ B x ∈ S) (Submodule.mem_sup_right (Submodule.subset_span rfl)) ?_ v
    intro e
    have hm : B (dst e) - B (src e) ∈ S := by
      apply Submodule.mem_sup_left
      exact ⟨Pi.basisFun ℚ E e, Basis.constr_basis _ _ _ _⟩
    exact ⟨fun hx ↦ by simpa using S.add_mem hm hx, fun hy ↦ by simpa using S.sub_mem hy hm⟩
  have hn : B root ∉ R := by
    let L : (V → ℚ) →ₗ[ℚ] ℚ := B.constr ℚ fun _ ↦ (1 : ℚ)
    have hz : L.comp (incidence src dst) = 0 := by
      apply (Pi.basisFun ℚ E).ext
      intro e
      simp only [LinearMap.comp_apply, L, B, incidence, Basis.constr_basis, map_sub,
        sub_self, LinearMap.zero_apply]
    rintro ⟨x, hx⟩
    have he : L (B root) = 0 := by
      rw [← hx, ← LinearMap.comp_apply, hz, LinearMap.zero_apply]
    simp [L] at he
  have hd := Submodule.finrank_sup_span_singleton hn
  rw [ht, finrank_top, finrank_pi] at hd
  unfold R at hd
  rw [hd, cycleSpace, ← add_assoc, add_comm (finrank ℚ (LinearMap.ker _)),
    LinearMap.finrank_range_add_finrank_ker, finrank_pi]

section Blocks

variable {A : Type*} [Fintype A] [Nonempty A]

/-- A block is an edge from its prefix to its suffix. -/
def blockStart (d : ℕ) (w : Fin (d + 1) → A) : Fin d → A := fun i ↦ w i.castSucc

/-- The terminal vertex of a block. -/
def blockEnd (d : ℕ) (w : Fin (d + 1) → A) : Fin d → A := fun i ↦ w i.succ

/-- The overlap constraints eliminate all but one of the vertex degrees of freedom. -/
theorem block_rank (A : Type*) [Fintype A] [Nonempty A] (d : ℕ) :
    finrank ℚ (cycleSpace (blockStart (A := A) d) (blockEnd d)) + Fintype.card A ^ d =
      Fintype.card A ^ (d + 1) + 1 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  suffices ∀ P : (Fin d → A) → Prop, P (fun _ ↦ a) →
      (∀ e, P (blockStart d e) ↔ P (blockEnd d e)) → ∀ v, P v by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      cycleSpace_rank (blockStart d) (blockEnd d) (fun _ ↦ a) this
  intro P ha he v
  let w := fun j : ℕ ↦ if h : j < d then v ⟨j, h⟩ else a
  let f := fun j : ℕ ↦ fun i : Fin d ↦ w (j + i.val)
  have hf (j : ℕ) : P (f j) ↔ P v := by
    induction j with
    | zero => simp [f, w]
    | succ j ih =>
      refine Iff.trans ?_ ih
      have he' : f (j + 1) = blockEnd d (fun i ↦ w (j + i.val)) := by
        funext i
        simp [f, blockEnd, Nat.add_assoc, Nat.add_comm 1]
      rw [he']
      exact (he (fun i ↦ w (j + i.val))).symm
  apply (hf d).mp
  simpa [f, w] using ha

/-- On a shift over `q` symbols a roof reading `d + 1` symbols can realize multiples of
at most `q ^ (d + 1) - q ^ d + 1` prime logarithms, even after a coboundary. -/
theorem prime_card_le_blocks (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (d : ℕ) (t : (Fin (d + 1) → A) → ℝ) (c : ℝ)
    (h : ∀ i, ∃ (k : ℤ) (n : ℕ) (w : ℕ → A) (u : ℕ → ℝ), k ≠ 0 ∧ Function.Periodic w n ∧
      u n = u 0 ∧ k * log (p i) = ∑ j ∈ Finset.range n,
        (c * t (fun a ↦ w (j + a.val)) + (u (j + 1) - u j))) :
    Fintype.card ι + Fintype.card A ^ d ≤ Fintype.card A ^ (d + 1) + 1 := by
  rw [← block_rank A d, Nat.add_le_add_iff_right]
  apply prime_card_le_cycles hp hi (blockStart d) (blockEnd d) t c
  intro i
  obtain ⟨k, n, w, u, hk, hw, hu, ht⟩ := h i
  refine ⟨k, n, fun j a ↦ w (j + a.val), u, hk, ?_, ?_, hu, ht⟩
  · ext a
    simpa only [blockStart, zero_add, Nat.add_comm n] using hw a.castSucc.val
  · intro j _
    ext a
    simp [blockStart, blockEnd, Nat.add_assoc, Nat.add_comm 1]

end Blocks

end TDCSG.Physics.Spectral
