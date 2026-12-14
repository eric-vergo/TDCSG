/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SuborbitAverage
public import TDCSG.Walls.SuborbitTrace
public import TDCSG.Walls.PhaseSeparationThreshold
public import TDCSG.Walls.PhaseSeparationTen

/-!
# Support needed for exact correction of permutation errors

If stabilizers give at least `n` images of each other listed site, an
orthonormal code with `d ≥ 2` columns on `k` sites satisfying Knill–Laflamme
for the entire group needs `k * (k - 1) > n * d * (d - 1)`.
-/

public section

open Matrix Equiv

namespace TDCSG.Suborbit

variable {X : Type*} {k d n : ℕ} {G : Subgroup (Perm X)} {f : Fin k ↪ X}
    {C : Matrix (Fin k) (Fin d) ℂ}

/-- The physical overlaps sum over pairs of labels sent to the same site,
including sites outside the original support. -/
theorem kl_iff_pairs [DecidableEq X] :
    KL G f C ↔ Cᴴ * C = 1 ∧ ∀ g h : G, ∃ z : ℂ, ∀ a b,
      (∑ i, ∑ j, if g.val (f i) = h.val (f j) then star (C i a) * C j b else 0) =
        if a = b then z else 0 := by
  have he (g h : G) (z : ℂ) :
      Cᴴ * kernel f (g⁻¹ * h).val * C = z • (1 : Matrix (Fin d) (Fin d) ℂ) ↔
      ∀ a b, (∑ i, ∑ j, if g.val (f i) = h.val (f j) then star (C i a) * C j b else 0) =
        if a = b then z else 0 := by
    rw [← Matrix.ext_iff]
    refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_congr rfl (g := fun j ↦
      ∑ i, if g.val (f i) = h.val (f j) then star (C i a) * C j b else 0) ?_, Finset.sum_comm]
    · simp [Matrix.one_apply, mul_ite]
    intro j _
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [conjTranspose_apply, kernel, of_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      Perm.mul_apply, Perm.inv_eq_iff_eq]
    by_cases hh : h.val (f j) = g.val (f i)
    · simp [hh]
    · simp [hh, Ne.symm hh]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro ht g h
    obtain ⟨z, hz⟩ := ht (g⁻¹ * h)
    exact ⟨z, (he g h z).mp hz⟩
  · intro ht g
    obtain ⟨z, hz⟩ := ht 1 g
    exact ⟨z, by simpa using (he 1 g z).mpr hz⟩

/-- The lower bound is strict even if some listed sites have zero amplitude. -/
theorem KL.support_bound (h : KL G f C) (hs : Separated G f n) (hn : 1 < n) (hd : 1 < d) :
    n * d * (d - 1) < k * (k - 1) :=
  h.support_bound_of_blocks hn hd (exists_average hs hn)

/-- One element in each stabilizer suffices if its first `n` powers
send the moving site to distinct points. -/
theorem separated_of_powers (h : ∀ i q, i ≠ q → ∃ g : G, g.val (f q) = f q ∧
    Function.Injective (fun a : Fin n ↦ (g ^ a.val).val (f i))) :
    Separated G f n := by
  intro i q hi
  obtain ⟨g, hg, hinj⟩ := h i q hi
  refine ⟨fun a ↦ g ^ a.val, fun a ↦ ?_, hinj⟩
  change (g ^ a.val).val (f q) = f q
  rw [Subgroup.coe_pow, Perm.coe_pow]
  exact Function.iterate_fixed hg a.val

open Supercritical

variable {r : ℝ} {P : Fin k ↪ ℂ}

private theorem separated_of_cycles
    (h : ∀ i q, i ≠ q → ∃ g : GG n n r r, IsConjugateTurn g ∧ g.val (P q) = P q ∧
      g.val (P i) ≠ P i ∧ Function.Injective (fun a : Fin n ↦ (g ^ a.val).val (P i))) :
    Separated (GG n n r r) P n := by
  apply separated_of_powers
  intro i q hi
  obtain ⟨g, -, hg, -, hinj⟩ := h i q hi
  exact ⟨g, hg, hinj⟩

/-- At admissible equal orders the full order enters the support bound
strictly above the universal infinitude threshold. -/
theorem KL.support_bound_of_superRadius_lt (h : KL (GG n n r r) P C) (hd : 1 < d)
    (hn : Admissible n n) (hr : superRadius n n < r) (hp : ∀ i, P i ∈ closedUnion r) :
    n * d * (d - 1) < k * (k - 1) :=
  h.support_bound (separated_of_cycles fun i q hi ↦
    exists_conjugate_cycle_of_superRadius_lt hn hr (hp i) (hp q) (P.injective.ne hi))
    (by linarith [hn.left_le]) hd

/-- The fivefold bound includes the endpoint. -/
theorem KL.support_bound_five (h : KL (GG 5 5 r r) P C) (hd : 1 < d)
    (hr : necklaceRadius 5 ≤ r) (hp : ∀ i, P i ∈ closedUnion r) :
    5 * d * (d - 1) < k * (k - 1) :=
  h.support_bound (separated_of_cycles fun i q hi ↦
    exists_conjugate_cycle_five hr (hp i) (hp q) (P.injective.ne hi)) (by decide) hd

/-- The sevenfold bound includes the endpoint. -/
theorem KL.support_bound_seven (h : KL (GG 7 7 r r) P C) (hd : 1 < d)
    (hr : necklaceRadius 7 ≤ r) (hp : ∀ i, P i ∈ closedUnion r) :
    7 * d * (d - 1) < k * (k - 1) :=
  h.support_bound (separated_of_cycles fun i q hi ↦
    exists_conjugate_cycle_seven hr (hp i) (hp q) (P.injective.ne hi)) (by decide) hd

/-- At order ten the bound applies on the active core from the overlap threshold. -/
theorem KL.support_bound_ten (h : KL (GG 10 10 r r) P C) (hd : 1 < d)
    (hr : overlapSuperRadius 10 10 ≤ r) (hp : ∀ i, P i ∈ activeCore 10 10 r) :
    10 * d * (d - 1) < k * (k - 1) :=
  h.support_bound (separated_of_cycles fun i _ hi ↦
    exists_conjugate_cycle_ten hr (hp i) (P.injective.ne hi)) (by decide) hd

/-- At order ten the bound applies throughout the closed union from radius two. -/
theorem KL.support_bound_ten_of_two_le (h : KL (GG 10 10 r r) P C) (hd : 1 < d)
    (hr : 2 ≤ r) (hp : ∀ i, P i ∈ closedUnion r) :
    10 * d * (d - 1) < k * (k - 1) :=
  h.support_bound (separated_of_cycles fun i _ hi ↦
    exists_conjugate_cycle_ten_of_two_le hr (hp i) (P.injective.ne hi)) (by decide) hd

/-- Five sites cannot support a qubit at order ten from radius two onward. -/
theorem KL.six_le_of_two_le {V : Matrix (Fin k) (Fin 2) ℂ} (h : KL (GG 10 10 r r) P V)
    (hr : 2 ≤ r) (hp : ∀ i, P i ∈ closedUnion r) : 6 ≤ k := by
  have ht := h.support_bound_ten_of_two_le (by decide) hr hp
  by_contra! hk
  apply ht.not_ge
  change k * (k - 1) ≤ 5 * 4
  exact Nat.mul_le_mul (by omega) (by omega)

end TDCSG.Suborbit
