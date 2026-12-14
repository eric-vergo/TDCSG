/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenIsotropyResidues
public import TDCSG.Walls.GoldenIsotropySeeds

/-!
# Six exceptional dense orbits for the closed order-ten action

At and above the overlap threshold the affine returns along each of
six orbits have slopes exactly the roots of unity of a specified order.
All other active points have only the identity frame as a return.
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Supercritical.GoldenIsotropy

open GoldenBridge Five Five.Label

local notation "G" => AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j)

/-- Number of distinct affine returns on each orbit. -/
def multiplicity : Fin 6 → ℕ := ![10, 2, 2, 2, 5, 5]

private theorem parity_cover : ∀ s : Fin 5 → Fin 2,
    ∃ i : Fin 4, ∃ j : Fin 5, ∃ c : Fin 2, ∀ k : Fin 5,
      ((s k).val - halfLabel i (k + j) : ℤ) % 2 = (c.val : ℤ) := by
  decide

private theorem parity_unique : ∀ i l : Fin 4, ∀ j : Fin 5, ∀ c : Fin 2,
    (∀ k, (halfLabel i k - halfLabel l (k + j)) % 2 = (c.val : ℤ)) → i = l := by
  decide

private theorem fifth_weight : ∀ i, weight (fifthLabel i) = ![-1, -3] i := by
  decide

private theorem zero_seed : seed 0 - 1 ∈ G := by
  rw [show seed 0 - 1 = proj (halfLabel 0) from seed_sub_one_half 0]
  change proj (basis 1 + basis 4 - basis 0 + (basis 1 + basis 4 - basis 0)) ∈ G
  exact mem_iff_twice_proj.mpr ⟨basis 1 + basis 4 - basis 0, by rw [map_add, two_mul]⟩

private theorem fifth_not_half (i : Fin 2) :
    ¬∃ a, seed (i.natAdd 4) - 1 = proj a := by
  intro h
  have he := seed_sub_one_fifth i
  have hw := (zero_iff_weight he).mp (mem_of_both h (mem_iff_twice_proj.mpr ⟨_, he⟩))
  rw [fifth_weight] at hw
  fin_cases i <;> contradiction

variable {r : ℝ} {p : ℂ} (hr : overlapSuperRadius 10 10 ≤ r)

private noncomputable abbrev branch (r : ℝ) (i : Fin 6) := orbit 10 10 r r (seed i)

include hr

private theorem branch_iff (i : Fin 6) :
    p ∈ branch r i ↔ p ∈ activeCore 10 10 r ∧
      ∃ j : ℕ, p - 1 - η ^ j * (seed i - 1) ∈ G :=
  mem_orbit_ten_iff hr (seed_mem_activeCore hr i)

private theorem zero_branch (hp : p ∈ activeCore 10 10 r) :
    p ∈ branch r 0 ↔ p - 1 ∈ G := by
  rw [branch_iff hr, and_iff_right hp]
  constructor
  · rintro ⟨j, h⟩
    simpa only [sub_add_cancel] using add_mem h (rotate_mem j zero_seed)
  · intro h
    exact ⟨0, sub_mem h (rotate_mem 0 zero_seed)⟩

private theorem half_of_branch (i : Fin 4) (hp : p ∈ branch r (i.castAdd 2)) :
    ∃ a, p - 1 = proj a := by
  obtain ⟨-, j, hj⟩ := (branch_iff hr _).mp hp
  obtain ⟨a, ha⟩ := mem_iff_twice_proj.mp hj
  have he : seed (i.castAdd 2) - 1 = proj (halfLabel i) := seed_sub_one_half i
  rw [he] at ha
  exact ⟨a + a + turn^[j] (halfLabel i), by
    rw [map_add, map_add, proj_turn_iterate]
    linear_combination ha⟩

private theorem branch_of_half (hp : p ∈ activeCore 10 10 r) (h : ∃ a, p - 1 = proj a) :
    ∃ i : Fin 4, p ∈ branch r (i.castAdd 2) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨i, j, c, hc⟩ := parity_cover fun k ↦ ⟨(a k % 2).toNat, by omega⟩
  refine ⟨i, (branch_iff hr _).mpr ⟨hp, ?_⟩⟩
  rw [ha, show seed (i.castAdd 2) - 1 = proj (halfLabel i) from seed_sub_one_half i,
    parity_iff]
  refine ⟨j, c, fun k ↦ ?_⟩
  have := hc k
  dsimp at this
  omega

private theorem fifth_of_branch (i : Fin 2) (hp : p ∈ branch r (i.natAdd 4)) :
    (1 + η) * (p - 1) ∈ G := by
  obtain ⟨-, j, hj⟩ := (branch_iff hr _).mp hp
  have hd := one_add_mul_mem hj
  rw [mul_sub, mul_left_comm (1 + η), seed_sub_one_fifth] at hd
  simpa only [sub_add_cancel] using add_mem hd (rotate_mem j (mem_iff_twice_proj.mpr
    ⟨fifthLabel i, rfl⟩))

private theorem branch_of_fifth (hp : p ∈ activeCore 10 10 r) (h : (1 + η) * (p - 1) ∈ G) :
    p ∈ branch r 0 ∨ ∃ i : Fin 2, p ∈ branch r (i.natAdd 4) := by
  obtain ⟨a, ha⟩ := mem_iff_twice_proj.mp h
  rw [zero_branch hr hp, zero_iff_weight ha]
  by_cases hw : weight a % 5 = 0
  · exact .inl hw
  right
  have he : ∃ i : Fin 2,
      (weight a - weight (fifthLabel i)) % 5 = 0 ∨
        (weight a + weight (fifthLabel i)) % 5 = 0 := by
    simp only [fifth_weight, Fin.exists_fin_two]
    norm_num
    omega
  obtain ⟨i, hi⟩ := he
  exact ⟨i, (branch_iff hr _).mpr ⟨hp, (sign_iff ha (seed_sub_one_fifth i)).mpr hi⟩⟩

private theorem unique_branch : ∀ i j : Fin 6, seed i ∈ branch r j → i = j := by
  rw [Fin.forall_fin_add (m := 4) (n := 2)]
  constructor
  · intro i
    rw [Fin.forall_fin_add (m := 4) (n := 2)]
    constructor
    · intro l h
      obtain ⟨-, he⟩ := (branch_iff hr _).mp h
      rw [show seed (i.castAdd 2) - 1 = proj (halfLabel i) from seed_sub_one_half i,
        show seed (l.castAdd 2) - 1 = proj (halfLabel l) from seed_sub_one_half l,
        parity_iff] at he
      obtain ⟨j, c, hc⟩ := he
      exact congrArg (Fin.castAdd 2) (parity_unique i l j c hc)
    · intro l h
      have hl : seed (l.natAdd 4) ∈ branch r (i.castAdd 2) := by
        rw [branch, orbit_eq_of_mem h]
        exact mem_orbit_self ..
      exact (fifth_not_half l (half_of_branch hr i hl)).elim
  · intro i
    rw [Fin.forall_fin_add (m := 4) (n := 2)]
    constructor
    · intro l h
      exact (fifth_not_half i (half_of_branch hr l h)).elim
    · intro l h
      have he := (sign_iff (seed_sub_one_fifth i) (seed_sub_one_fifth l)).mp
        ((branch_iff hr _).mp h).2
      rw [fifth_weight, fifth_weight] at he
      revert he
      fin_cases i <;> fin_cases l <;> decide

private theorem same_branch {i j : Fin 6} (hi : p ∈ branch r i) (hj : p ∈ branch r j) :
    i = j := by
  apply unique_branch hr
  rw [branch, ← orbit_eq_of_mem hj, orbit_eq_of_mem hi]
  exact mem_orbit_self ..

private theorem on_branch : ∀ i, ∀ p ∈ branch r i, ∀ u : ℂ,
    ReachableFrame 10 r p (u, p - u * p) ↔ u ^ multiplicity i = 1 := by
  rw [Fin.forall_fin_add (m := 4) (n := 2)]
  constructor
  · intro i p hp u
    have hc := ((branch_iff hr _).mp hp).1
    have hh := half_of_branch hr i hp
    rw [return_iff hr hc, fifth_iff]
    simp only [hh, or_true, and_true]
    by_cases hi : i = 0
    · subst i
      have hf := one_add_mul_mem ((zero_branch hr hc).mp hp)
      simp only [hf, or_true, and_true]
      rfl
    · have hf : (1 + η) * (p - 1) ∉ G := by
        intro h
        have he := same_branch hr hp ((zero_branch hr hc).mpr (mem_of_both hh h))
        apply hi
        exact Fin.ext (congrArg (Fin.val (n := 6)) he)
      have hm : multiplicity (i.castAdd 2) = 2 := by fin_cases i <;> first | rfl | contradiction
      simp only [hf, or_false, hm]
      exact and_iff_right_of_imp fun h ↦ by rw [show 10 = 2 * 5 by decide, pow_mul, h, one_pow]
  · intro i p hp u
    have hc := ((branch_iff hr _).mp hp).1
    have hf := fifth_of_branch hr i hp
    have hh : ¬∃ a, p - 1 = proj a := by
      intro h
      obtain ⟨l, hl⟩ := branch_of_half hr hc h
      have he := same_branch hr hp hl
      have := congrArg Fin.val he
      simp at this
      omega
    have hm : multiplicity (i.natAdd 4) = 5 := by fin_cases i <;> rfl
    rw [return_iff hr hc, fifth_iff]
    simp only [hh, or_false, hf, or_true, true_and, hm]
    exact and_iff_right_of_imp fun h ↦ by rw [show 10 = 5 * 2 by decide, pow_mul, h, one_pow]

/-- Exactly six exceptional dense orbits of affine returns. For each point on them
the slopes are all roots of unity of the indicated order. Every other active point
admits only the identity return. -/
theorem six_orbits :
    (∀ i, closure (orbit 10 10 r r (seed i)) = activeCore 10 10 r) ∧
    Pairwise (fun i j ↦ Disjoint (orbit 10 10 r r (seed i)) (orbit 10 10 r r (seed j))) ∧
    (∀ i, ∀ p ∈ orbit 10 10 r r (seed i), ∀ u : ℂ,
      ReachableFrame 10 r p (u, p - u * p) ↔ u ^ multiplicity i = 1) ∧
    (∀ p ∈ activeCore 10 10 r, (∀ i, p ∉ orbit 10 10 r r (seed i)) →
      ∀ u : ℂ, ReachableFrame 10 r p (u, p - u * p) ↔ u = 1) := by
  refine ⟨fun i ↦ closure_orbit_eq_activeCore_ten hr (seed_mem_activeCore hr i),
    fun i j h ↦ Set.disjoint_left.mpr fun _ hi hj ↦ h (same_branch hr hi hj),
    on_branch hr, ?_⟩
  intro p hp h u
  have hh : ¬∃ a, p - 1 = proj a := by
    intro ha
    obtain ⟨i, hi⟩ := branch_of_half hr hp ha
    exact h _ hi
  have hf : (1 + η) * (p - 1) ∉ G := by
    intro ha
    rcases branch_of_fifth hr hp ha with h₀ | ⟨i, hi⟩
    · exact h _ h₀
    · exact h _ hi
  rw [return_iff hr hp, fifth_iff]
  simp only [hh, hf, or_false]
  constructor
  · rintro ⟨-, h₂, h₅⟩
    rwa [show 5 = 2 * 2 + 1 by decide, pow_succ, pow_mul, h₂, one_pow, one_mul] at h₅
  · rintro rfl
    simp

/-- The exact number of return slopes on each exceptional orbit. -/
theorem ncard_returns (i : Fin 6) (hp : p ∈ orbit 10 10 r r (seed i)) :
    {u : ℂ | ReachableFrame 10 r p (u, p - u * p)}.ncard = multiplicity i := by
  have h : 0 < multiplicity i := by fin_cases i <;> decide
  have he : {u : ℂ | ReachableFrame 10 r p (u, p - u * p)} =
      (Polynomial.nthRootsFinset (multiplicity i) (1 : ℂ) : Set ℂ) := by
    ext u
    exact (on_branch hr i p hp u).trans (Polynomial.mem_nthRootsFinset h 1).symm
  rw [he, Set.ncard_coe_finset]
  exact (Complex.isPrimitiveRoot_exp _ h.ne').card_nthRootsFinset

end TDCSG.Supercritical.GoldenIsotropy
