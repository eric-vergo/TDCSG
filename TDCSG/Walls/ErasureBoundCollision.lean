/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureBoundRank

/-!
# A loss of logical dimension from a single alphabet collision

When two translates of the binary alphabet overlap at only one site,
the cross overlap of erased branches is an outer product. A scalar matrix
of this form vanishes as soon as the logical dimension is at least two.
At every erased position this removes a constant survivor tuple.
-/

@[expose] public section

open Set
open scoped ComplexConjugate

namespace TDCSG.Five

variable {n K : ℕ} {V : Fin K → (Fin (n + 1) → Bool) → ℂ}
    {r : ℝ} {A B : ℂ}

private theorem exists_site_bit {z : ℂ} (hz : z ∈ ({A, B} : Set ℂ)) :
    ∃ b : Bool, (if b then B else A) = z := by
  rcases Set.mem_insert_iff.mp hz with rfl | hb
  · exact ⟨false, rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp hb
    exact ⟨true, rfl⟩

private theorem site_injective (hAB : A ≠ B) :
    Function.Injective (fun b : Bool ↦ if b then B else A) := by
  intro a b
  cases a <;> cases b <;> simp [hAB, hAB.symm]

private theorem collision_bits (hAB : A ≠ B) {g h : Equiv.Perm ℂ} {z : ℂ}
    (he : g '' ({A, B} : Set ℂ) ∩ h '' ({A, B} : Set ℂ) = {z}) :
    ∃ p q : Bool, ∀ a b : Bool,
      g (if a then B else A) = h (if b then B else A) ↔ a = p ∧ b = q := by
  have hz : z ∈ g '' ({A, B} : Set ℂ) ∩ h '' ({A, B} : Set ℂ) := by
    rw [he]; exact Set.mem_singleton _
  obtain ⟨⟨x, hx, hg⟩, ⟨y, hy, hh⟩⟩ := hz
  obtain ⟨p, rfl⟩ := exists_site_bit hx
  obtain ⟨q, rfl⟩ := exists_site_bit hy
  refine ⟨p, q, fun a b ↦ ⟨fun hab ↦ ?_, ?_⟩⟩
  · have hm (d : Bool) : (if d then B else A) ∈ ({A, B} : Set ℂ) := by cases d <;> simp
    have he' : g (if a then B else A) = z :=
      Set.mem_singleton_iff.mp (he ▸ ⟨⟨_, hm a, rfl⟩, ⟨_, hm b, hab.symm⟩⟩ :
        g (if a then B else A) ∈ ({z} : Set ℂ))
    exact ⟨site_injective hAB (g.injective (he'.trans hg.symm)),
      site_injective hAB (h.injective (hab.symm.trans (he'.trans hh.symm)))⟩
  · rintro ⟨rfl, rfl⟩
    exact hg.trans hh.symm

/-- With exactly one matching pair of bits, only the corresponding pair
of constant tuples can collide. -/
theorem erasureOverlap_singleton {g h : Equiv.Perm ℂ} {p q : Bool}
    (he : ∀ a b : Bool, g (if a then B else A) = h (if b then B else A) ↔ a = p ∧ b = q)
    (i : Fin (n + 1)) (b b' : Bool) (k l : Fin K) :
    erasureOverlap V i b b' A B g h k l =
      conj (erasureSlice V i b k (fun _ ↦ p)) * erasureSlice V i b' l (fun _ ↦ q) := by
  have hxy (x y : Fin n → Bool) :
      (∀ j, g (if x j then B else A) = h (if y j then B else A)) ↔
        x = (fun _ ↦ p) ∧ y = (fun _ ↦ q) := by
    simp only [he, forall_and, funext_iff]
  simp [erasureOverlap, hxy, ite_and]

private theorem scalar_outer_zero (hK : 2 ≤ K) (x y : Fin K → ℂ) {c : ℂ}
    (he : ∀ k l, x k * y l = if k = l then c else 0) (k l : Fin K) :
    x k * y l = 0 := by
  let i : Fin K := ⟨0, by omega⟩
  let j : Fin K := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hh : (x i * y i) * (x j * y j) = (x i * y j) * (x j * y i) := by ring
  have hc : c * c = 0 := by simpa [he, hij, hij.symm] using hh
  simp [he, mul_self_eq_zero.mp hc]

/-- A cross overlap supported on a single pair forces one of the two
survivor tuples to vanish, simultaneously for all columns and lost bits. -/
theorem ErasureKL.missing_constant_of_match (h : ErasureKL r A B V) (hK : 2 ≤ K)
    (i : Fin (n + 1)) {g g' : GG 5 5 r r} {p q : Bool}
    (he : ∀ a b : Bool, g.val (if a then B else A) = g'.val (if b then B else A) ↔
      a = p ∧ b = q) :
    (∀ b k, erasureSlice V i b k (fun _ ↦ p) = 0) ∨
      (∀ b k, erasureSlice V i b k (fun _ ↦ q) = 0) := by
  by_cases hp : ∀ b k, erasureSlice V i b k (fun _ ↦ p) = 0
  · exact .inl hp
  push Not at hp
  obtain ⟨b, k, hk⟩ := hp
  refine .inr fun d l ↦ ?_
  obtain ⟨c, hc⟩ := h i b d g g'
  simp only [erasureOverlap_singleton he] at hc
  have hz := scalar_outer_zero hK (fun j ↦ conj (erasureSlice V i b j (fun _ ↦ p)))
    (fun j ↦ erasureSlice V i d j (fun _ ↦ q)) hc k l
  exact (mul_eq_zero.mp hz).resolve_left (by simpa using hk)

/-- A single common output site excludes a constant survivor tuple
at every erasure position. -/
theorem ErasureKL.missing_constant (h : ErasureKL r A B V) (hAB : A ≠ B)
    (hK : 2 ≤ K) (hc : ErasureSingleton r A B) (i : Fin (n + 1)) :
    ∃ a : Bool, ∀ b k, erasureSlice V i b k (fun _ ↦ a) = 0 := by
  obtain ⟨g, g', z, he⟩ := hc
  obtain ⟨p, q, hm⟩ := collision_bits hAB he
  exact (h.missing_constant_of_match hK i (g := g) (g' := g') hm).elim
    (fun hp ↦ ⟨p, hp⟩) (fun hq ↦ ⟨q, hq⟩)

/-- A singleton overlap prevents saturation of the ordinary erasure bound. -/
theorem ErasureKL.two_mul_lt_of_singleton (h : ErasureKL r A B V) (hAB : A ≠ B)
    (hv : ErasureIsometry V) (hn : 2 ≤ n) (hc : ErasureSingleton r A B) : 2 * K < 2 ^ n := by
  have hpow : 2 ^ 2 ≤ (2 : ℕ) ^ n := Nat.pow_le_pow_right (by decide) hn
  by_cases hK : 2 ≤ K
  · obtain ⟨i, hi⟩ := h.exists_independent hAB hv hK
    obtain ⟨a, ha⟩ := h.missing_constant hAB hK hc i
    have hcut := erasureSlice_card_le hi (Finset.univ.erase fun _ ↦ a) (by
      intro b k x hx
      obtain rfl : x = fun _ ↦ a := by simpa using hx
      exact ha b k)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at hcut
    omega
  · omega

/-- The logical dimension loses at least one full unit as soon as two
translates of the binary alphabet overlap in a singleton. -/
theorem ErasureKL.le_of_singleton (h : ErasureKL r A B V) (hAB : A ≠ B)
    (hv : ErasureIsometry V) (hn : 2 ≤ n) (hc : ErasureSingleton r A B) :
    K ≤ 2 ^ (n - 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have ht := h.two_mul_lt_of_singleton hAB hv hn hc
  rw [pow_succ] at ht
  rw [Nat.succ_sub_one]
  omega

end TDCSG.Five
