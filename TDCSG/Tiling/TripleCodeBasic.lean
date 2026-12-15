/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.Parity

/-!
# Three repeated bits with fixed logical parity

At three copies the two logical columns are the even and odd combinations of the
two columns in P. W. Shor, *Scheme for reducing decoherence in quantum computer
memory*, Phys. Rev. A 52, R2493 (1995), https://doi.org/10.1103/PhysRevA.52.R2493.
The addresses, coherent amplitudes and ordering of the three bits are supplied.
-/

@[expose] public noncomputable section

open TDCSG.Physics.Code TDCSG.Tiling.Distance
open scoped ComplexConjugate

namespace TDCSG.Tiling.TripleCode

abbrev Addr (n : ℕ) := Fin 3 × Fin n
abbrev Site := Addr 3
abbrev Mask := Bool × Bool

/-- The two free bits and the bit completing their parity. -/
def bits (p : Bool × Mask) (k : Fin 3) : Bool :=
  match k.val with
  | 0 => p.1 ^^ p.2.1 ^^ p.2.2
  | 1 => p.2.1
  | _ => p.2.2

/-- The second coordinate indexes the copies of the first. -/
def word (n : ℕ) (p : Bool × Mask) (j : Addr n) : Bool := bits p j.1

/-- The two columns before the erasure is chosen. -/
def encode (n : ℕ) (i : Bool) (y : Addr n → Bool) : ℂ :=
  ∑ p : Bool × Mask, if word n p = y then ket i p.1 * uniform Mask else 0

/-- The nine-qubit instance. -/
def column := encode 3

/-- Selected occupied subsets at nine addresses. -/
def family := Finset.univ.image (fun p : Fin 3 → Bool ↦ occupied (fun j : Site ↦ p j.1))

theorem bits_injective : Function.Injective bits := by
  have h : ∀ p q, (∀ k, bits p k = bits q k) → p = q := by decide
  exact fun _ _ he ↦ h _ _ (congrFun he)

theorem bits_surjective : Function.Surjective bits := by
  intro p
  refine ⟨(p 0 ^^ p 1 ^^ p 2, p 1, p 2), ?_⟩
  funext k
  fin_cases k
  · exact (by decide : ∀ a b c, bits (a ^^ b ^^ c, b, c) 0 = a) _ _ _
  · rfl
  · rfl

variable {n : ℕ}

theorem word_injective [NeZero n] : Function.Injective (word n) := by
  intro p q he
  exact bits_injective (funext fun k ↦ congrFun he (k, 0))

theorem encode_word [NeZero n] (i : Bool) (p : Bool × Mask) :
    encode n i (word n p) = ket i p.1 * uniform Mask := by
  simp [encode, word_injective.eq_iff]

theorem exists_mask (i : Bool) (y : Addr n → Bool) (hy : encode n i y ≠ 0) :
    ∃ z, word n (i, z) = y := by
  by_contra! h
  apply hy
  apply Finset.sum_eq_zero
  rintro ⟨b, z⟩ _
  by_cases hb : b = i
  · simp [hb, h]
  · simp [ket, hb]

theorem support_encode_iff [NeZero n] (y : Addr n → Bool) :
    (∃ i, encode n i y ≠ 0) ↔ ∃ p : Fin 3 → Bool, ∀ j : Addr n, y j = p j.1 := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨z, rfl⟩ := exists_mask _ _ hi
    exact ⟨bits (i, z), fun _ ↦ rfl⟩
  rintro ⟨p, hp⟩
  obtain ⟨q, rfl⟩ := bits_surjective p
  have he : y = word n q := funext hp
  refine ⟨q.1, ?_⟩
  rw [he, encode_word]
  have hn : uniform Mask ≠ 0 := by
    intro h
    simpa [h] using uniform_normalized Mask
  simp [ket, hn]

theorem support_iff (y : Site → Bool) :
    (∃ i, column i y ≠ 0) ↔ ∃ p : Fin 3 → Bool, ∀ j : Site, y j = p j.1 :=
  support_encode_iff y

theorem support (i : Bool) (y : Site → Bool) (hy : column i y ≠ 0) :
    ∃ p : Fin 3 → Bool, ∀ j : Site, y j = p j.1 :=
  (support_iff y).mp ⟨i, hy⟩

/-- The same six-bit words as on the ring, with copy and bit indices separated. -/
theorem word_two (p : Bool × Mask) (j : Addr 2) :
    word 2 p j = Parity.word p ⟨j.1.val + 3 * j.2.val, by omega⟩ := by
  revert p j
  decide

/-- Relabel a mask to flip exactly the specified bit while changing logical parity. -/
def twist (k : Fin 3) (z : Mask) : Mask :=
  (if k = 1 then !z.1 else z.1, if k = 2 then !z.2 else z.2)

theorem twist_twice : ∀ k z, twist k (twist k z) = z := by decide

theorem bits_twist : ∀ k i z l, bits (!i, twist k z) l =
    if l = k then !bits (i, z) l else bits (i, z) l := by decide

variable (s : Finset (Addr n))

/-- The erased and surviving parts of the same physical word. -/
def table : Patch Bool Mask (s → Bool) ({j : Addr n // j ∉ s} → Bool) where
  lost p := (Distance.split s (word n p)).1
  kept p := (Distance.split s (word n p)).2

theorem branch_eq (i : Bool) : branch (encode n) s i = (table s).encode (ket i) := by
  funext e r
  unfold branch encode Patch.encode
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h : word n p = (Distance.split s).symm (e, r) ↔
      (table s).kept p = r ∧ (table s).lost p = e := by
    rw [Equiv.eq_symm_apply, Prod.mk.injEq]
    exact and_comm
  simp only [h]

/-- One untouched class lets both logical letters have identical erased patterns
after permuting the masks. One survivor per class determines the entire row. -/
theorem correctable (hm : ∃ k, ∀ l, (k, l) ∉ s) (hr : ∀ k, ∃ l, (k, l) ∉ s) :
    (table s).Correctable := by
  obtain ⟨k, hk⟩ := hm
  constructor
  · intro p q he
    apply bits_injective
    funext a
    obtain ⟨b, hb⟩ := hr a
    exact congrFun he ⟨(a, b), hb⟩
  intro i j e
  by_cases hij : i = j
  · subst j
    rfl
  have hj : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Function.Involutive.toPerm (twist k) (twist_twice k))
  intro z
  have h : (table s).lost (!i, twist k z) = (table s).lost (i, z) := by
    funext a
    have hne : a.val.1 ≠ k := fun h ↦ hk a.val.2 (h ▸ a.property)
    exact (bits_twist k i z a.val.1).trans (ite_eq_right (fun h ↦ (hne h).elim))
  exact iff_of_eq (congrArg (· = e) h.symm)

/-- Explicit recovery on the reachable states by relabeling and tracing out the mask. -/
theorem decode (hm : ∃ k, ∀ l, (k, l) ∉ s) (hr : ∀ k, ∃ l, (k, l) ∉ s)
    (i j b c : Bool) :
    (correctable s hm hr).decode false
      (Patch.Correctable.erase (branch (encode n) s i) (branch (encode n) s j)) b c =
        ket i b * conj (ket j c) := by
  rw [branch_eq, branch_eq]
  exact (correctable s hm hr).recover false _ _ _ _

theorem isCode_encode [NeZero n] : IsCode (encode n) := by
  intro i j
  let s : Finset (Addr n) := ∅
  have h := correctable s ⟨0, fun l ↦ Finset.notMem_empty _⟩
    (fun k ↦ ⟨0, Finset.notMem_empty _⟩)
  rw [← sum_unitGram (encode n) s]
  simp only [unitGram, branch_eq]
  exact (h.encode_isometry false (ket i) (ket j)).trans (overlap_ket i j)

theorem isCode : IsCode column := isCode_encode

end TDCSG.Tiling.TripleCode
