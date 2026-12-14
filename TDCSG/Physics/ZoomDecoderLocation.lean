/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.ZoomDecoder

/-!
# Known and anonymous locations for finite spatial strings

Three bits suffice for a pair of perfect known-location erasures whose
anonymous mixture cannot distinguish the logical basis states. The survivors
are packed in their original order, without a site address.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.ZoomDecoder.Location

open Code

/-- The actual three-bit word for letter `i` and equiprobable sample `a`. -/
def word (i a : Bool) (j : Fin 3) : Bool :=
  if j = 0 then a else if j = 1 then !a else a ^^ i

/-- Lose the first or second site, leaving the two surviving bits in spatial order. -/
def patch (s : Bool) : Patch Bool Bool Bool (Bool × Bool) where
  lost p := word p.1 p.2 (if s then 1 else 0)
  kept p := (word p.1 p.2 (if s then 0 else 1), word p.1 p.2 2)

/-- The erased bits are balanced for both letters, and at each known site
the two surviving bits identify the row. -/
theorem correctable (s : Bool) : (patch s).Correctable := by
  constructor
  · intro p q hp
    cases s
    · exact (by decide : ∀ p q : Bool × Bool, (patch false).kept p = (patch false).kept q →
          p = q) p q hp
    · exact (by decide : ∀ p q : Bool × Bool, (patch true).kept p = (patch true).kept q →
          p = q) p q hp
  · intro i j e
    cases s <;> cases i <;> cases j <;> cases e <;> decide

/-- The retained bits can be read as one syndrome bit and a logical letter.
The logical letter is flipped precisely for loss of the first site. -/
theorem encode_patch (s : Bool) (v : Bool → ℂ) (e b c : Bool) :
    (patch s).encode v e (b, c) =
      if e = !b then (uniform Bool) * v ((if s then b else !b) ^^ c) else 0 := by
  cases s <;> cases e <;> cases b <;> cases c <;>
    simp [Patch.encode, patch, word, Fintype.sum_prod_type, mul_comm]

/-- Discarding a balanced coherent location register yields a mixture of the
two partial traces on the same packed coordinate system. -/
def anonymous (v z : Bool → ℂ) (r t : Bool × Bool) : ℂ :=
  (Patch.Correctable.erase ((patch false).encode v) ((patch false).encode z) r t +
    Patch.Correctable.erase ((patch true).encode v) ((patch true).encode z) r t) / 2

/-- After using the fixed packed output coordinates `(b, b xor i)`, the
anonymous channel is a fair bit flip with an independent fair syndrome. -/
theorem anonymous_entries (v z : Bool → ℂ) (b d i j : Bool) :
    anonymous v z (b, b ^^ i) (d, d ^^ j) =
      if b = d then (v i * conj (z j) + v (!i) * conj (z (!j))) / 4 else 0 := by
  have h : conj (uniform Bool) * uniform Bool = (1 : ℂ) / 2 := by
    have ht := uniform_normalized Bool
    norm_num at ht
    linear_combination ht / 2
  have hm (x y : ℂ) : uniform Bool * x * conj (uniform Bool * y) = x * conj y / 2 := by
    rw [map_mul]
    calc
      _ = (conj (uniform Bool) * uniform Bool) * x * conj y := by ring
      _ = _ := by rw [h]; ring
  cases b <;> cases d <;> cases i <;> cases j <;>
    simp only [anonymous, Patch.Correctable.erase, encode_patch, Fintype.sum_bool,
      Bool.not_true, Bool.not_false, Bool.false_xor, Bool.true_xor,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, hm, map_zero, mul_zero,
      zero_mul, zero_add, add_zero] <;> ring

/-- With the location discarded the two logical basis states have identical
retained density matrices. Every decoder therefore fails on at least one
of them whenever the required half trace distance is less than one half. -/
theorem anonymous_collision (r t : Bool × Bool) :
    anonymous (ket false) (ket false) r t = anonymous (ket true) (ket true) r t := by
  obtain ⟨b, c⟩ := r
  obtain ⟨d, e⟩ := t
  have h₁ : (b ^^ (b ^^ c)) = c := by cases b <;> cases c <;> rfl
  have h₂ : (d ^^ (d ^^ e)) = e := by cases d <;> cases e <;> rfl
  rw [← h₁, ← h₂, anonymous_entries, anonymous_entries]
  cases b <;> cases d <;> cases c <;> cases e <;> norm_num [ket]

end TDCSG.Physics.ZoomDecoder.Location
