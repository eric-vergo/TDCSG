/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ErasureCodeBasic
public import TDCSG.Walls.ErasureCodeWords

/-!
# Complement-pair amplitudes and one-erasure correction

Each column has amplitude `1 / √2` at two complementary even words. Conditional
on a known erased bit, only one word survives. For nonconstant pairs the equality
of two noisy survivor strings factors into logical equality and an equality of
ordered pairs of physical site labels, independently of the logical word.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace TDCSG.Five

/-- The common coefficient of the two complementary words. -/
noncomputable def erasureCoefficient : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

@[simp] theorem conj_erasureCoefficient : conj erasureCoefficient = erasureCoefficient := by
  simp [erasureCoefficient]

theorem conj_erasureCoefficient_mul : conj erasureCoefficient * erasureCoefficient = (2 : ℂ)⁻¹ := by
  rw [conj_erasureCoefficient, erasureCoefficient, ← Complex.ofReal_mul, ← mul_inv, ← sq,
    Real.sq_sqrt (by norm_num), Complex.ofReal_inv]
  norm_num

/-- Encoding amplitudes for the specified free tails. -/
noncomputable def erasureComplementAmplitude {n K : ℕ} (tail : Fin K → Fin n → Bool)
    (k : Fin K) (x : Fin (n + 2) → Bool) : ℂ :=
  if x = erasureRepresentative (tail k) ∨ x = binaryComplement (erasureRepresentative (tail k))
  then erasureCoefficient else 0

private theorem representative_ne_complement {n : ℕ} (x y : Fin n → Bool) :
    erasureRepresentative x ≠ binaryComplement (erasureRepresentative y) := by
  intro h
  have he := congrFun h 0
  simp [binaryComplement] at he

private theorem erasureComplementAmplitude_eq_add {n K : ℕ} (tail : Fin K → Fin n → Bool)
    (k : Fin K) (x : Fin (n + 2) → Bool) : erasureComplementAmplitude tail k x =
    (if x = erasureRepresentative (tail k) then erasureCoefficient else 0) +
    (if x = binaryComplement (erasureRepresentative (tail k)) then erasureCoefficient else 0) := by
  by_cases h : x = erasureRepresentative (tail k)
  · subst x
    simp [erasureComplementAmplitude, representative_ne_complement]
  · simp [erasureComplementAmplitude, h]

private theorem conj_ite_erasureCoefficient (p : Prop) [Decidable p] :
    conj (if p then erasureCoefficient else 0) = if p then conj erasureCoefficient else 0 := by
  split <;> simp

theorem erasureComplementAmplitude_isometry {n K : ℕ} {tail : Fin K → Fin n → Bool}
    (hinj : Function.Injective tail) : ErasureIsometry (erasureComplementAmplitude tail) := by
  intro k l
  calc
    _ = conj erasureCoefficient *
          erasureComplementAmplitude tail l (erasureRepresentative (tail k)) +
        conj erasureCoefficient * erasureComplementAmplitude tail l
          (binaryComplement (erasureRepresentative (tail k))) := by
      simp only [erasureComplementAmplitude_eq_add tail k, map_add, conj_ite_erasureCoefficient,
        add_mul,
        ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    _ = _ := by
      by_cases h : k = l
      · subst l
        simp only [erasureComplementAmplitude, true_or, or_true, ite_true,
          conj_erasureCoefficient_mul]
        norm_num
      · have hre : erasureRepresentative (tail k) ≠ erasureRepresentative (tail l) :=
          (erasureRepresentative_injective n).ne (hinj.ne h)
        have hco : binaryComplement (erasureRepresentative (tail k)) ≠
            binaryComplement (erasureRepresentative (tail l)) := by
          intro he
          exact hre (by
            simpa only [binaryComplement_binaryComplement] using congrArg binaryComplement he)
        simp only [erasureComplementAmplitude, hre, representative_ne_complement,
          Ne.symm (representative_ne_complement _ _), hco, h, or_false, ite_false, mul_zero,
          add_zero]

/-- Exactly one codeword has the specified erased bit. -/
theorem erasureSlice_complementAmplitude {n K : ℕ} (tail : Fin K → Fin n → Bool)
    (i : Fin (n + 2)) (b : Bool) (k : Fin K) (x : Fin (n + 1) → Bool) :
    erasureSlice (erasureComplementAmplitude tail) i b k x =
      if x = i.removeNth (erasureOrientedWord i b (tail k)) then erasureCoefficient else 0 := by
  let w := erasureRepresentative (tail k)
  have he : i.insertNth b x = w ∨ i.insertNth b x = binaryComplement w ↔
      x = i.removeNth (erasureOrientedWord i b (tail k)) := by
    constructor
    · intro h
      have hw : i.insertNth b x = erasureOrientedWord i b (tail k) := by
        change i.insertNth b x = if w i = b then w else binaryComplement w
        rcases h with h | h
        · have hb : w i = b := by rw [← h, Fin.insertNth_apply_same]
          simpa only [hb, ite_true] using h
        · have hb : (binaryComplement w) i = b := by rw [← h, Fin.insertNth_apply_same]
          have hne : w i ≠ b := by
            intro heq
            rw [show (binaryComplement w) i = !(w i) from rfl, heq] at hb
            cases b <;> contradiction
          simpa only [hne, ite_false] using h
      simpa only [Fin.removeNth_insertNth] using congrArg i.removeNth hw
    · intro hx
      have hw := Fin.insertNth_self_removeNth i (erasureOrientedWord i b (tail k))
      rw [erasureOrientedWord_at] at hw
      rw [hx, hw]
      exact erasureOrientedWord_support i b (tail k)
  change (if i.insertNth b x = w ∨ i.insertNth b x = binaryComplement w then erasureCoefficient
    else 0) = _
  simp only [he]

/-- A noisy branch retains one ordered pair of physical sites. First comes the image
of the erased bit, then the image of its complement. -/
def erasureSyndrome (A B : ℂ) (g : Equiv.Perm ℂ) (b : Bool) : ℂ × ℂ :=
  (g (if b then B else A), g (if b then A else B))

theorem erasureSyndrome_distinct {A B : ℂ} (hAB : A ≠ B) (g : Equiv.Perm ℂ) (b : Bool) :
    (erasureSyndrome A B g b).1 ≠ (erasureSyndrome A B g b).2 := by
  cases b
  · exact g.injective.ne hAB
  · exact g.injective.ne hAB.symm

/-- Read an ordered pair of sites in a normalized surviving bit pattern. -/
def erasureRead {m : ℕ} (s : ℂ × ℂ) (x : Fin m → Bool) : Fin m → ℂ := fun j ↦
  if x j then s.2 else s.1

theorem erasureRead_normalized {n : ℕ} (A B : ℂ) (g : Equiv.Perm ℂ) (i : Fin (n + 2))
    (b : Bool) (x : Fin n → Bool) :
    (fun j ↦ g (if i.removeNth (erasureOrientedWord i b x) j then B else A)) =
      erasureRead (erasureSyndrome A B g b) (erasureNormalizedWord i x) := by
  funext j
  cases b
  · change g (if erasureNormalizedWord i x j then B else A) = _
    cases h : erasureNormalizedWord i x j <;> simp [erasureRead, erasureSyndrome, h]
  · conv_lhs => rw [show true = !false by rfl, erasureOrientedWord_complement]
    change g (if !(erasureNormalizedWord i x j) then B else A) = _
    cases h : erasureNormalizedWord i x j <;> simp [erasureRead, erasureSyndrome, h]

/-- The two conditional amplitude sums select one surviving bit tuple on each side. -/
theorem sum_erasureSlice_complementAmplitude {n K : ℕ} (tail : Fin K → Fin n → Bool)
    (i : Fin (n + 2)) (b b' : Bool) (k l : Fin K)
    (F : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℂ) :
    ∑ x, ∑ y, conj (erasureSlice (erasureComplementAmplitude tail) i b k x) *
        erasureSlice (erasureComplementAmplitude tail) i b' l y * F x y =
      (2 : ℂ)⁻¹ * F (i.removeNth (erasureOrientedWord i b (tail k)))
        (i.removeNth (erasureOrientedWord i b' (tail l))) := by
  let p := i.removeNth (erasureOrientedWord i b (tail k))
  let q := i.removeNth (erasureOrientedWord i b' (tail l))
  calc
    _ = ∑ x, if x = p then ∑ y, if y = q then (2 : ℂ)⁻¹ * F x y else 0 else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x = p
      · have hs := (erasureSlice_complementAmplitude tail i b k x).trans (ite_eq_left hx)
        rw [hs, ite_eq_left hx]
        apply sum_congr rfl
        intro y _
        rw [erasureSlice_complementAmplitude]
        change conj erasureCoefficient * (if y = q then erasureCoefficient else 0) * F x y = _
        simp only [mul_ite, ite_mul, zero_mul, mul_zero, conj_erasureCoefficient_mul]
      · have hs := (erasureSlice_complementAmplitude tail i b k x).trans (ite_eq_right hx)
        rw [ite_eq_right hx]
        simp only [hs, map_zero, zero_mul, sum_const_zero]
    _ = _ := by simp [p, q]

/-- Each conditional overlap is either zero or one half, according to whether the normalized
physical survivor strings agree. -/
theorem erasureOverlap_complementAmplitude {n K : ℕ} (tail : Fin K → Fin n → Bool)
    (i : Fin (n + 2)) (b b' : Bool) (A B : ℂ) (g h : Equiv.Perm ℂ) (k l : Fin K) :
    erasureOverlap (erasureComplementAmplitude tail) i b b' A B g h k l =
      if erasureRead (erasureSyndrome A B g b) (erasureNormalizedWord i (tail k)) =
          erasureRead (erasureSyndrome A B h b') (erasureNormalizedWord i (tail l))
      then (2 : ℂ)⁻¹ else 0 := by
  classical
  let F (x y : Fin (n + 1) → Bool) : ℂ :=
    if (fun j ↦ g (if x j then B else A)) = (fun j ↦ h (if y j then B else A)) then 1 else 0
  calc
    _ = ∑ x, ∑ y, conj (erasureSlice (erasureComplementAmplitude tail) i b k x) *
        erasureSlice (erasureComplementAmplitude tail) i b' l y * F x y := by
      simp only [erasureOverlap, F, funext_iff, mul_ite, mul_one, mul_zero]
    _ = _ := by
      rw [sum_erasureSlice_complementAmplitude]
      simp only [F, erasureRead_normalized, mul_ite, mul_one, mul_zero]

end TDCSG.Five

end
