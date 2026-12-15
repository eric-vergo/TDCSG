/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.OrbitAttainmentGram
import Mathlib.Tactic

/-! # Nonorthogonal pure flags for the two routes -/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.PairedLoss

open LossCirculation (lossBranch)

variable {X Y Z I P D : Type*}

/-- Attach the flag vector on the left of the packed output. -/
def tag (Y : Type*) [DecidableEq Y] (u : Z → ℂ) : Matrix (Z × Y) Y ℂ :=
  Matrix.of fun zy y ↦ if zy.2 = y then u zy.1 else 0

variable [Fintype Y] [Fintype Z] [DecidableEq Y]

theorem tag_gram (u v : Z → ℂ) :
    (tag Y u)ᴴ * tag Y v = (∑ z, conj (u z) * v z) • 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_apply, tag, Fintype.sum_prod_type, apply_ite, ite_mul]
  · simp [Matrix.mul_apply, tag, Fintype.sum_prod_type, apply_ite, ite_mul, h, Ne.symm h]

variable [Fintype X] [Fintype D] [Fintype P] [DecidableEq I]

/-- Exact recovery on all logical matrix units with a pure flag depending
only on the route. The decoder has joint access to the flag and packed word. -/
def FlagExact (lost : Bool → X → Bool) (kept : Bool → X → Y) (a : Bool → ℂ)
    (v : Bool → Z → ℂ) (encode : P → Matrix X I ℂ) (decode : D → Matrix I (Z × Y) ℂ) : Prop :=
  let T (b : D × (Bool × Bool) × P) := decode b.1 * tag Y (v b.2.1.1) *
    (a b.2.1.1 • lossBranch (lost b.2.1.1) (kept b.2.1.1) b.2.1.2) * encode b.2.2
  ∀ i j u w : I, ∑ b, T b i j * conj (T b u w) = if i = j ∧ u = w then 1 else 0

variable [DecidableEq Z]

/-- Exact isometric transmission with a complete joint decoder. -/
def flagAttainable (lost : Bool → X → Bool) (kept : Bool → X → Y) (a : Bool → ℂ)
    (v : Bool → Z → ℂ) (k : ℕ) : Prop :=
  ∃ A : Matrix X (Fin k) ℂ, Aᴴ * A = 1 ∧
    ∃ (S : Type) (_ : Fintype S) (decode : Z × (S ⊕ Y) → Matrix (Fin k) (Z × Y) ℂ),
      (∑ d, (decode d)ᴴ * decode d = 1) ∧
        FlagExact lost kept a v (fun _ : Unit ↦ A) decode

/-- Discarding an arbitrary normalized flag preserves a working code. -/
theorem flagAttainable_of_attainable (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (a : Bool → ℂ) (v : Bool → Z → ℂ) (unit : ∀ r, ∑ z, conj (v r z) * v r z = 1)
    {k : ℕ} (h : attainable lost kept a k) : flagAttainable lost kept a v k := by
  obtain ⟨A, hA, S, _, decode, complete, exact⟩ := h
  let W (z : Z) := tag Y (fun w ↦ if w = z then 1 else 0)
  have hW (z : Z) (r : Bool) : (W z)ᴴ * tag Y (v r) = v r z • 1 := by
    simp [W, tag_gram, apply_ite, ite_mul]
  have hw : ∑ z, W z * (W z)ᴴ = 1 := by
    ext ⟨x, i⟩ ⟨y, j⟩
    by_cases hx : x = y <;> by_cases hi : i = j <;>
      simp [Matrix.sum_apply, Matrix.mul_apply, W, tag, Matrix.one_apply, apply_ite, hx, hi]
  let dec (b : Z × (S ⊕ Y)) := decode b.2 * (W b.1)ᴴ
  refine ⟨A, hA, S, inferInstance, dec, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, ← hw]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    calc
      _ = W z * (∑ d, (decode d)ᴴ * decode d) * (W z)ᴴ := by
        simp only [dec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [complete, Matrix.mul_one]
  · intro i j u w
    have hd (z : Z) (d : S ⊕ Y) (r : Bool) :
        dec (z, d) * tag Y (v r) = v r z • decode d := by
      simp [dec, Matrix.mul_assoc, hW]
    rw [← exact i j u w, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Fintype.sum_prod_type (α₁ := S ⊕ Y)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    let r := b.1.1
    let M := decode d * (a r • lossBranch (lost r) (kept r) b.1.2) * A
    calc
      _ = ∑ z, (conj (v r z) * v r z) * (M i j * conj (M u w)) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [hd, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, map_mul, M, r]
        ring
      _ = _ := by rw [← Finset.sum_mul, unit, one_mul]

/-- Whenever two flag vectors have nonzero inner product, the unflagged
cross Gram is scalar on every encoder branch. -/
theorem FlagExact.scalar [Fintype I] {lost : Bool → X → Bool} {kept : Bool → X → Y} {a : Bool → ℂ}
    {v : Bool → Z → ℂ} {encode : P → Matrix X I ℂ} {decode : D → Matrix I (Z × Y) ℂ}
    (h : FlagExact lost kept a v encode decode) (ha : ∀ r, a r ≠ 0)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (p : P) (r s : Bool) (overlap : ∑ z, conj (v r z) * v s z ≠ 0) (e f : Bool) :
    ∃ c : ℂ, (lossBranch (lost r) (kept r) e * encode p)ᴴ *
      (lossBranch (lost s) (kept s) f * encode p) = c • 1 := by
  let B (t b : Bool) := lossBranch (lost t) (kept t) b * encode p
  let M (t b : Bool) := tag Y (v t) * B t b
  have scalar (d : D) (t b : Bool) : ∃ c : ℂ, decode d * M t b = c • 1 := by
    obtain ⟨c, hc⟩ := LossCirculation.branch_scalar_of_identity _ h (d, (t, b), p)
    change decode d * tag Y (v t) * (a t • lossBranch (lost t) (kept t) b) * encode p =
      Matrix.diagonal (fun _ ↦ c) at hc
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.smul_one_eq_diagonal] at hc
    refine ⟨(a t)⁻¹ * c, ?_⟩
    rw [← inv_smul_smul₀ (ha t) (decode d * M t b)]
    exact (congrArg (fun N ↦ (a t)⁻¹ • N) hc).trans (smul_smul ..)
  choose c hc using scalar
  let w := ∑ d, conj (c d r e) * c d s f
  have hm : (M r e)ᴴ * M s f = w • 1 := by
    calc
      _ = (M r e)ᴴ * (∑ d, (decode d)ᴴ * decode d) * M s f := by
        rw [complete, Matrix.mul_one]
      _ = ∑ d, (decode d * M r e)ᴴ * (decode d * M s f) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        simp [w, hc, Matrix.conjTranspose_smul, smul_smul, Finset.sum_smul, mul_comm]
  let q := ∑ z, conj (v r z) * v s z
  have hq : q • ((B r e)ᴴ * B s f) = w • 1 := by
    dsimp only [M] at hm
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (tag Y (v r))ᴴ,
      tag_gram, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul] at hm
    exact hm
  refine ⟨q⁻¹ * w, ?_⟩
  change (B r e)ᴴ * B s f = _
  rw [← inv_smul_smul₀ overlap ((B r e)ᴴ * B s f)]
  exact (congrArg (fun N ↦ q⁻¹ • N) hq).trans (smul_smul ..)

/-- Nonorthogonal normalized route flags preserve the obstruction even
with arbitrary encoder branches and a joint complete decoder. -/
theorem FlagExact.card_le_orbitBound [DecidableEq X] [Fintype I]
    {lost : Bool → X → Bool} {kept : Bool → X → Y} {a : Bool → ℂ}
    {v : Bool → Z → ℂ} {encode : P → Matrix X I ℂ} {decode : D → Matrix I (Z × Y) ℂ}
    (h : FlagExact lost kept a v encode decode)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ x, lost true (R x) = lost false x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (split : Function.Injective fun x ↦ (lost false x, kept false x))
    (ha : ∀ r, a r ≠ 0) (unit : ∀ r, ∑ z, conj (v r z) * v r z = 1)
    (overlap : ∑ z, conj (v false z) * v true z ≠ 0)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) :
    Fintype.card I ≤ orbitBound lost R := by
  by_cases hi : Nonempty I
  · have present : ∃ p, encode p ≠ 0 := by
      by_contra! he
      obtain ⟨i⟩ := hi
      have hz := h i i i i
      simp [he] at hz
    obtain ⟨p, hp⟩ := present
    apply card_le_orbitBound_of_scalar lost kept R hR transpose reflect split (encode p) hp
    intro r s b
    apply h.scalar ha complete p r s _ b b
    cases r <;> cases s
    · rw [unit]
      exact one_ne_zero
    · exact overlap
    · intro hz
      apply overlap
      simpa [mul_comm] using congrArg conj hz
    · rw [unit]
      exact one_ne_zero
  · have : IsEmpty I := not_nonempty_iff.mp hi
    simp

/-- With orthogonal basis flags the channel is exactly the supplied-route
channel on the same receiver space. -/
theorem flagExact_basis_iff (lost : Bool → X → Bool) (kept : Bool → X → Y) (a : Bool → ℂ)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I (Bool × Y) ℂ) :
    FlagExact lost kept a (fun r z ↦ if z = r then 1 else 0) encode decode ↔
      CrossCell.Exact lost (fun r x ↦ (r, kept r x)) a encode decode := by
  have he (r b : Bool) :
      tag Y (fun z ↦ if z = r then 1 else 0) * lossBranch (lost r) (kept r) b =
        lossBranch (lost r) (fun x ↦ (r, kept r x)) b := by
    ext ⟨z, y⟩ x
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [tag, Matrix.of_apply, eq_self, ite_true, lossBranch, Prod.mk.injEq]
      split_ifs <;> simp_all
      grind
    · intro t _ ht
      simp [tag, Ne.symm ht]
    · simp
  have hd (d : D) (r b : Bool) :
      decode d * tag Y (fun z ↦ if z = r then 1 else 0) *
        (a r • lossBranch (lost r) (kept r) b) =
      decode d * (a r • lossBranch (lost r) (fun x ↦ (r, kept r x)) b) := by
    rw [Matrix.mul_assoc, Matrix.mul_smul, he]
  simp only [FlagExact, CrossCell.Exact, hd]

end TDCSG.Physics.PairedLoss
