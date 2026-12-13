/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite permutation wire tensors

Assign a copy of `ℂ^(Bool × Bool)` to each point of a finite set, with coordinates for
the incoming and outgoing bits at the point. A permutation connects each outgoing port to the
incoming port of its image. The tensor coefficient is one when connected bits agree and ports
whose other endpoint is outside the finite set are zero.

A partition into two disjoint sets gives a matrix of coefficients. Selecting finitely many
directed wires across this partition and applying a product of coordinate projections extracts
an identity matrix indexed by the bit assignments to those wires.
-/

@[expose] public section

namespace TDCSG.PermutationWires

open scoped Matrix

variable {X ι : Type*}

/-- A basis label at one point, given by the incoming bit and then the outgoing bit. -/
abbrev PortLabel := Bool × Bool

/-- A basis label for the product of the point spaces on one side of the cut. -/
abbrev Configuration (A : Finset X) := (x : A) → PortLabel

/-- Read the coordinates from the two sides of a cut, extending both by zero outside the cut.
If a point is in both sides, the first side takes precedence. -/
noncomputable def portsAt {A B : Finset X} (u : Configuration A) (v : Configuration B)
    (x : X) : PortLabel := by
  classical
  exact if hx : x ∈ A then u ⟨x, hx⟩ else if hx : x ∈ B then v ⟨x, hx⟩ else (false, false)

/-- The matrix of coefficients of the permutation wire tensor across the cut `A, B`.
Extending bits by zero makes a wire with one endpoint outside `A ∪ B` fix its lone bit to zero.
This convention also includes wires from a point to itself. -/
noncomputable def tensor (f : Equiv.Perm X) (A B : Finset X) :
    Matrix (Configuration A) (Configuration B) ℂ := by
  classical
  exact Matrix.of fun u v ↦ if ∀ x, (portsAt u v (f x)).1 = (portsAt u v x).2 then 1 else 0

/-- A bit assignment on chosen points, with all other bits set to zero. -/
noncomputable def extendBits (a : ι ↪ X) (s : ι → Bool) : X → Bool :=
  Function.extend a s fun _ ↦ false

@[simp]
theorem extendBits_apply (a : ι ↪ X) (s : ι → Bool) (i : ι) :
    extendBits a s (a i) = s i :=
  a.injective.extend_apply _ _ _

theorem extendBits_of_not_mem_range (a : ι ↪ X) (s : ι → Bool) {x : X}
    (hx : x ∉ Set.range a) : extendBits a s x = false :=
  Function.extend_apply' _ _ _ hx

private theorem extendBits_of_not_mem {A : Finset X} {a : ι ↪ X} (ha : ∀ i, a i ∈ A)
    (s : ι → Bool) {x : X} (hx : x ∉ A) : extendBits a s x = false :=
  extendBits_of_not_mem_range a s (by rintro ⟨i, rfl⟩; exact hx (ha i))

/-- The row label carrying only the chosen outgoing bits on the first side. -/
noncomputable def outgoingConfig (A : Finset X) (a : ι ↪ X) (s : ι → Bool) :
    Configuration A :=
  fun x ↦ (false, extendBits a s x)

/-- The column label carrying only the chosen incoming bits on the second side. -/
noncomputable def incomingConfig (B : Finset X) (b : ι ↪ X) (s : ι → Bool) :
    Configuration B :=
  fun x ↦ (extendBits b s x, false)

/-- Selecting the rows and columns supported on the same chosen directed crossing wires gives
the identity matrix. -/
theorem submatrix_eq_one [Fintype ι] (f : Equiv.Perm X) {A B : Finset X}
    (hAB : Disjoint A B) (a : ι ↪ X) (ha : ∀ i, a i ∈ A) (hb : ∀ i, f (a i) ∈ B) :
    (tensor f A B).submatrix (outgoingConfig A a) (incomingConfig B (a.trans f.toEmbedding)) =
      (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  ext s t
  let b := a.trans f.toEmbedding
  have hb' : ∀ i, b i ∈ B := hb
  have hin (x : X) :
      (portsAt (outgoingConfig A a s) (incomingConfig B b t) x).1 = extendBits b t x := by
    by_cases hx : x ∈ A
    · have hy : x ∉ B := (Finset.disjoint_left.mp hAB) hx
      simp [portsAt, hx, outgoingConfig, extendBits_of_not_mem hb' t hy]
    · by_cases hy : x ∈ B
      · simp [portsAt, hx, hy, incomingConfig]
      · simp [portsAt, hx, hy, extendBits_of_not_mem hb' t hy]
  have hout (x : X) :
      (portsAt (outgoingConfig A a s) (incomingConfig B b t) x).2 = extendBits a s x := by
    by_cases hx : x ∈ A
    · simp [portsAt, hx, outgoingConfig]
    · by_cases hy : x ∈ B <;>
        simp [portsAt, hx, hy, incomingConfig, extendBits_of_not_mem ha s hx]
  have hbits : (∀ x, extendBits b t (f x) = extendBits a s x) ↔ s = t := by
    constructor
    · intro h
      funext i
      have hi : extendBits b t (b i) = extendBits a s (a i) := h (a i)
      simpa only [extendBits_apply] using hi.symm
    · rintro rfl x
      by_cases hx : x ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hx
        change extendBits b s (b i) = extendBits a s (a i)
        simp
      · have hy : f x ∉ Set.range b := by
          rintro ⟨i, hi⟩
          exact hx ⟨i, f.injective hi⟩
        rw [extendBits_of_not_mem_range b s hy, extendBits_of_not_mem_range a s hx]
  change (tensor f A B) (outgoingConfig A a s) (incomingConfig B b t) = _
  simp only [tensor, Matrix.of_apply, Matrix.one_apply, hin, hout, hbits]

/-- The matrix of a local linear coordinate selection. In the coordinate vector of an output,
the entry at `i` is the input coordinate at `pin i`. -/
def coordinateSelection {L : Type*} (pin : L → PortLabel) : Matrix L PortLabel ℂ :=
  Matrix.of fun i p ↦ if p = pin i then 1 else 0

@[simp]
theorem coordinateSelection_mulVecLin {L : Type*} (pin : L → PortLabel)
    (v : PortLabel → ℂ) (i : L) : (coordinateSelection pin).mulVecLin v i = v (pin i) := by
  simp [Matrix.mulVec, coordinateSelection, dotProduct, ite_mul]

/-- The tensor product of local coordinate-selection matrices, in the product bases. -/
def productSelection {S : Type*} [Fintype S] {L : S → Type*}
    (pin : ∀ x, L x → PortLabel) : Matrix (∀ x, L x) (S → PortLabel) ℂ :=
  Matrix.of fun s t ↦ ∏ x, coordinateSelection (pin x) (s x) (t x)

/-- A local outgoing label. At a point on a chosen wire only the outgoing bit varies.
At every other point both bits are zero. -/
abbrev OutgoingLabel (a : ι ↪ X) (x : X) :=
  {p : PortLabel // p.1 = false ∧ (x ∉ Set.range a → p.2 = false)}

/-- A local incoming label. At a point on a chosen wire only the incoming bit varies.
At every other point both bits are zero. -/
abbrev IncomingLabel (b : ι ↪ X) (x : X) :=
  {p : PortLabel // p.2 = false ∧ (x ∉ Set.range b → p.1 = false)}

/-- The product of the first side's local projections, with its output labels indexed by the
assignments to the chosen outgoing wires. -/
noncomputable def rowExtraction (A : Finset X) (a : ι ↪ X) :
    Matrix (ι → Bool) (Configuration A) ℂ := by
  let labels (s : ι → Bool) (x : A) : OutgoingLabel a x :=
    ⟨outgoingConfig A a s x, rfl, extendBits_of_not_mem_range a s⟩
  exact (productSelection (fun _ p ↦ p.val)).submatrix labels id

/-- The product of the second side's local projections, with its output labels indexed by the
assignments to the chosen incoming wires. -/
noncomputable def colExtraction (B : Finset X) (b : ι ↪ X) :
    Matrix (ι → Bool) (Configuration B) ℂ := by
  let labels (s : ι → Bool) (x : B) : IncomingLabel b x :=
    ⟨incomingConfig B b s x, rfl, extendBits_of_not_mem_range b s⟩
  exact (productSelection (fun _ p ↦ p.val)).submatrix labels id

open Classical in
private theorem productSelection_apply {S : Type*} [Fintype S] {L : S → Type*}
    (pin : ∀ x, L x → PortLabel) (s : ∀ x, L x) (t : S → PortLabel) :
    productSelection pin s t = if t = (fun x ↦ pin x (s x)) then 1 else 0 := by
  classical
  split_ifs with h
  · subst t
    simp [productSelection, coordinateSelection]
  · obtain ⟨x, hx⟩ := not_forall.mp (fun he ↦ h (funext he))
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [coordinateSelection, hx])

open Classical in
private theorem rowExtraction_apply (A : Finset X) (a : ι ↪ X)
    (s : ι → Bool) (u : Configuration A) :
    rowExtraction A a s u = if u = outgoingConfig A a s then 1 else 0 :=
  productSelection_apply _ _ _

open Classical in
private theorem colExtraction_apply (B : Finset X) (b : ι ↪ X)
    (s : ι → Bool) (v : Configuration B) :
    colExtraction B b s v = if v = incomingConfig B b s then 1 else 0 :=
  productSelection_apply _ _ _

/-- Acting by the product of the specified local projections on the two sides of the wire
tensor gives an identity matrix. -/
theorem extraction_eq_one [DecidableEq X] [Fintype ι] (f : Equiv.Perm X) {A B : Finset X}
    (hAB : Disjoint A B) (a : ι ↪ X) (ha : ∀ i, a i ∈ A) (hb : ∀ i, f (a i) ∈ B) :
    rowExtraction A a * tensor f A B * (colExtraction B (a.trans f.toEmbedding))ᵀ =
      (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  classical
  rw [← submatrix_eq_one f hAB a ha hb]
  ext s t
  simp [Matrix.mul_apply, Matrix.transpose_apply, colExtraction_apply, rowExtraction_apply,
    ite_mul, mul_ite]

/-- Any finite family of distinct wires directed from the first side to the second gives an
exponential lower bound on the rank of the cut matrix. -/
theorem pow_card_le_rank_tensor [DecidableEq X] [Fintype ι] (f : Equiv.Perm X) {A B : Finset X}
    (hAB : Disjoint A B) (a : ι ↪ X) (ha : ∀ i, a i ∈ A) (hb : ∀ i, f (a i) ∈ B) :
    2 ^ Fintype.card ι ≤ (tensor f A B).rank := by
  classical
  calc
    2 ^ Fintype.card ι = (1 : Matrix (ι → Bool) (ι → Bool) ℂ).rank := by
      rw [Matrix.rank_one, Fintype.card_fun, Fintype.card_bool]
    _ = (rowExtraction A a * tensor f A B * (colExtraction B (a.trans f.toEmbedding))ᵀ).rank := by
      rw [extraction_eq_one f hAB a ha hb]
    _ ≤ (rowExtraction A a * tensor f A B).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (tensor f A B).rank := Matrix.rank_mul_le_right _ _

end TDCSG.PermutationWires
