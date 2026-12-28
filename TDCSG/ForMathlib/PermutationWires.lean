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

A partition into two disjoint sets gives a matrix of coefficients. Its rank is the number of bit
assignments to the directed wires crossing the partition in either direction. Selecting a family
of wires in one direction and applying products of coordinate projections extracts an identity
matrix indexed by the bit assignments to that family.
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

/-- At a chosen point the extended assignment has the given bit. -/
@[simp]
theorem extendBits_apply (a : ι ↪ X) (s : ι → Bool) (i : ι) :
    extendBits a s (a i) = s i :=
  a.injective.extend_apply _ _ _

/-- Away from the chosen points the extended assignment is zero. -/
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

/-- The selection matrix reads off the selected coordinates. -/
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

/-- The sources in `A` of directed wires ending in `B`. -/
def crossingSources [DecidableEq X] (f : Equiv.Perm X) (A B : Finset X) : Finset X :=
  A.filter fun x ↦ f x ∈ B

/-- The crossing sources are the points of `A` that `f` sends into `B`. -/
@[simp]
theorem mem_crossingSources [DecidableEq X] {f : Equiv.Perm X} {A B : Finset X} {x : X} :
    x ∈ crossingSources f A B ↔ x ∈ A ∧ f x ∈ B :=
  Finset.mem_filter

/-- The assignments of bits to the crossing wires, grouped by direction. -/
private abbrev CutAddress [DecidableEq X] (f : Equiv.Perm X) (A B : Finset X) :=
  (crossingSources f A B → Bool) × (crossingSources f B A → Bool)

private def rowAddress [DecidableEq X] (f : Equiv.Perm X) {A B : Finset X}
    (u : Configuration A) : CutAddress f A B :=
  (fun x ↦ (u ⟨x, (mem_crossingSources.mp x.property).1⟩).2,
    fun x ↦ (u ⟨f x, (mem_crossingSources.mp x.property).2⟩).1)

private def colAddress [DecidableEq X] (f : Equiv.Perm X) {A B : Finset X}
    (v : Configuration B) : CutAddress f A B :=
  (rowAddress f (B := A) v).swap

/-- The wire equations whose two endpoints avoid the other side. -/
private def localValid (f : Equiv.Perm X) {A : Finset X} (B : Finset X)
    (u : Configuration A) : Prop :=
  ∀ x, x ∉ B → f x ∉ B →
    (portsAt (B := ∅) u (fun _ ↦ (false, false)) (f x)).1 =
      (portsAt (B := ∅) u (fun _ ↦ (false, false)) x).2

private theorem portsAt_eq_zero_right {A B : Finset X} (u : Configuration A) (v : Configuration B)
    {x : X} (hx : x ∉ B) : portsAt u v x = portsAt (B := ∅) u (fun _ ↦ (false, false)) x := by
  simp [portsAt, hx]

private theorem portsAt_swap {A B : Finset X} (hAB : Disjoint A B) (u : Configuration A)
    (v : Configuration B) (x : X) : portsAt u v x = portsAt v u x := by
  by_cases hx : x ∈ A
  · simp [portsAt, hx, Finset.disjoint_left.mp hAB hx]
  · by_cases hy : x ∈ B <;> simp [portsAt, hx, hy]

private theorem all_wires_iff [DecidableEq X] (f : Equiv.Perm X) {A B : Finset X}
    (hAB : Disjoint A B) (u : Configuration A) (v : Configuration B) :
    (∀ x, (portsAt u v (f x)).1 = (portsAt u v x).2) ↔
      localValid f B u ∧ localValid f A v ∧ rowAddress f u = colAddress f v := by
  have hrow {x : X} (hx : x ∉ B) (hy : f x ∉ B) :
      (portsAt u v (f x)).1 = (portsAt u v x).2 ↔
        (portsAt (B := ∅) u (fun _ ↦ (false, false)) (f x)).1 =
          (portsAt (B := ∅) u (fun _ ↦ (false, false)) x).2 := by
    rw [portsAt_eq_zero_right u v hx, portsAt_eq_zero_right u v hy]
  have hcol {x : X} (hx : x ∉ A) (hy : f x ∉ A) :
      (portsAt u v (f x)).1 = (portsAt u v x).2 ↔
        (portsAt (B := ∅) v (fun _ ↦ (false, false)) (f x)).1 =
          (portsAt (B := ∅) v (fun _ ↦ (false, false)) x).2 := by
    rw [portsAt_swap hAB u v x, portsAt_swap hAB u v (f x),
      portsAt_eq_zero_right v u hx, portsAt_eq_zero_right v u hy]
  have hforward (x : crossingSources f A B) :
      (portsAt u v (f x)).1 = (portsAt u v x).2 ↔
        (colAddress f v).1 x = (rowAddress f u).1 x := by
    obtain ⟨hx, hy⟩ := mem_crossingSources.mp x.property
    simp [portsAt, rowAddress, colAddress, hx, hy, Finset.disjoint_left.mp hAB.symm hy]
  have hbackward (x : crossingSources f B A) :
      (portsAt u v (f x)).1 = (portsAt u v x).2 ↔
        (rowAddress f u).2 x = (colAddress f v).2 x := by
    obtain ⟨hx, hy⟩ := mem_crossingSources.mp x.property
    simp [portsAt, rowAddress, colAddress, hx, hy, Finset.disjoint_left.mp hAB.symm hx]
  constructor
  · intro h
    refine ⟨fun x hx hy ↦ (hrow hx hy).mp (h x), fun x hx hy ↦ (hcol hx hy).mp (h x), ?_⟩
    exact Prod.ext (funext fun x ↦ ((hforward x).mp (h x)).symm)
      (funext fun x ↦ (hbackward x).mp (h x))
  · rintro ⟨hu, hv, h⟩ x
    by_cases hx : x ∈ A
    · by_cases hy : f x ∈ B
      · let i : crossingSources f A B := ⟨x, mem_crossingSources.mpr ⟨hx, hy⟩⟩
        exact (hforward i).mpr (congrFun (congrArg Prod.fst h) i).symm
      · have hx' := Finset.disjoint_left.mp hAB hx
        exact (hrow hx' hy).mpr (hu x hx' hy)
    · by_cases hy : f x ∈ A
      · by_cases hx' : x ∈ B
        · let i : crossingSources f B A := ⟨x, mem_crossingSources.mpr ⟨hx', hy⟩⟩
          exact (hbackward i).mpr (congrFun (congrArg Prod.snd h) i)
        · have hy' := Finset.disjoint_left.mp hAB hy
          exact (hrow hx' hy').mpr (hu x hx' hy')
      · exact (hcol hx hy).mpr (hv x hx hy)

open Classical in
/-- Each row and column contributes only at its own crossing assignment, provided it satisfies
the equations internal to its side and the zero conditions at its boundary. -/
private theorem tensor_eq_mul [DecidableEq X] (f : Equiv.Perm X) {A B : Finset X}
    (hAB : Disjoint A B) :
    tensor f A B =
      (Matrix.of (fun (u : Configuration A) (s : CutAddress f A B) ↦
        if localValid f B u ∧ s = rowAddress f u then (1 : ℂ) else 0)) *
      (Matrix.of (fun (s : CutAddress f A B) (v : Configuration B) ↦
        if localValid f A v ∧ s = colAddress f v then (1 : ℂ) else 0)) := by
  ext u v
  simp only [tensor, Matrix.of_apply, Matrix.mul_apply, all_wires_iff f hAB]
  by_cases hu : localValid f B u
  · by_cases hv : localValid f A v
    · simp [hu, hv, eq_comm]
    · simp [hu, hv]
  · simp [hu]

/-- The bit emitted at each point in a crossing assignment, zero at all other sources. -/
private def bitsBySource [DecidableEq X] {f : Equiv.Perm X} {A B : Finset X}
    (s : CutAddress f A B) (x : X) : Bool :=
  if h : x ∈ crossingSources f A B then s.1 ⟨x, h⟩
  else if h : x ∈ crossingSources f B A then s.2 ⟨x, h⟩ else false

private def configurationOfBits (f : Equiv.Perm X) (g : X → Bool) (C : Finset X) :
    Configuration C :=
  fun x ↦ (g (f.symm x), g x)

private theorem portsAt_configurationOfBits [DecidableEq X] {f : Equiv.Perm X}
    {A B : Finset X} (s : CutAddress f A B) (x : X) :
    portsAt (configurationOfBits f (bitsBySource s) A) (configurationOfBits f (bitsBySource s) B)
      x = (bitsBySource s (f.symm x), bitsBySource s x) := by
  by_cases hx : x ∈ A
  · simp [portsAt, configurationOfBits, hx]
  · by_cases hy : x ∈ B
    · simp [portsAt, configurationOfBits, hx, hy]
    · simp [portsAt, bitsBySource, hx, hy]

private theorem rowAddress_configurationOfBits [DecidableEq X] {f : Equiv.Perm X}
    {A B : Finset X} (hAB : Disjoint A B) (s : CutAddress f A B) :
    rowAddress f (configurationOfBits f (bitsBySource s) A) = s := by
  apply Prod.ext <;> funext x
  · have hx := x.property
    simp only [rowAddress, configurationOfBits, bitsBySource, dite_eq_left hx]
  · have hx := x.property
    have hx' : (x : X) ∉ crossingSources f A B := fun h ↦
      Finset.disjoint_left.mp hAB (mem_crossingSources.mp h).1 (mem_crossingSources.mp hx).1
    simp only [rowAddress, configurationOfBits, Equiv.symm_apply_apply, bitsBySource,
      dite_eq_right hx', dite_eq_left hx]

private theorem submatrix_configurationOfBits [DecidableEq X] (f : Equiv.Perm X)
    {A B : Finset X} (hAB : Disjoint A B) :
    (tensor f A B).submatrix
      (fun s : CutAddress f A B ↦ configurationOfBits f (bitsBySource s) A)
      (fun s : CutAddress f A B ↦ configurationOfBits f (bitsBySource s) B) = 1 := by
  let r (s : CutAddress f A B) := configurationOfBits f (bitsBySource s) A
  let c (s : CutAddress f A B) := configurationOfBits f (bitsBySource s) B
  have hvalid (s : CutAddress f A B) :
      localValid f B (r s) ∧ localValid f A (c s) ∧ rowAddress f (r s) = colAddress f (c s) :=
    (all_wires_iff f hAB (r s) (c s)).mp fun x ↦ by
      simp only [r, c, portsAt_configurationOfBits, Equiv.symm_apply_apply]
  have hr (s : CutAddress f A B) : rowAddress f (r s) = s :=
    rowAddress_configurationOfBits hAB s
  have hc (s : CutAddress f A B) : colAddress f (c s) = s := (hvalid s).2.2.symm.trans (hr s)
  ext s t
  change tensor f A B (r s) (c t) = _
  simp [tensor, Matrix.one_apply, all_wires_iff f hAB, (hvalid s).1, (hvalid t).2.1, hr, hc]

/-- The rank of a permutation wire tensor is two to the power of the total number of directed
wires crossing the cut, counting both directions. -/
theorem rank_tensor_eq [DecidableEq X] (f : Equiv.Perm X) {A B : Finset X}
    (hAB : Disjoint A B) :
    (tensor f A B).rank = 2 ^ ((crossingSources f A B).card + (crossingSources f B A).card) := by
  have hcard : Fintype.card (CutAddress f A B) =
      2 ^ ((crossingSources f A B).card + (crossingSources f B A).card) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, Fintype.card_coe, pow_add]
  rw [← hcard]
  apply le_antisymm
  · rw [tensor_eq_mul f hAB]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · rw [← Matrix.rank_one (R := ℂ), ← submatrix_configurationOfBits f hAB]
    exact Matrix.rank_submatrix_le _ _ _

end TDCSG.PermutationWires
