/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6
-/
module

public import TDCSG.Physics.LossCirculationChannel
import Mathlib.Analysis.RCLike.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-!
# Packed route overlap in a common erased cell

Within a single cell of the loss apparatus each route has a single occupied
erased word. The two packed embeddings act as Kraus matrices after the route
is discarded. Their mixed Gram matrix records the cross-route matching.
-/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

namespace TDCSG.Physics.RouteOverlap

variable {X Y I P D : Type*}

/-- The unweighted loss branch of a route restricted to a common erased cell. -/
def write (kept : X → Y) : Matrix Y X ℂ :=
  LossCirculation.lossBranch (fun _ ↦ ()) kept ()

/-- On a common erased cell the occupied branch is just the packed embedding. -/
theorem lossBranch_of_constant {E : Type*} (lost : X → E) (kept : X → Y) (e : E)
    (h : ∀ x, lost x = e) : LossCirculation.lossBranch lost kept e = write kept := by
  classical
  ext y x
  simp [LossCirculation.lossBranch, write, h]

/-- The mixed Gram matrix of the two packed route embeddings. -/
def overlap [Fintype Y] (kept : Bool → X → Y) : Matrix X X ℂ :=
  (write (kept false))ᴴ * write (kept true)

theorem write_apply [DecidableEq Y] (kept : X → Y) (y : Y) (x : X) :
    write kept y x = if kept x = y then 1 else 0 := by
  classical
  simp [write, LossCirculation.lossBranch]

theorem write_gram [Fintype Y] [DecidableEq X] (kept : X → Y)
    (hk : Function.Injective kept) : (write kept)ᴴ * write kept = 1 := by
  simpa [write] using LossCirculation.lossBranch_gram (fun _ : X ↦ ()) kept
    (fun _ _ h ↦ hk (congrArg Prod.snd h)) ()

theorem overlap_apply [Fintype Y] [DecidableEq Y] (kept : Bool → X → Y) (x y : X) :
    overlap kept x y = if kept false x = kept true y then 1 else 0 := by
  classical
  simp only [overlap, Matrix.mul_apply, Matrix.conjTranspose_apply, write_apply]
  rw [Finset.sum_eq_single (kept false x)]
  · by_cases h : kept false x = kept true y <;> simp [h, eq_comm]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

/-- Exact hidden recovery on every logical matrix unit, using finite
families of encoder and decoder branches. -/
def Exact [Fintype P] [Fintype D] [Fintype X] [Fintype Y] [DecidableEq I]
    (kept : Bool → X → Y) (a : Bool → ℂ) (encode : P → Matrix X I ℂ)
    (decode : D → Matrix I Y ℂ) : Prop :=
  ∀ i j u v : I,
    ∑ b : D × Bool × P,
      (decode b.1 * (a b.2.1 • write (kept b.2.1)) * encode b.2.2) i j *
        conj ((decode b.1 * (a b.2.1 • write (kept b.2.1)) * encode b.2.2) u v) =
      if i = j ∧ u = v then 1 else 0

variable [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype P] [Fintype D]

/-- The erased effect of one route and the mixed Gram matrix both compress
to scalars on any nonzero branch of an exactly recoverable encoder. -/
theorem compression_of_exact [DecidableEq Y] (kept : Bool → X → Y)
    (hk : ∀ r, Function.Injective (kept r)) (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact kept a encode decode)
    (p : P) (hp : encode p ≠ 0) :
    ∃ c z : ℂ, c ≠ 0 ∧ (encode p)ᴴ * encode p = c • 1 ∧
      (encode p)ᴴ * overlap kept * encode p = z • 1 := by
  classical
  let A := encode p
  let W (r : Bool) := write (kept r) * A
  have hbranch (d : D) (r : Bool) : ∃ q : ℂ, decode d * W r = q • 1 := by
    obtain ⟨q, hq⟩ := LossCirculation.branch_scalar_of_identity _ h (d, r, p)
    refine ⟨(a r)⁻¹ * q, ?_⟩
    have hm : a r • (decode d * W r) = q • 1 := by
      simpa only [W, A, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_one_eq_diagonal] using hq
    calc
      decode d * W r = (a r)⁻¹ • (a r • (decode d * W r)) :=
        (inv_smul_smul₀ (ha r) _).symm
      _ = ((a r)⁻¹ * q) • 1 := by rw [hm, smul_smul]
  choose q hq using hbranch
  have hmixed (r s : Bool) :
      (W r)ᴴ * W s = (∑ d, conj (q d r) * q d s) • 1 := by
    calc
      _ = (W r)ᴴ * (∑ d, (decode d)ᴴ * decode d) * W s := by rw [complete, Matrix.mul_one]
      _ = ∑ d, (decode d * W r)ᴴ * (decode d * W s) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        simp [hq, Matrix.conjTranspose_smul, smul_smul, Finset.sum_smul, mul_comm]
  let c := ∑ d, conj (q d false) * q d false
  let z := ∑ d, conj (q d false) * q d true
  have hself := hmixed false false
  have hGram : (W false)ᴴ * W false = Aᴴ * A := by
    simp only [W, Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc ((write (kept false))ᴴ),
      write_gram _ (hk false), Matrix.one_mul]
  rw [hGram] at hself
  refine ⟨c, z, ?_, hself, ?_⟩
  · intro hc
    change Aᴴ * A = c • 1 at hself
    rw [hc, zero_smul] at hself
    exact hp (Matrix.conjTranspose_mul_self_eq_zero.mp hself)
  · simpa only [W, overlap, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hmixed false true

/-- A matrix with a nonzero scalar compression bounds the logical
dimension by its rank. -/
theorem card_le_of_scalar (A : Matrix X I ℂ) (T : Matrix X X ℂ)
    {c : ℂ} (hc : c ≠ 0) (h : Aᴴ * T * A = c • 1) :
    Fintype.card I ≤ T.rank := by
  classical
  have hRank := (Matrix.rank_mul_le_left (Aᴴ * T) A).trans (Matrix.rank_mul_le_right Aᴴ T)
  rw [h, Matrix.smul_one_eq_diagonal, Matrix.rank_diagonal] at hRank
  simpa [hc] using hRank

/-- Each nonzero scalar branch has full column rank. -/
theorem rank_encode_of_scalar (A : Matrix X I ℂ)
    {c : ℂ} (hc : c ≠ 0) (h : Aᴴ * A = c • 1) : A.rank = Fintype.card I := by
  classical
  have hRank := Matrix.rank_mul_le_right Aᴴ A
  rw [h, Matrix.smul_one_eq_diagonal, Matrix.rank_diagonal] at hRank
  refine (Matrix.rank_le_card_width A).antisymm ?_
  simpa [hc] using hRank

/-- The full cell bounds the logical dimension, including for arbitrary
finite encoder and decoder branch families. -/
theorem card_le_of_exact [DecidableEq Y] (kept : Bool → X → Y)
    (hk : ∀ r, Function.Injective (kept r)) (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact kept a encode decode) :
    Fintype.card I ≤ Fintype.card X := by
  obtain ⟨p, hp⟩ := present
  obtain ⟨c, _, hc, hA, _⟩ := compression_of_exact kept hk a ha encode decode complete h p hp
  rw [← rank_encode_of_scalar (encode p) hc hA]
  exact Matrix.rank_le_card_height _

omit [DecidableEq I] in
/-- Rank obstruction for a zero compression. Shifting the overlap by its
compressed scalar applies this inequality to an exactly correctable code. -/
theorem rank_add_twice_card_le_of_zero (A : Matrix X I ℂ) (T : Matrix X X ℂ)
    (hA : A.rank = Fintype.card I) (h : Aᴴ * T * A = 0) :
    T.rank + 2 * Fintype.card I ≤ 2 * Fintype.card X := by
  have h₁ := Matrix.rank_add_rank_le_card_of_mul_eq_zero (A := Aᴴ) (B := T * A)
    (by simpa only [Matrix.mul_assoc] using h)
  have h₂ := Matrix.rank_mul_ge T A
  rw [Matrix.rank_conjTranspose, hA] at h₁
  rw [hA] at h₂
  omega

omit [DecidableEq I] in
/-- A nonzero matrix has positive rank. -/
private theorem rank_pos_of_ne_zero (T : Matrix X X ℂ) (h : T ≠ 0) : 0 < T.rank := by
  refine Nat.pos_of_ne_zero fun hr ↦ h ?_
  have hrange := Submodule.finrank_eq_zero.mp hr
  have hlin : T.mulVecLin = 0 := LinearMap.range_eq_bot.mp hrange
  apply Matrix.mulVec_injective
  rw [← Matrix.mulVecLin_zero] at hlin
  exact congrArg (fun f : (X → ℂ) →ₗ[ℂ] (X → ℂ) ↦ (f : (X → ℂ) → (X → ℂ))) hlin

/-- A nonscalar mixed Gram matrix forces a strict loss of dimension,
regardless of the encoder and decoder branch counts. -/
theorem card_lt_of_nonscalar [DecidableEq X] [DecidableEq Y] (kept : Bool → X → Y)
    (hk : ∀ r, Function.Injective (kept r)) (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact kept a encode decode)
    (nonscalar : ∀ q : ℂ, overlap kept ≠ q • 1) : Fintype.card I < Fintype.card X := by
  obtain ⟨p, hp⟩ := present
  let A := encode p
  obtain ⟨c, z, hc, hA, hT⟩ := compression_of_exact kept hk a ha encode decode complete h p hp
  let T := overlap kept - (z / c) • 1
  have hzero : Aᴴ * T * A = 0 := by
    have hq : z / c * c = z := div_mul_cancel₀ _ hc
    change Aᴴ * (overlap kept - (z / c) • 1) * A = 0
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hT, hA, smul_smul, hq, sub_self]
  have hbound := rank_add_twice_card_le_of_zero A T (rank_encode_of_scalar A hc hA) hzero
  have hpos := rank_pos_of_ne_zero T (sub_ne_zero.mpr (nonscalar _))
  omega

omit [Fintype X] in
/-- One collision between distinct input rows rules out full-cell hidden
recovery, irrespective of any other overlaps. -/
theorem nonscalar_of_collision [DecidableEq X] (kept : Bool → X → Y)
    {x y : X} (hxy : x ≠ y) (hcollision : kept false x = kept true y) :
    ∀ q : ℂ, overlap kept ≠ q • 1 := by
  classical
  intro q he
  have h := congrArg (fun M : Matrix X X ℂ ↦ M x y) he
  simp [overlap_apply, hcollision, hxy] at h

omit [Fintype X] in
/-- A loop and a row outside the overlap also rule out full-cell hidden recovery. -/
theorem nonscalar_of_loop [DecidableEq X] (kept : Bool → X → Y)
    {x y : X} (hx : kept false x = kept true x) (hy : kept false y ≠ kept true y) :
    ∀ q : ℂ, overlap kept ≠ q • 1 := by
  classical
  intro q he
  have h₁ : 1 = q := by
    simpa [overlap_apply, hx] using congrArg (fun M : Matrix X X ℂ ↦ M x x) he
  have h₂ : 0 = q := by
    simpa [overlap_apply, hy] using congrArg (fun M : Matrix X X ℂ ↦ M y y) he
  exact one_ne_zero (h₁.trans h₂.symm)

omit [Fintype X] in
/-- The mixed Gram matrix is scalar exactly when the route images are
disjoint or the two packed embeddings coincide. -/
theorem scalar_overlap_iff [DecidableEq X] (kept : Bool → X → Y)
    (hk : Function.Injective (kept true)) :
    (∃ q : ℂ, overlap kept = q • 1) ↔
      Disjoint (Set.range (kept false)) (Set.range (kept true)) ∨ kept false = kept true := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    by_cases hd : Disjoint (Set.range (kept false)) (Set.range (kept true))
    · exact Or.inl hd
    · obtain ⟨r, ⟨x, hx⟩, ⟨y, hy⟩⟩ := Set.not_disjoint_iff.mp hd
      have hm := hx.trans hy.symm
      have he : x = y := by
        by_contra hne
        exact nonscalar_of_collision kept hne hm q hq
      subst y
      exact Or.inr (funext fun t ↦ by
        by_contra ht
        exact nonscalar_of_loop kept hm ht q hq)
  · rintro (hd | he)
    · refine ⟨0, ?_⟩
      ext x y
      have hne : kept false x ≠ kept true y := fun hm ↦
        Set.disjoint_left.mp hd ⟨x, rfl⟩ ⟨y, hm.symm⟩
      simp [overlap_apply, hne]
    · refine ⟨1, ?_⟩
      ext x y
      have hm : kept false x = kept true y ↔ x = y := by rw [he, hk.eq_iff]
      simp [overlap_apply, hm, Matrix.one_apply]

omit [Fintype Y] in
/-- Coordinate decoding when the packed routes are disjoint and each
route keeps distinct words within the common cell. -/
theorem decoded_of_disjoint (kept : Bool → X → Y) (hk : ∀ r, Function.Injective (kept r))
    (hd : Disjoint (Set.range (kept false)) (Set.range (kept true)))
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (ρ : Matrix X X ℂ) (x y : X) :
    (∑ r, HiddenLocation.packed a (fun _ _ ↦ ()) kept ρ (kept r x) (kept r y)) = ρ x y := by
  obtain ⟨routeOf, hroute⟩ := LossCirculation.exists_routeOf_of_disjoint kept hd
  apply HiddenLocation.decoded_eq_of_common a _ kept _ ha ρ x y (fun _ ↦ rfl)
  rintro ⟨r, v⟩ ⟨s, w⟩ he
  have hs : r = s := (hroute r v).symm.trans ((congrArg routeOf he).trans (hroute s w))
  subst s
  exact congrArg (Prod.mk r) (hk r he)

omit [Fintype X] [Fintype Y] in
/-- Removing the first endpoint of a unique crossing eliminates the
cross-route ambiguity for arbitrary superpositions of the remaining rows. -/
theorem disjoint_restriction_of_single {V : Type*} (kept : Bool → X → Y) (first last : X)
    (hm : ∀ x y, kept false x = kept true y → x = first ∧ y = last)
    (ι : V → X) (hι : ∀ v, ι v ≠ first) :
    Disjoint (Set.range (kept false ∘ ι)) (Set.range (kept true ∘ ι)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, he⟩
  exact hι u (hm (ι u) (ι v) he.symm).1

/-- A nilpotent overlap gives a path obstruction. In the zero-compression
case the Hermitian part bounds the null dimension, while any nonzero
compression has dimension at most half the cell. -/
theorem rank_add_twice_card_le_of_nilpotent [DecidableEq X] (A : Matrix X I ℂ)
    (T : Matrix X X ℂ) (hnil : IsNilpotent T) {c z : ℂ}
    (hc : c ≠ 0) (hA : Aᴴ * A = c • 1) (hT : Aᴴ * T * A = z • 1) :
    (T + Tᴴ).rank + 2 * Fintype.card I ≤ 2 * Fintype.card X := by
  have hRank := rank_encode_of_scalar A hc hA
  by_cases hz : z = 0
  · have hzero : Aᴴ * T * A = 0 := by simpa [hz] using hT
    have hstar := congrArg Matrix.conjTranspose hzero
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at hstar
    apply rank_add_twice_card_le_of_zero _ _ hRank
    rw [Matrix.mul_add, Matrix.add_mul, hzero, hstar, add_zero]
  · let q := z / c
    have hq : q ≠ 0 := div_ne_zero hz hc
    have hs : T - q • 1 = q • (q⁻¹ • T - 1) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hq, one_smul]
    have hr : (T - q • 1).rank = Fintype.card X := by
      rw [hs, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hq)]
      exact Matrix.rank_of_isUnit _ (hnil.smul q⁻¹).isUnit_sub_one
    have hzero : Aᴴ * (T - q • 1) * A = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hT, hA, smul_smul, div_mul_cancel₀ z hc, sub_self]
    have hbound := rank_add_twice_card_le_of_zero A _ hRank hzero
    rw [hr] at hbound
    have hpart := Matrix.rank_le_card_width (T + Tᴴ)
    omega

/-- The two rank bounds for a compression of an overlap to a scalar.
The maximum is needed because the scalar may coincide with one eigenvalue. -/
theorem card_le_max_rank [DecidableEq X] (A : Matrix X I ℂ) (T : Matrix X X ℂ) {c z : ℂ}
    (hc : c ≠ 0) (hA : Aᴴ * A = c • 1) (hT : Aᴴ * T * A = z • 1) :
    Fintype.card I ≤ max (1 + T).rank (1 - T).rank := by
  classical
  by_cases hp : c + z = 0
  · have hn : c - z ≠ 0 := by intro h; apply hc; linear_combination (hp + h) / 2
    apply le_trans (card_le_of_scalar A (1 - T) hn _) (le_max_right _ _)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hA, hT, sub_smul]
  · apply le_trans (card_le_of_scalar A (1 + T) hp _) (le_max_left _ _)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hA, hT, add_smul]

omit [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype P] [Fintype D] in
/-- A deterministic route label exists on the packed basis precisely when
the two images are disjoint. -/
theorem exists_routeOf_iff (kept : Bool → X → Y) :
    (∃ routeOf : Y → Bool, ∀ r x, routeOf (kept r x) = r) ↔
      Disjoint (Set.range (kept false)) (Set.range (kept true)) := by
  refine ⟨?_, LossCirculation.exists_routeOf_of_disjoint kept⟩
  rintro ⟨routeOf, h⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  exact Bool.false_ne_true ((h false x).symm.trans ((congrArg routeOf he).symm.trans (h true y)))

omit [Fintype Y] [Fintype I] [DecidableEq I] [Fintype P] [Fintype D] in
/-- Both route orders preserve every matrix entry when the route is supplied. -/
theorem flagged_entries (kept : Bool → X → Y)
    (hk : ∀ r, Function.Injective (kept r)) (a : Bool → ℂ) (ρ : Matrix X X ℂ)
    (r : Bool) (x y : X) :
    LossCirculation.flagged a (fun _ _ ↦ ()) kept ρ (r, kept r x) (r, kept r y) =
      a r * conj (a r) * ρ x y := by
  classical
  simpa [LossCirculation.flagged] using
    HiddenLocation.coherent_on_image a (fun _ _ ↦ ()) kept hk ρ r r x y

end TDCSG.Physics.RouteOverlap
