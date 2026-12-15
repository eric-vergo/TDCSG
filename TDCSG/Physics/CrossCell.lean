/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RouteOverlapRecovery
import Mathlib.Tactic

/-!
# Packed loss on multiple erased cells

The environment records a route and its erased word. The receiver receives
only the packed survivor label, or that label together with the route.
-/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

namespace TDCSG.Physics.CrossCell

variable {X Y E I P D : Type*}
variable [Fintype X] [Fintype Y] [Fintype E] [Fintype P] [Fintype D] [DecidableEq I]

/-- Exact recovery through the full finite loss channel, tested on all
logical matrix units, including the off-diagonal units. -/
def Exact (lost : Bool → X → E) (kept : Bool → X → Y) (a : Bool → ℂ)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ) : Prop :=
  ∀ i j u v : I,
    ∑ b : D × (Bool × E) × P,
      (decode b.1 * (a b.2.1.1 • LossCirculation.lossBranch
        (lost b.2.1.1) (kept b.2.1.1) b.2.1.2) * encode b.2.2) i j *
      conj ((decode b.1 * (a b.2.1.1 • LossCirculation.lossBranch
        (lost b.2.1.1) (kept b.2.1.1) b.2.1.2) * encode b.2.2) u v) =
      if i = j ∧ u = v then 1 else 0

omit [Fintype Y] [Fintype E] in
/-- Restricting to coordinates in an erased cell factors every noise
branch through the corresponding single-cell channel. -/
theorem lossBranch_mul_write {C : Type*} (lost : X → E) (kept : X → Y) (ι : C → X)
    (e : E) :
    LossCirculation.lossBranch lost kept e * RouteOverlap.write ι =
      LossCirculation.lossBranch (lost ∘ ι) (kept ∘ ι) e := by
  classical
  ext y i
  rw [Matrix.mul_apply, Finset.sum_eq_single (ι i)]
  · simp [RouteOverlap.write_apply, LossCirculation.lossBranch]
  · intro x _ hx
    simp [RouteOverlap.write_apply, Ne.symm hx]
  · simp

/-- An exact single-cell circuit extends along its coordinate inclusion
to the full multicell channel. The decoder and its completeness are unchanged. -/
theorem exact_on_cell_iff {C : Type*} [Fintype C] (lost : Bool → X → E)
    (kept : Bool → X → Y) (ι : C → X) (e : Bool → E)
    (he : ∀ r i, lost r (ι i) = e r) (a : Bool → ℂ)
    (encode : P → Matrix C I ℂ) (decode : D → Matrix I Y ℂ) :
    Exact lost kept a (fun p ↦ RouteOverlap.write ι * encode p) decode ↔
      RouteOverlap.Exact (fun r ↦ kept r ∘ ι) a encode decode := by
  classical
  have hb (r : Bool) (f : E) :
      LossCirculation.lossBranch (lost r) (kept r) f * RouteOverlap.write ι =
        if f = e r then RouteOverlap.write (kept r ∘ ι) else 0 := by
    rw [lossBranch_mul_write]
    split_ifs with hf
    · subst f
      exact RouteOverlap.lossBranch_of_constant _ _ _ (he r)
    · ext y i
      simp [LossCirculation.lossBranch, he, Ne.symm hf]
  have hnoise (d : D) (r : Bool) (f : E) (p : P) :
      decode d * (a r • LossCirculation.lossBranch (lost r) (kept r) f) *
        (RouteOverlap.write ι * encode p) =
      if f = e r then decode d * (a r • RouteOverlap.write (kept r ∘ ι)) * encode p
      else 0 := by
    rw [Matrix.mul_assoc (decode d), Matrix.smul_mul, ← Matrix.mul_assoc
      (LossCirculation.lossBranch (lost r) (kept r) f), hb]
    split_ifs <;> simp [Matrix.mul_assoc, Matrix.smul_mul]
  unfold Exact RouteOverlap.Exact
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun u ↦
    forall_congr' fun v ↦ ?_
  apply Iff.of_eq
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (e r)]
  · simp only [hnoise, eq_self, ite_true]
  · intro f _ hf
    simp only [hnoise, ite_eq_right hf, Matrix.zero_apply, map_zero, mul_zero,
      Finset.sum_const_zero]
  · simp

variable [Fintype I] [DecidableEq Y] [DecidableEq E]

/-- A small erased fibre cannot carry any rows of an exactly recoverable
encoder whose logical dimension exceeds the size of that fibre. -/
theorem row_eq_zero_of_small_fibre (lost : Bool → X → E) (kept : Bool → X → Y)
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (h : Exact lost kept a encode decode) (r : Bool) (x : X)
    (hk : Function.Injective fun y ↦ (lost r y, kept r y))
    (small : Fintype.card {y // lost r y = lost r x} < Fintype.card I) :
    ∀ p i, encode p x i = 0 := by
  classical
  intro p i
  let N := a r • LossCirculation.lossBranch (lost r) (kept r) (lost r x)
  obtain ⟨c, hc⟩ := LossCirculation.compress_scalar_of_decoders (encode p) N decode complete
    (fun d ↦ LossCirculation.branch_scalar_of_identity _ h (d, (r, lost r x), p))
  have hGram : (N * encode p)ᴴ * (N * encode p) = c • 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.smul_one_eq_diagonal] using hc
  let C := {y // lost r y = lost r x}
  let W : Matrix Y C ℂ := RouteOverlap.write (kept r ∘ Subtype.val)
  let A : Matrix C I ℂ := (encode p).submatrix Subtype.val id
  have hfactor : N * encode p = (a r • W) * A := by
    dsimp only [N]
    rw [Matrix.smul_mul, Matrix.smul_mul]
    congr 1
    ext z j
    simp only [Matrix.mul_apply, W, A, LossCirculation.lossBranch, Matrix.of_apply,
      Matrix.submatrix_apply, id_eq, RouteOverlap.write_apply, Function.comp_apply]
    rw [← Finset.sum_subtype (p := fun y ↦ lost r y = lost r x)
      (Finset.univ.filter fun y ↦ lost r y = lost r x) (by simp)
      (fun y ↦ (if kept r y = z then 1 else 0) * encode p y j)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : lost r y = lost r x <;> simp [hy]
  have hzero : N * encode p = 0 := by
    by_contra hn
    have hne : c ≠ 0 := by
      intro he
      rw [he, zero_smul] at hGram
      exact hn (Matrix.conjTranspose_mul_self_eq_zero.mp hGram)
    have hrank := RouteOverlap.rank_encode_of_scalar (N * encode p) hne hGram
    rw [hfactor] at hrank
    exact (not_le_of_gt small) (hrank ▸
      (Matrix.rank_mul_le_left (a r • W) A).trans (Matrix.rank_le_card_width _))
  have hi := congrArg (fun M : Matrix Y I ℂ ↦ M (kept r x) i) hzero
  change (N * encode p) (kept r x) i = 0 at hi
  dsimp only [N] at hi
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hi
  have hz := (mul_eq_zero.mp hi).resolve_left (ha r)
  rw [Matrix.mul_apply, Finset.sum_eq_single x] at hz
  · simpa [LossCirculation.lossBranch] using hz
  · intro y _ hy
    have hne : ¬(lost r y = lost r x ∧ kept r y = kept r x) :=
      fun he ↦ hy (hk (Prod.ext he.1 he.2))
    simp [LossCirculation.lossBranch, hne]
  · simp

/-- If every outside row has a small erased fibre on some route, a code
above that size is supported on the distinguished common cell. -/
theorem restrict_of_small_fibres {C : Type*} [Fintype C]
    (lost : Bool → X → E) (kept : Bool → X → Y) (ι : C → X) (hι : Function.Injective ι)
    (e : Bool → E) (he : ∀ r i, lost r (ι i) = e r) (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (hk : ∀ r, Function.Injective fun y ↦ (lost r y, kept r y))
    (small : ∀ x ∉ Set.range ι, ∃ r, Fintype.card {y // lost r y = lost r x} < Fintype.card I)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact lost kept a encode decode) :
    (∀ p, encode p = RouteOverlap.write ι * (encode p).submatrix ι id) ∧
      RouteOverlap.Exact (fun r ↦ kept r ∘ ι) a (fun p ↦ (encode p).submatrix ι id) decode := by
  classical
  have hfactor (p : P) : encode p = RouteOverlap.write ι * (encode p).submatrix ι id := by
    ext x i
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hx
      rw [Finset.sum_eq_single j]
      · simp [RouteOverlap.write_apply]
      · intro k _ hk'
        simp [RouteOverlap.write_apply, hι.ne hk']
      · simp
    · obtain ⟨r, hr⟩ := small x hx
      rw [row_eq_zero_of_small_fibre lost kept a ha encode decode complete h r x (hk r) hr p i]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hj : ι j ≠ x := fun h ↦ hx ⟨j, h⟩
      simp [RouteOverlap.write_apply, hj]
  refine ⟨hfactor, (exact_on_cell_iff lost kept ι e he a _ decode).mp ?_⟩
  simpa only [← hfactor] using h

/-- Involutive repacking on a large cell bounds the full channel when
each outside row belongs to a small fibre of one of the routes. -/
theorem card_le_of_involution {C J : Type*} [Finite C] [Fintype J]
    (lost : Bool → X → E) (kept : Bool → X → Y) (ι : C → X) (hι : Function.Injective ι)
    (e : Bool → E) (he : ∀ r i, lost r (ι i) = e r)
    (hsplit : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x))
    (hk : ∀ r, Function.Injective (kept r ∘ ι))
    (small : ∀ x ∉ Set.range ι, ∃ r, Fintype.card {y // lost r y = lost r x} ≤ Fintype.card J)
    (f : C → C) (hf : Function.Involutive f) (halign : ∀ x, kept false (ι x) = kept true (ι (f x)))
    (label : C → J) (rep : J → C) (hrep : ∀ x, rep (label x) = x ∨ rep (label x) = f x)
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact lost kept a encode decode) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  let := Fintype.ofFinite C
  by_contra! hn
  obtain ⟨hfactor, hexact⟩ :=
    restrict_of_small_fibres lost kept ι hι e he a ha
      hsplit
      (fun x hx ↦ (small x hx).imp fun _ hs ↦ hs.trans_lt hn) encode decode complete h
  obtain ⟨p, hp⟩ := present
  have hne : (encode p).submatrix ι id ≠ 0 := by
    intro hz
    exact hp (by rw [hfactor p, hz, Matrix.mul_zero])
  exact (not_le_of_gt hn) (RouteOverlap.card_le_of_involution (fun r ↦ kept r ∘ ι)
    hk f hf halign label rep hrep a ha _ ⟨p, hne⟩ decode complete hexact)

/-- For injective packings on the distinguished common cell, that cell bounds
capacity whenever every outside row has a fibre no larger than the cell.
The bound also applies with a supplied route flag by using tagged packings. -/
theorem card_le_of_large_cell {C : Type*} [Fintype C]
    (lost : Bool → X → E) (kept : Bool → X → Y) (ι : C → X) (hι : Function.Injective ι)
    (e : Bool → E) (he : ∀ r i, lost r (ι i) = e r)
    (hsplit : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x))
    (hk : ∀ r, Function.Injective (kept r ∘ ι))
    (small : ∀ x ∉ Set.range ι, ∃ r, Fintype.card {y // lost r y = lost r x} ≤ Fintype.card C)
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact lost kept a encode decode) :
    Fintype.card I ≤ Fintype.card C := by
  classical
  by_contra! hn
  obtain ⟨hfactor, hexact⟩ :=
    restrict_of_small_fibres lost kept ι hι e he a ha
      hsplit
      (fun x hx ↦ (small x hx).imp fun _ hs ↦ hs.trans_lt hn) encode decode complete h
  obtain ⟨p, hp⟩ := present
  have hne : (encode p).submatrix ι id ≠ 0 := by
    intro hz
    exact hp (by rw [hfactor p, hz, Matrix.mul_zero])
  exact (not_le_of_gt hn) (RouteOverlap.card_le_of_exact (fun r ↦ kept r ∘ ι)
    hk a ha _ ⟨p, hne⟩ decode complete hexact)

omit [Fintype X] [Fintype E] [Fintype I] [Fintype P] [Fintype D] [DecidableEq I] [DecidableEq E] in
/-- A coherent basis-state copy of a route or cell label is possible exactly
when the label factors through the packed output. -/
theorem coherent_copy_iff {L : Type*} [Fintype L] (kept : Bool → X → Y)
    (label : Bool → X → L) :
    (∃ V : Matrix (L × Y) Y ℂ, Vᴴ * V = 1 ∧
      ∀ r, V * RouteOverlap.write (kept r) =
        RouteOverlap.write (fun x ↦ (label r x, kept r x))) ↔
    ∃ get : Y → L, ∀ r x, get (kept r x) = label r x := by
  classical
  constructor
  · rintro ⟨V, hIso, hV⟩
    by_cases hL : Nonempty L
    · let l₀ := Classical.choice hL
      let get (y : Y) := if h : ∃ l, V (l, y) y = 1 then Classical.choose h else l₀
      have hV' (r : Bool) (x : X) (l : L) :
          V (l, kept r x) (kept r x) = if label r x = l then 1 else 0 := by
        have h := congrArg (fun M : Matrix (L × Y) X ℂ ↦ M (l, kept r x) x) (hV r)
        change (V * RouteOverlap.write (kept r)) (l, kept r x) x =
          RouteOverlap.write (fun x ↦ (label r x, kept r x)) (l, kept r x) x at h
        rw [Matrix.mul_apply, Finset.sum_eq_single (kept r x)] at h
        · simpa [RouteOverlap.write_apply] using h
        · intro y _ hy
          simp [RouteOverlap.write_apply, Ne.symm hy]
        · simp
      refine ⟨get, fun r x ↦ ?_⟩
      have hex : ∃ l, V (l, kept r x) (kept r x) = 1 := ⟨label r x, by simp [hV']⟩
      dsimp only [get]
      rw [dite_eq_left hex]
      have h := Classical.choose_spec hex
      rw [hV'] at h
      by_contra hn
      simp [Ne.symm hn] at h
    · have hempty : IsEmpty X := ⟨fun x ↦ hL ⟨label false x⟩⟩
      -- With no labels, an isometry can exist only on an empty receiver.
      have hY : IsEmpty Y := ⟨fun y ↦ by
        have h := congrArg (fun M : Matrix Y Y ℂ ↦ M y y) hIso
        have : IsEmpty (L × Y) := ⟨fun p ↦ hL ⟨p.1⟩⟩
        simp [Matrix.mul_apply] at h⟩
      exact ⟨fun y ↦ isEmptyElim y, fun _ x ↦ isEmptyElim x⟩
  · rintro ⟨get, hget⟩
    let tag (y : Y) := (get y, y)
    refine ⟨RouteOverlap.write tag, RouteOverlap.write_gram tag
      (fun _ _ h ↦ congrArg Prod.snd h), ?_⟩
    intro r
    rw [← RouteOverlap.write_comp]
    congr 1
    funext x
    exact Prod.ext (hget r x) rfl

omit [Fintype Y] [Fintype I] [Fintype P] [Fintype D] [DecidableEq I] [DecidableEq Y]
  [DecidableEq E] in
/-- The branch family in `Exact` gives the actual packed loss output
on each physical matrix unit. -/
theorem packed_single_eq_branches [DecidableEq X] (lost : Bool → X → E)
    (kept : Bool → X → Y) (a : Bool → ℂ) (x t : X) (y z : Y) :
    HiddenLocation.packed a lost kept (Matrix.single x t 1) y z =
      ∑ b : Bool × E,
        (a b.1 • LossCirculation.lossBranch (lost b.1) (kept b.1) b.2) y x *
        conj ((a b.1 • LossCirculation.lossBranch (lost b.1) (kept b.1) b.2) z t) := by
  classical
  rw [HiddenLocation.packed, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp only [HiddenLocation.coherent, Matrix.of_apply]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single (lost r x)]
  · rw [Finset.sum_eq_single t]
    · by_cases he : lost r x = lost r t
      · by_cases hx : kept r x = y <;> by_cases ht : kept r t = z <;>
          simp [LossCirculation.lossBranch, Matrix.smul_apply, hx, ht, he]
      · simp [LossCirculation.lossBranch, Matrix.smul_apply, he, Ne.symm he]
    · intro v _ hv
      by_cases h : lost r x = lost r v ∧ kept r x = y ∧ kept r v = z <;>
        simp [h, Ne.symm hv]
    · simp
  · intro e _ he
    simp [LossCirculation.lossBranch, Ne.symm he]
  · simp
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : lost r u = lost r v ∧ kept r u = y ∧ kept r v = z <;>
      simp [h, Ne.symm hu]
  · simp

omit [Fintype Y] [Fintype E] [Fintype I] [Fintype P] [Fintype D] [DecidableEq I]
  [DecidableEq Y] in
/-- On a reflected packing, the two routes contribute separately to each
packed entry. Either route can preserve an off-diagonal entry on its own. -/
theorem packed_of_reflection (lost : Bool → X → E) (kept : Bool → X → Y)
    (f : X → X) (halign : ∀ x, kept false x = kept true (f x))
    (hk : ∀ r, Function.Injective (kept r)) (a : Bool → ℂ) (ρ : Matrix X X ℂ) (x y : X) :
    HiddenLocation.packed a lost kept ρ (kept false x) (kept false y) =
      (if lost false x = lost false y then a false * conj (a false) * ρ x y else 0) +
      (if lost true (f x) = lost true (f y) then
        a true * conj (a true) * ρ (f x) (f y) else 0) := by
  rw [HiddenLocation.packed, Fintype.sum_bool,
    HiddenLocation.coherent_on_image _ _ _ hk, halign x, halign y,
    HiddenLocation.coherent_on_image _ _ _ hk]
  exact add_comm _ _

end TDCSG.Physics.CrossCell
