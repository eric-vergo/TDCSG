/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Rectangle
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Complementary recovery with nonorthogonal readouts

Logical coordinates index occupied products. Restriction is tested coefficient by
coefficient in the independent opposite bank. Adjoint is taken in the actual local
inner product. The logical basis need not be orthonormal.
-/

@[expose] public section

noncomputable section

open Matrix Submodule
open scoped InnerProductSpace TensorProduct

namespace TDCSG.Physics.Holography.Oblique

open Rectangle

variable {A B H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  (S : A → B → Prop) (u : A → H) (v : B → K)

open Classical in
/-- The coefficient of the second label `b` in an occupied product. -/
def slice (b : B) (x : Edge S) : H :=
  if x.val.2 = b then u x.val.1 else 0

/-- The first-side subspace carried by a column. -/
def column (b : B) : Submodule ℂ H := span ℂ (Set.range (slice S u b))

/-- A used label absent from a column is orthogonal to that entire column.
For rectangular support these are exactly the cross-block orthogonality tests. -/
def Separated : Prop :=
  ∀ ⦃a b d⦄, S a b → ¬ S a d → u a ∈ (column S u d)ᗮ

section

variable [Fintype (Edge S)]

/-- On every occupied product, the physical action has precisely the specified
logical coefficients. Independence of the opposite labels permits testing one at a time. -/
def Restricts (T : H →ₗ[ℂ] H) (O : Matrix (Edge S) (Edge S) ℂ) : Prop :=
  ∀ b x, T (slice S u b x) = ∑ y, O y x • slice S u b y

/-- Both the physical operator and its physical adjoint restrict to the code. -/
def left : Set (Matrix (Edge S) (Edge S) ℂ) :=
  {O | ∃ T P, Restricts S u T O ∧ Restricts S u (LinearMap.adjoint T) P}

variable [Fintype (Edge (Function.swap S))]

/-- The same test on the other side, with logical coordinates exchanged. -/
def right : Set (Matrix (Edge S) (Edge S) ℂ) :=
  {O | reindex (swapEdge S) (swapEdge S) O ∈ left (Function.swap S) v}

/-- Each local algebra is the other's commutant in all logical endomorphisms. -/
def Complementary : Prop :=
  right S v = commutant (left S u) ∧ left S u = commutant (right S v)

end

section Coordinates

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [FiniteDimensional ℂ H] in
private theorem extend (hu : LinearIndependent ℂ u) (w : A → W) :
    ∃ T : H →ₗ[ℂ] W, ∀ a, T (u a) = w a := by
  obtain ⟨T, hT⟩ := ((Module.Basis.span hu).constr ℂ w).exists_extend
  refine ⟨T, fun a ↦ ?_⟩
  have h := (LinearMap.congr_fun hT ((Module.Basis.span hu) a)).trans
    ((Module.Basis.span hu).constr_basis ℂ w a)
  simpa only [Module.Basis.span_apply, LinearMap.comp_apply, coe_subtype] using h

open Classical in
/-- A linear functional reading one local coefficient. -/
private def coord (hu : LinearIndependent ℂ u) (a : A) : H →ₗ[ℂ] ℂ :=
  (extend u hu (fun c ↦ if c = a then (1 : ℂ) else 0)).choose

open Classical in
omit [FiniteDimensional ℂ H] in
private theorem coord_apply (hu : LinearIndependent ℂ u) (a c : A) :
    coord u hu a (u c) = if c = a then 1 else 0 :=
  (extend u hu (fun i ↦ if i = a then (1 : ℂ) else 0)).choose_spec c

omit [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] in
private theorem slice_self (x : Edge S) : slice S u x.val.2 x = u x.val.1 := by
  simp [slice]

omit [FiniteDimensional ℂ H] in
private theorem mem_column {a : A} {b : B} (h : S a b) : u a ∈ column S u b :=
  subset_span ⟨⟨(a, b), h⟩, slice_self S u _⟩

omit [FiniteDimensional ℂ H] in
private theorem column_le {b : B} {V : Submodule ℂ H}
    (h : ∀ a, S a b → u a ∈ V) : column S u b ≤ V := by
  apply span_le.mpr
  rintro _ ⟨x, rfl⟩
  unfold slice
  split
  next e => exact h _ (e ▸ x.property)
  next => exact V.zero_mem

omit [FiniteDimensional ℂ H] in
private theorem coord_zero (hu : LinearIndependent ℂ u) {a : A} {b : B}
    (h : ¬ S a b) {z : H} (hz : z ∈ column S u b) : coord u hu a z = 0 := by
  have hc : column S u b ≤ LinearMap.ker (coord u hu a) := by
    apply column_le
    intro c hc
    rw [LinearMap.mem_ker, coord_apply, ite_eq_right (show c ≠ a from fun e ↦ h (e ▸ hc))]
  exact hc hz

variable [Fintype (Edge S)]

omit [FiniteDimensional ℂ H] in
private theorem read_entry (hu : LinearIndependent ℂ u) (O : Matrix (Edge S) (Edge S) ℂ)
    (y x : Edge S) :
    coord u hu y.val.1 (∑ z, O z x • slice S u y.val.2 z) = O y x := by
  classical
  rw [map_sum, Finset.sum_eq_single y]
  · simp [slice_self, coord_apply]
  · intro z _ hz
    by_cases h : z.val.2 = y.val.2
    · have hn : z.val.1 ≠ y.val.1 := fun e ↦ hz (Subtype.ext (Prod.ext e h))
      simp [slice, h, coord_apply, hn]
    · simp [slice, h]
  · simp

omit [FiniteDimensional ℂ H] in
private theorem exists_restriction (F : H →ₗ[ℂ] H)
    (hF : ∀ b z, z ∈ column S u b → F z ∈ column S u b) :
    ∃ O, Restricts S u F O := by
  classical
  have h (x : Edge S) := (mem_span_range_iff_exists_fun ℂ).mp
    (hF x.val.2 _ (mem_column S u x.property))
  choose f hf using h
  refine ⟨of fun y x ↦ if y.val.2 = x.val.2 then f x y else 0, ?_⟩
  intro b x
  by_cases hb : x.val.2 = b
  · subst b
    rw [slice_self, ← hf x]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases e : y.val.2 = x.val.2 <;> simp [slice, e]
  · rw [show slice S u b x = 0 by simp [slice, hb], map_zero]
    symm
    apply Finset.sum_eq_zero
    intro y _
    by_cases e : y.val.2 = x.val.2 <;> simp [slice, e, hb]

omit [FiniteDimensional ℂ H] in
private theorem preserves {T : H →ₗ[ℂ] H} {O : Matrix (Edge S) (Edge S) ℂ}
    (h : Restricts S u T O) (b : B) (z : H) (hz : z ∈ column S u b) :
    T z ∈ column S u b := by
  suffices column S u b ≤ (column S u b).comap T from this hz
  apply span_le.mpr
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, mem_comap, h]
  exact sum_mem fun y _ ↦ smul_mem _ _ (subset_span (Set.mem_range_self y))

end Coordinates

section Products

/-- Occupied physical products. -/
def record (x : Edge S) : H ⊗[ℂ] K := u x.val.1 ⊗ₜ[ℂ] v x.val.2

/-- The physical code carries the subspace inner product. -/
def code : Submodule ℂ (H ⊗[ℂ] K) := span ℂ (Set.range (record S u v))

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
/-- The products form a basis of their span, without an orthonormality assumption. -/
theorem independent_record [Finite (Edge S)]
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (record S u v) := by
  classical
  let _ := Fintype.ofFinite (Edge S)
  apply Fintype.linearIndependent_iff.mpr
  intro f h x
  let L := coord u hu x.val.1 ∘ₗ (TensorProduct.rid ℂ H).toLinearMap ∘ₗ
    (coord v hv x.val.2).lTensor H
  have he := congrArg L h
  rw [map_sum, map_zero, Finset.sum_eq_single x] at he
  · simpa [L, record, coord_apply] using he
  · intro y _ hy
    by_cases e : y.val.1 = x.val.1
    · have hn : y.val.2 ≠ x.val.2 := fun hxy ↦ hy (Subtype.ext (Prod.ext e hxy))
      simp [L, record, coord_apply, hn]
    · by_cases e' : y.val.2 = x.val.2 <;> simp [L, record, coord_apply, e, e']
  · simp

variable [Fintype (Edge S)]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
/-- The slice equations are exactly physical restriction of `T ⊗ I` to the product span. -/
theorem restricts_iff_tensor [Finite B] (hv : LinearIndependent ℂ v) (T : H →ₗ[ℂ] H)
    (O : Matrix (Edge S) (Edge S) ℂ) :
    Restricts S u T O ↔ ∀ x, TensorProduct.map T LinearMap.id (record S u v x) =
      ∑ y, O y x • record S u v y := by
  classical
  let _ := Fintype.ofFinite B
  constructor
  · intro h x
    have e (L : H →ₗ[ℂ] H) (y : Edge S) :
        TensorProduct.map L LinearMap.id (record S u v y) =
          ∑ b, L (slice S u b y) ⊗ₜ[ℂ] v b := by
      rw [Finset.sum_eq_single y.val.2]
      · simp [record, slice_self]
      · intro b _ hb
        simp [slice, Ne.symm hb]
      · simp
    rw [e]
    simp_rw [h _ _, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.smul_sum]
    have ey := e LinearMap.id y
    simp only [record, TensorProduct.map_tmul, LinearMap.id_apply] at ey
    rw [← ey]
    rfl
  · intro h b x
    let L := (TensorProduct.rid ℂ H).toLinearMap ∘ₗ (coord v hv b).lTensor H
    have e (w : H) (c : B) : L (w ⊗ₜ[ℂ] v c) = if c = b then w else 0 := by
      by_cases hc : c = b <;> simp [L, coord_apply, hc]
    have he := congrArg L (h x)
    simp only [record, TensorProduct.map_tmul, LinearMap.id_apply, map_sum, map_smul, e] at he
    simpa only [slice, apply_ite T, map_zero] using he

end Products

section Necessity

private theorem commute_projection (V : Submodule ℂ H) (T : H →ₗ[ℂ] H)
    (h : ∀ z ∈ V, T z ∈ V) (h' : ∀ z ∈ V, LinearMap.adjoint T z ∈ V) (z : H) :
    V.starProjection (T z) = T (V.starProjection z) := by
  apply eq_starProjection_of_mem_of_inner_eq_zero (h _ (V.starProjection_apply_mem _))
  intro w hw
  rw [← map_sub, ← LinearMap.adjoint_inner_right]
  exact starProjection_inner_eq_zero _ _ (h' w hw)

variable [Fintype (Edge S)]

omit [FiniteDimensional ℂ H] in
private theorem entry (hu : LinearIndependent ℂ u) {T : H →ₗ[ℂ] H}
    {O : Matrix (Edge S) (Edge S) ℂ} (h : Restricts S u T O) (y x : Edge S) :
    O y x = coord u hu y.val.1 (T (slice S u y.val.2 x)) := by
  rw [h, read_entry]

omit [FiniteDimensional ℂ H] in
private theorem fixes (hu : LinearIndependent ℂ u) {T : H →ₗ[ℂ] H}
    {O : Matrix (Edge S) (Edge S) ℂ} (h : Restricts S u T O) (y x : Edge S)
    (hn : x.val.2 ≠ y.val.2) : O y x = 0 := by
  rw [entry S u hu h]
  simp [slice, hn]

variable [Fintype (Edge (Function.swap S))]

/-- Every diagonal test on first labels commutes with the second bank. Its physical
realization must commute with the orthogonal projection onto every column. -/
theorem separated_of_left_eq (hv : LinearIndependent ℂ v)
    (he : left S u = commutant (right S v)) : Separated S u := by
  classical
  intro a b d hab had
  let f (c : A) : ℂ := if c = a then 1 else 0
  let D := diagonal fun x : Edge S ↦ f x.val.1
  have hD : D ∈ left S u := by
    rw [he]
    rintro O ⟨T, P, h, -⟩
    ext y x
    rw [diagonal_mul, mul_diagonal]
    by_cases e : x.val.1 = y.val.1
    · rw [e, mul_comm]
    · have hz : O y x = 0 :=
        fixes (Function.swap S) v hv h (swapEdge S y) (swapEdge S x) e
      rw [hz, zero_mul, mul_zero]
  obtain ⟨T, P, h, h'⟩ := hD
  have ht (x : Edge S) : T (u x.val.1) = f x.val.1 • u x.val.1 := by
    have e := h x.val.2 x
    rw [Finset.sum_eq_single x] at e
    · simpa [D, slice_self] using e
    · intro y _ hy
      simp [D, hy]
    · simp
  have ha : T (u a) = u a := by simpa [f] using ht ⟨(a, b), hab⟩
  have hk : column S u d ≤ LinearMap.ker T := by
    apply column_le
    intro c hc
    have hn : c ≠ a := fun e ↦ had (e ▸ hc)
    rw [LinearMap.mem_ker]
    simpa [f, hn] using ht ⟨(c, d), hc⟩
  have hp := commute_projection _ T (preserves S u h d) (preserves S u h' d) (u a)
  rw [ha, LinearMap.mem_ker.mp (hk ((column S u d).starProjection_apply_mem (u a)))] at hp
  exact orthogonalProjectionOnto_eq_zero_iff.mp (Subtype.ext hp)

end Necessity

section Reduction

open Classical in
private theorem project_label (hs : Separated S u) {a : A} {b : B} (hab : S a b) (d : B) :
    (column S u d).starProjection (u a) = if S a d then u a else 0 := by
  split
  next h => exact starProjection_eq_self_iff.mpr (mem_column S u h)
  next h =>
    rw [starProjection_apply, orthogonalProjectionOnto_eq_zero_iff.mpr (hs hab h), coe_zero]

/-- Span of the used labels only. -/
private def used : Submodule ℂ H := span ℂ (Set.range (fun x : Edge S ↦ u x.val.1))

omit [FiniteDimensional ℂ H] in
private theorem mem_used (x : Edge S) : u x.val.1 ∈ used S u :=
  subset_span (Set.mem_range_self x)

omit [FiniteDimensional ℂ H] in
private theorem column_le_used (b : B) : column S u b ≤ used S u :=
  column_le S u fun a h ↦ mem_used S u ⟨(a, b), h⟩

open Classical in
private theorem project_coord (hu : LinearIndependent ℂ u) (hs : Separated S u)
    (a : A) (d : B) {z : H} (hz : z ∈ used S u) :
    coord u hu a ((column S u d).starProjection z) =
      if S a d then coord u hu a z else 0 := by
  by_cases h : S a d
  · rw [ite_eq_left h]
    induction hz using span_induction with
    | mem _ hx =>
      obtain ⟨x, rfl⟩ := hx
      rw [project_label S u hs x.property d]
      by_cases hd : S x.val.1 d
      · rw [ite_eq_left hd]
      · have hn : x.val.1 ≠ a := fun e ↦ hd (e.symm ▸ h)
        simp [hd, coord_apply, hn]
    | zero => simp
    | add _ _ _ _ hx hy => simp only [map_add, hx, hy]
    | smul _ _ _ hx => simp only [map_smul, hx]
  · rw [ite_eq_right h]
    exact coord_zero S u hu h (starProjection_apply_mem _ _)

variable [Fintype (Edge S)]

private theorem left_subset (hu : LinearIndependent ℂ u) (hs : Separated S u) :
    left S u ⊆ Left S := by
  classical
  rintro O ⟨T, P, h, h'⟩
  let U := of fun a c ↦ if Twins S a c then coord u hu a (T (u c)) else 0
  refine ⟨U, fun a c hn ↦ by simp [U, hn], ?_⟩
  ext y x
  rw [entry S u hu h]
  by_cases hb : x.val.2 = y.val.2
  · simp only [slice, hb, ite_true, act, U, of_apply]
    by_cases ht : Twins S y.val.1 x.val.1
    · rw [ite_eq_left ht]
    rw [ite_eq_right ht]
    by_contra hn
    apply ht
    intro d
    have e := commute_projection _ T (preserves S u h d) (preserves S u h' d) (u x.val.1)
    have hz := column_le_used S u _ (preserves S u h _ _ (mem_column S u x.property))
    have he := project_coord S u hu hs y.val.1 d hz
    rw [e, project_label S u hs x.property d] at he
    by_cases ha : S y.val.1 d <;> by_cases hc : S x.val.1 d <;>
      simp [ha, hc, hn, Ne.symm hn] at he ⊢
  · simp [slice, act, hb, Ne.symm hb]

omit [Fintype (Edge S)] in
private theorem preserves_of_commute (T : H →ₗ[ℂ] H)
    (hT : ∀ b z, (column S u b).starProjection (T z) = T ((column S u b).starProjection z))
    (b : B) (z : H) (hz : z ∈ column S u b) :
    T z ∈ column S u b ∧ LinearMap.adjoint T z ∈ column S u b := by
  constructor
  · rw [← starProjection_eq_self_iff, hT, starProjection_eq_self_iff.mpr hz]
  · rw [← starProjection_eq_self_iff]
    apply ext_inner_right ℂ
    intro w
    rw [inner_starProjection_left_eq_right, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_left, ← hT, ← inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr hz]

variable [Finite A]

private theorem subset_left (hu : LinearIndependent ℂ u) (hs : Separated S u) :
    Left S ⊆ left S u := by
  classical
  let _ := Fintype.ofFinite A
  rintro O ⟨U, hU, rfl⟩
  obtain ⟨L, hL⟩ := extend u hu fun c ↦ ∑ a, U a c • u a
  let T := L ∘ₗ (used S u).starProjection.toLinearMap
  have ht (x : Edge S) : T (u x.val.1) = ∑ a, U a x.val.1 • u a := by
    change L ((used S u).starProjection _) = _
    rw [starProjection_eq_self_iff.mpr (mem_used S u x), hL]
  have hc (b : B) (z : H) (hz : z ∈ used S u) :
      (column S u b).starProjection (L z) = L ((column S u b).starProjection z) := by
    induction hz using span_induction with
    | mem _ hx =>
      obtain ⟨x, rfl⟩ := hx
      rw [project_label S u hs x.property b, hL, map_sum]
      by_cases h : S x.val.1 b
      · rw [ite_eq_left h, hL]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases e : Twins S a x.val.1
        · rw [map_smul, starProjection_eq_self_iff.mpr (mem_column S u ((e b).mpr h))]
        · simp [hU e]
      · rw [ite_eq_right h, map_zero]
        apply Finset.sum_eq_zero
        intro a _
        by_cases e : Twins S a x.val.1
        · rw [map_smul, project_label S u hs ((e _).mpr x.property) b,
            ite_eq_right (mt (e b).mp h), smul_zero]
        · simp [hU e]
    | zero => simp
    | add _ _ _ _ hx hy => simp only [map_add, hx, hy]
    | smul _ _ _ hx => simp only [map_smul, hx]
  have hT (b : B) (z : H) :
      (column S u b).starProjection (T z) = T ((column S u b).starProjection z) := by
    have e := DFunLike.congr_fun
      (starProjection_comp_starProjection_of_le (column_le_used S u b)) z
    change (column S u b).starProjection ((used S u).starProjection z) = _ at e
    change (column S u b).starProjection (L ((used S u).starProjection z)) =
      L ((used S u).starProjection _)
    rw [hc _ _ (starProjection_apply_mem _ _), e,
      starProjection_eq_self_iff.mpr (column_le_used S u b (starProjection_apply_mem _ _))]
  have hp := preserves_of_commute S u T hT
  obtain ⟨D, hD⟩ := exists_restriction S u T fun b z hz ↦ (hp b z hz).1
  obtain ⟨P, hP⟩ := exists_restriction S u (LinearMap.adjoint T) fun b z hz ↦ (hp b z hz).2
  have he : D = act S U := by
    ext y x
    rw [entry S u hu hD]
    by_cases hb : x.val.2 = y.val.2
    · simp only [slice, hb, ite_true, act, of_apply, ht, map_sum, map_smul, coord_apply]
      simp [smul_eq_mul]
    · simp [slice, act, hb, Ne.symm hb]
  exact ⟨T, P, he ▸ hD, hP⟩

/-- Orthogonal separation of distinct neighbourhood classes suffices to recover
the full twin algebra even if the support has missing corners. -/
theorem left_eq (hu : LinearIndependent ℂ u) (hs : Separated S u) :
    left S u = Left S :=
  Set.Subset.antisymm (left_subset S u hu hs) (subset_left S u hu hs)

end Reduction

omit [FiniteDimensional ℂ H] in
/-- Separation can be tested on the local Gram matrix alone. -/
theorem separated_iff_inner :
    Separated S u ↔ ∀ ⦃a c b d⦄, S a b → S c d → ¬ S a d → ⟪u a, u c⟫_ℂ = 0 := by
  constructor
  · intro h a c b d hab hcd had
    exact (mem_orthogonal' _ _).mp (h hab had) _ (mem_column S u hcd)
  · intro h a b d hab had
    rw [mem_orthogonal']
    have he : column S u d ≤ (ℂ ∙ u a)ᗮ := by
      apply column_le
      exact fun c hcd ↦ mem_orthogonal_singleton_iff_inner_right.mpr
        (h hab hcd had)
    exact fun w hw ↦ mem_orthogonal_singleton_iff_inner_right.mp (he hw)

variable [Fintype (Edge S)] [Fintype (Edge (Function.swap S))]

private theorem swap_commutant (h : right S v = commutant (left S u)) :
    left (Function.swap S) v = commutant (right (Function.swap S) u) := by
  classical
  let f := Matrix.reindexAlgEquiv ℂ ℂ (swapEdge S)
  ext D
  obtain ⟨O, rfl⟩ := f.surjective D
  change O ∈ right S v ↔ _
  rw [h]
  constructor
  · intro hO P hP
    obtain ⟨Q, rfl⟩ := f.surjective P
    simpa only [map_mul] using congrArg f (hO Q hP)
  · intro hO P hP
    apply f.injective
    simpa only [map_mul] using hO (f P) hP

variable [Finite A] [Finite B]

/-- Complementary recovery for independent readouts requires complete product blocks
and orthogonality between different blocks on each side separately. -/
theorem complementary_iff (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v) :
    Complementary S u v ↔ Rectangular S ∧ Separated S u ∧ Separated (Function.swap S) v := by
  have reduction (h : Separated S u) (h' : Separated (Function.swap S) v) :
      Complementary S u v ↔ Rectangular S := by
    have hr : right S v = Right S := by
      unfold right Right
      rw [left_eq _ _ hv h']
    rw [Complementary, hr, left_eq _ _ hu h, mutual_commutants_iff]
  constructor
  · intro h
    have hl := separated_of_left_eq S u v hv h.2
    have hr := separated_of_left_eq (Function.swap S) v u hu (swap_commutant S u v h.1)
    exact ⟨(reduction hl hr).mp h, hl, hr⟩
  · rintro ⟨h, hl, hr⟩
    exact (reduction hl hr).mpr h

end TDCSG.Physics.Holography.Oblique
