/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.Rectangle
public import TDCSG.Physics.HolographyCut
public import TDCSG.Tensor.Taylor

/-!
# Shared records and the paired disk detectors

Shared and Taylor records have a complete rectangle for each split assignment.
The three disk inputs have a missing corner, which disappears on either
two-input promise.
-/

@[expose] public section

noncomputable section

open Matrix TDCSG.Tensor

namespace TDCSG.Physics.Holography.Rectangle

variable {A B I J K R : Type*} [Field R]
  {T : Matrix A B R} {row : I × K → A} {col : J × K → B}

/-- Every supported entry in a block uses one common split label on both sides. -/
def blockEdge (h : Blocks T row col) (i : I) (j : J) (k : K) :
    Edge (fun a b ↦ T a b ≠ 0) :=
  ⟨(row (i, k), col (j, k)),
    show T (row (i, k)) (col (j, k)) ≠ 0 from (h.entry i j k).trans_ne one_ne_zero⟩

/-- Block support has no missing corners. -/
theorem rectangular_blocks (h : Blocks T row col) : Rectangular (fun a b ↦ T a b ≠ 0) := by
  intro a c b d hab had hcb
  obtain ⟨i, j, k, rfl, rfl⟩ := h.support a b hab
  obtain ⟨i', j', k', hr, rfl⟩ := h.support _ d had
  obtain ⟨i'', j'', k'', rfl, hc⟩ := h.support c _ hcb
  have hk' : k' = k := congrArg Prod.snd (h.row_inj hr)
  have hk'' : k'' = k := congrArg Prod.snd (h.col_inj hc)
  subst k'
  subst k''
  rw [h.entry]
  exact one_ne_zero

/-- Two used first-side labels have the same neighbours exactly when their
split labels agree. -/
theorem twins_block_rows [Nonempty J] (h : Blocks T row col) (i i' : I) (k k' : K) :
    Twins (fun a b ↦ T a b ≠ 0) (row (i, k)) (row (i', k')) ↔ k = k' := by
  obtain ⟨j⟩ := ‹Nonempty J›
  constructor
  · intro ht
    have hne := (ht (col (j, k))).mp ((h.entry i j k).trans_ne one_ne_zero)
    obtain ⟨u, v, l, hr, hc⟩ := h.support _ _ hne
    exact (congrArg Prod.snd (h.col_inj hc)).symm.trans (congrArg Prod.snd (h.row_inj hr))
  · rintro rfl
    have hr := (rectangular_iff_twins _).mp (rectangular_blocks h)
    exact hr ((h.entry i j k).trans_ne one_ne_zero) ((h.entry i' j k).trans_ne one_ne_zero)

open Classical in
/-- One arbitrary first-side matrix on the internal labels for each split
assignment. Each matrix acts identically at all second-side internal labels. -/
theorem mem_left_blocks_iff [Nonempty J] (h : Blocks T row col)
    (O : Matrix (Edge (fun a b ↦ T a b ≠ 0)) (Edge (fun a b ↦ T a b ≠ 0)) ℂ) :
    O ∈ Left (fun a b ↦ T a b ≠ 0) ↔ ∃ V : K → Matrix I I ℂ,
      ∀ i i' j j' k k', O (blockEdge h i j k) (blockEdge h i' j' k') =
        if k = k' ∧ j = j' then V k i i' else 0 := by
  constructor
  · rintro ⟨U, -, rfl⟩
    refine ⟨fun k ↦ of fun i i' ↦ U (row (i, k)) (row (i', k)), fun i i' j j' k k' ↦ ?_⟩
    by_cases hk : k = k'
    · subst k'
      simp [act, blockEdge, h.col_inj.eq_iff]
    · simp [act, blockEdge, h.col_inj.eq_iff, hk]
  · rintro ⟨V, hV⟩
    let U : Matrix A A ℂ := of fun x y ↦
      if hx : x ∈ Set.range row then
        if hy : y ∈ Set.range row then
          if hx.choose.2 = hy.choose.2 then V hx.choose.2 hx.choose.1 hy.choose.1 else 0
        else 0
      else 0
    have hU (i i' : I) (k k' : K) :
        U (row (i, k)) (row (i', k')) = if k = k' then V k i i' else 0 := by
      have hx : row (i, k) ∈ Set.range row := ⟨(i, k), rfl⟩
      have hy : row (i', k') ∈ Set.range row := ⟨(i', k'), rfl⟩
      have he := h.row_inj hx.choose_spec
      have he' := h.row_inj hy.choose_spec
      simp only [U, Matrix.of_apply, dite_eq_left hx, dite_eq_left hy, he, he']
    refine ⟨U, ?_, ?_⟩
    · intro x y hn
      by_cases hx : x ∈ Set.range row
      · by_cases hy : y ∈ Set.range row
        · obtain ⟨⟨i, k⟩, rfl⟩ := hx
          obtain ⟨⟨i', k'⟩, rfl⟩ := hy
          rw [hU, ite_eq_right (fun hk ↦ hn ((twins_block_rows h i i' k k').mpr hk))]
        · simp only [U, Matrix.of_apply, dite_eq_left hx, dite_eq_right hy]
      · simp only [U, Matrix.of_apply, dite_eq_right hx]
    · ext y x
      obtain ⟨i, j, k, hr, hc⟩ := h.support _ _ y.property
      obtain ⟨i', j', k', hr', hc'⟩ := h.support _ _ x.property
      have hy : blockEdge h i j k = y := Subtype.ext (Prod.ext hr hc)
      have hx : blockEdge h i' j' k' = x := Subtype.ext (Prod.ext hr' hc')
      rw [← hy, ← hx, hV]
      change (if k = k' ∧ j = j' then V k i i' else 0) =
        if col (j, k) = col (j', k') then U (row (i, k)) (row (i', k')) else 0
      by_cases hk : k = k'
      · subst k'
        simp [hU, h.col_inj.eq_iff]
      · simp [hk, h.col_inj.eq_iff]

/-- Shared index records satisfy the rectangle criterion at every register cut. -/
theorem shared_rectangular {F Q : Type*} (p : F → Q) (L : Q → Type*)
    [∀ i, Nonempty (L i)] (U : Set F) :
    Rectangular (fun a b ↦ flatten (shared ℂ p L) U a b ≠ 0) :=
  rectangular_blocks (shared_blocks ℂ p L U)

/-- Holonomy-sensitive Taylor records satisfy the same criterion on the earlier core. -/
theorem taylor_rectangular {F : Type*} (r : ℝ) (z : F → ℂ) (D : ℕ)
    (hz : ∀ i, z i ∈ TDCSG.Supercritical.GoldenIsotropy.earlierCore r) (U : Set F) :
    Rectangular (fun a b ↦ flatten (Taylor.tensor r z D) U a b ≠ 0) :=
  rectangular_blocks (Taylor.blocks r z D hz U)

/-- The occupied pairs of a paired detector reading. -/
abbrev pairSupport {X : Type*} (f : X → A × B) : A → B → Prop :=
  support (Prod.fst ∘ f) (Prod.snd ∘ f)

/-- All three sample inputs at the paired disk detectors give a missing corner. -/
theorem detectors_not_rectangular (n : ℕ) {r : ℝ} (hr : 1 < r) :
    ¬ Rectangular (pairSupport (pair n r ∘ probes r)) := by
  rw [pair_probes n hr]
  unfold Rectangular pairSupport support
  decide

/-- Both two-input promises restore the rectangle criterion across the detector cut. -/
theorem detectors_promises_rectangular (n : ℕ) {r : ℝ} (hr : 1 < r) :
    Rectangular (pairSupport ((pair n r ∘ probes r) ∘ ![0, 1])) ∧
      Rectangular (pairSupport ((pair n r ∘ probes r) ∘ ![1, 2])) := by
  rw [pair_probes n hr]
  have h₁ : (![(true, false), (true, true), (false, true)] : Fin 3 → Bool × Bool) ∘ ![0, 1] =
      (![(true, false), (true, true)] : Fin 2 → Bool × Bool) := by
    funext i
    fin_cases i <;> rfl
  have h₂ : (![(true, false), (true, true), (false, true)] : Fin 3 → Bool × Bool) ∘ ![1, 2] =
      (![(true, true), (false, true)] : Fin 2 → Bool × Bool) := by
    funext i
    fin_cases i <;> rfl
  rw [h₁, h₂]
  unfold Rectangular pairSupport support
  constructor <;> decide

/-- The two endpoints give two isolated edges across their detector cut. -/
theorem detectors_endpoints_rectangular (n : ℕ) {r : ℝ} (hr : 1 < r) :
    Rectangular (pairSupport ((pair n r ∘ probes r) ∘ ![0, 2])) := by
  rw [pair_probes n hr]
  have he : (![(true, false), (true, true), (false, true)] : Fin 3 → Bool × Bool) ∘ ![0, 2] =
      (![(true, false), (false, true)] : Fin 2 → Bool × Bool) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  unfold Rectangular pairSupport support
  decide

open Classical in
/-- Compression at the left detector produces a matrix unit that the detector
cannot strongly reconstruct on the three-input code. -/
theorem detectors_compressed_single_not_left (n : ℕ) {r : ℝ} (hr : 1 < r) :
    act (pairSupport (pair n r ∘ probes r)) (Matrix.single false true (1 : ℂ)) ∉
      Left (pairSupport (pair n r ∘ probes r)) := by
  rw [pair_probes n hr]
  apply compressed_single_not_left _ (b := true) (d := false)
  all_goals unfold pairSupport support; decide

/-- The support of the placed tensor across an arbitrary cut is exactly the
pair of restrictions used for the rectangle criterion. -/
theorem placed_support {X F : Type*} {D : F → Type*} (f : X → ∀ i, D i) (U : Set F)
    (a : ∀ i : U, D i) (b : ∀ i : ↥Uᶜ, D i) :
    flatten (placed f) U a b ≠ 0 ↔ support (restrict f U) (restrict f Uᶜ) a b := by
  classical
  rw [flatten_placed]
  simp [incidence, support]

end TDCSG.Physics.Holography.Rectangle
