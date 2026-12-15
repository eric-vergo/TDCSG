/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.Parity

/-! # Coherent leakage from opposite sites on the six-cycle -/

@[expose] public noncomputable section

open TDCSG.Physics.Code TDCSG.Tiling.Distance
open scoped ComplexConjugate

namespace TDCSG.Tiling.Parity


variable (j : Site)

private abbrev Retained := {k : Site // k ∉ opposite j} → Bool

/-- Use the two surviving bits as coordinates for the mask. -/
private def mask (i : Bool) (z : Mask) : Mask :=
  match j.val % 3 with
  | 0 => z
  | 1 => (i ^^ z.1 ^^ z.2, z.2)
  | _ => (z.1, i ^^ z.1 ^^ z.2)

private theorem mask_inv : ∀ j i z, mask j i (mask j i z) = z := by decide

private def kept (z : Mask) : Retained j := fun l ↦ word (false, mask j false z) l

private theorem kept_eq (i : Bool) (z : Mask) :
    (Distance.split (opposite j) (word (i, mask j i z))).2 = kept j z := by
  have h : ∀ j i z l, l ∉ opposite j →
      word (i, mask j i z) l = word (false, mask j false z) l := by decide +kernel
  exact funext fun l ↦ h _ _ _ _ l.property

private theorem kept_injective : Function.Injective (kept j) := by
  have h : ∀ j z w, (∀ l, l ∉ opposite j → word (false, mask j false z) l =
      word (false, mask j false w) l) → z = w := by decide +kernel
  intro z w he
  exact h j z w fun l hl ↦ congrFun he ⟨l, hl⟩

/-- A bit copied on the opposite pair. -/
def copies (b : Bool) : opposite j → Bool := fun _ ↦ b

private theorem lost_eq (i : Bool) (z : Mask) :
    (Distance.split (opposite j) (word (i, mask j i z))).1 = copies j (i ^^ z.1 ^^ z.2) := by
  have h : ∀ j i z l, l ∈ opposite j →
      word (i, mask j i z) l = (i ^^ z.1 ^^ z.2) := by decide +kernel
  exact funext fun l ↦ h _ _ _ _ l.property

private theorem branch_kept (i : Bool) (e : opposite j → Bool) (z : Mask) :
    branch column (opposite j) i e (kept j z) =
      if copies j (i ^^ z.1 ^^ z.2) = e then uniform Mask else 0 := by
  rw [branch_eq, Patch.encode, Finset.sum_eq_single (i, mask j i z)]
  · have hk : (table (opposite j)).kept (i, mask j i z) = kept j z := kept_eq j i z
    have hl : (table (opposite j)).lost (i, mask j i z) = copies j (i ^^ z.1 ^^ z.2) :=
      lost_eq j i z
    simp [hk, hl, ket]
  · rintro ⟨a, w⟩ _ hn
    by_cases he : a = i
    · subst a
      refine ite_eq_right fun hm ↦ hn (Prod.ext rfl ?_)
      have he : kept j (mask j i w) = kept j z := by
        rw [← kept_eq j i, mask_inv]
        exact hm.1
      exact (mask_inv j i w).symm.trans (congrArg (mask j i) (kept_injective j he))
    simp [ket, he]
  · simp

private theorem branch_zero (i : Bool) (e : opposite j → Bool) (r : Retained j)
    (hr : r ∉ Finset.univ.image (kept j)) : branch column (opposite j) i e r = 0 := by
  by_contra hn
  obtain ⟨⟨a, z⟩, he⟩ := exists_row i _ hn
  apply hr
  refine Finset.mem_image.mpr ⟨mask j a z, Finset.mem_univ _, ?_⟩
  rw [← kept_eq j a, mask_inv, he, Equiv.apply_symm_apply]

private theorem gram (a b : Bool) (e f : opposite j → Bool) :
    unitGram column (opposite j) e f a b =
      ∑ z : Mask, conj (if copies j (a ^^ z.1 ^^ z.2) = e then uniform Mask else 0) *
        (if copies j (b ^^ z.1 ^^ z.2) = f then uniform Mask else 0) := by
  rw [unitGram, overlap,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (kept j))),
    Finset.sum_image (kept_injective j).injOn]
  · simp only [branch_kept]
  · intro r _ hr
    rw [branch_zero j a e r hr, map_zero, zero_mul]


/-- The lost density matrices of the two basis states agree on every entry. -/
theorem lost_equal (e f : opposite j → Bool) :
    unitGram column (opposite j) e f false false =
      unitGram column (opposite j) e f true true := by
  simp [gram, Mask, Fintype.sum_prod_type]
  ac_rfl

/-- The erased cross term has a nonzero entry between the two constant patterns. -/
theorem lost_cross :
    unitGram column (opposite j) (copies j false) (copies j true) false true = 1 / 2 := by
  have hne : copies j false ≠ copies j true :=
    fun h ↦ Bool.false_ne_true (congrFun h ⟨j, by simp [opposite]⟩)
  have hn := uniform_normalized Mask
  change (4 : ℂ) * (conj (uniform Mask) * uniform Mask) = 1 at hn
  simp only [gram, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [hne, Ne.symm hne]
  linear_combination hn / 2

/-- Equal histograms and equal lost basis states do not prevent phase leakage. -/
theorem not_detects_opposite : ¬ Detects column (opposite j) := by
  intro hd
  obtain ⟨c, hc⟩ := detects_iff.mp hd (copies j false) (copies j true)
  simpa [lost_cross] using hc false true

/-- Exact pair classification, with the erased addresses given to the decoder. -/
theorem recoverable_iff (k : Site) : Recoverable column {j, k} ↔ k ≠ j + 3 := by
  refine ⟨fun h he ↦ ?_, recoverable j k⟩
  subst k
  exact not_detects_opposite j h.detects

/-- The least undetected operator acts on two sites. -/
theorem distance_eq : distance column = 2 := by
  apply le_antisymm
  · exact (distance_le (not_detects_opposite 0)).trans (by decide)
  obtain ⟨s, hs, hd⟩ := isCode.exists_bad
  by_contra! h
  have hp := isCode.distance_pos
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  exact hd (recoverable_single k).detects

end TDCSG.Tiling.Parity
