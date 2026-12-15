/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.Readout
public import TDCSG.Tiling.DistanceRecovery
public import TDCSG.Tiling.Shatter

/-! # A marked six-cycle with repeated parity triples -/

@[expose] public noncomputable section

open DiscreteTiling TDCSG.Physics.Code TDCSG.Tiling.Distance
open scoped ComplexConjugate Pointwise

namespace TDCSG.Tiling.Parity

abbrev Site := Fin 6
abbrev Mask := Bool × Bool

/-- Three bits of prescribed parity, repeated in the same order. -/
def word (p : Bool × Mask) (j : Site) : Bool :=
  match j.val % 3 with
  | 0 => p.1 ^^ p.2.1 ^^ p.2.2
  | 1 => p.2.1
  | _ => p.2.2

/-- Two labels of the same singleton tile on the finite set of six addresses. -/
def palette : Protoset (Equiv.Perm Site) Site Bool where
  tiles _ := ⟨{0}, ⊥⟩

/-- The placements are fixed. Only their supplied marks vary. -/
def rows (p : Bool × Mask) (j : Site) : PlacedTile palette :=
  ⟨word p j, Equiv.swap 0 j⟩

theorem support_rows (p : Bool × Mask) (j : Site) : (rows p j : Set Site) = {j} := by
  rw [rows, PlacedTile.coe_mk_coe]
  simp [palette, Prototile.coe_mk, Protoset.coe_mk, Equiv.Perm.smul_def]

/-- Mark readout, separated at a known loss. -/
def table (s : Finset Site) := Readout.patch PlacedTile.index (s : Set Site) rows

/-- Both logical columns in the common six-qubit basis, before any choice of loss. -/
def column (i : Bool) (x : Site → Bool) : ℂ :=
  ∑ p : Bool × Mask, if word p = x then ket i p.1 * uniform Mask else 0

/-- Distinct occupied subsets represented by the marks. -/
def family := Finset.univ.image (fun p ↦ occupied (word p))

/-- Graph adjacency on the cycle, independent of the marks. -/
def Adj (j k : Site) : Prop := k = j + 1 ∨ j = k + 1

/-- Diametrically opposite addresses in the cycle. -/
def opposite (j : Site) : Finset Site := {j, j + 3}

theorem word_injective : Function.Injective word := by
  have h : ∀ p q : Bool × Mask, (∀ j, word p j = word q j) → p = q := by decide
  exact fun p q hpq ↦ h p q (congrFun hpq)

theorem column_word (i : Bool) (p : Bool × Mask) :
    column i (word p) = ket i p.1 * uniform Mask := by
  simp [column, word_injective.eq_iff]

/-- Regrouping a fixed column into the two registers gives exactly the patch encoder. -/
theorem branch_eq (s : Finset Site) (i : Bool) :
    branch column s i = (table s).encode (ket i) := by
  funext e r
  unfold branch column Patch.encode
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have he : word p = (Distance.split s).symm (e, r) ↔
      (table s).kept p = r ∧ (table s).lost p = e := by
    rw [Equiv.eq_symm_apply, Prod.mk.injEq]
    exact and_comm
  simp only [he]

/-- No word outside the eight rows contributes to the encoder. -/
theorem exists_row (i : Bool) (x : Site → Bool) (hx : column i x ≠ 0) :
    ∃ p, word p = x := by
  by_contra! h
  exact hx (by simp [column, h])

private def toggle (t z : Mask) : Mask := (t.1 ^^ z.1, t.2 ^^ z.2)

private def toggleEquiv (t : Mask) : Equiv.Perm Mask :=
  (show Function.Involutive (toggle t) from
    fun z ↦ (by decide : ∀ a b, toggle a (toggle a b) = b) t z).toPerm

private theorem match_two : ∀ (a b : Bool) (j k : Site), ∃ t : Mask, ∀ z,
    word (a, z) j = word (b, toggle t z) j ∧
    word (a, z) k = word (b, toggle t z) k := by decide +kernel

/-- The two letters give the same histogram on every pair, opposite pairs included. -/
theorem counts (j k : Site) (a b : Bool) (e : (↑({j, k} : Finset Site) : Set Site) → Bool) :
    Fintype.card {z // (table {j, k}).lost (a, z) = e} =
      Fintype.card {z // (table {j, k}).lost (b, z) = e} := by
  obtain ⟨t, ht⟩ := match_two a b j k
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (toggleEquiv t)
  intro z
  have h : (table {j, k}).lost (a, z) = (table {j, k}).lost (b, toggleEquiv t z) := by
    funext l
    change word (a, z) l.val = word (b, toggle t z) l.val
    have hl : l.val = j ∨ l.val = k := by simpa using l.property
    rcases hl with hl | hl
    · rw [hl]; exact (ht z).1
    · rw [hl]; exact (ht z).2
  exact iff_of_eq (congrArg (· = e) h)

/-- Losing sites carrying two different bits leaves at
least one copy of each bit. Repetition of the address gives a single loss. -/
theorem correctable (j k : Site) (hk : k ≠ j + 3) : (table {j, k}).Correctable := by
  refine ⟨?_, counts j k⟩
  intro p q hpq
  have safe : ∀ j k l : Site, k ≠ j + 3 → l ∈ ({j, k} : Finset Site) →
      l + 3 ∉ ({j, k} : Finset Site) := by decide
  have rep : ∀ p j, word p (j + 3) = word p j := by decide
  apply word_injective
  funext l
  by_cases hl : l ∈ ({j, k} : Finset Site)
  · rw [← rep p l, ← rep q l]
    exact congrFun hpq ⟨l + 3, safe _ _ _ hk hl⟩
  exact congrFun hpq ⟨l, hl⟩


/-- A normalized isometry of the logical qubit. -/
theorem isCode : IsCode column := by
  intro i j
  let s : Finset Site := {0, 1}
  have h : (table s).Correctable := correctable _ _ (by decide)
  rw [← sum_unitGram column s]
  simp only [unitGram, branch_eq]
  exact (h.encode_isometry false (ket i) (ket j)).trans (overlap_ket i j)

/-- Every pair except opposite copies admits exact recovery by the surviving sites. -/
theorem recoverable (j k : Site) (hk : k ≠ j + 3) : Recoverable column {j, k} := by
  apply isCode.recoverable_iff.mpr
  apply detects_iff.mpr
  intro e f
  have h := correctable j k hk
  refine ⟨overlap (Patch.Correctable.ancilla (table {j, k}) false e)
    (Patch.Correctable.ancilla (table {j, k}) false f), fun i l ↦ ?_⟩
  rw [unitGram, branch_eq, branch_eq]
  rw [h.knill_laflamme false, overlap_ket]
  split <;> simp

theorem recoverable_single (j : Site) : Recoverable column {j} := by
  have h : ∀ j : Site, j ≠ j + 3 := by decide
  simpa using recoverable j j (h j)

/-- All two-site connected losses on this graph are corrected by the fixed encoder. -/
theorem recoverable_adjacent {j k : Site} (h : Adj j k) : Recoverable column {j, k} := by
  have hne : ∀ j k : Site, k = j + 1 ∨ j = k + 1 → k ≠ j + 3 := by decide
  exact recoverable j k (hne _ _ h)

/-- The general distance bound on these same columns and their actual support. -/
theorem distance_le_vcDim : distance column ≤ family.vcDim := by
  apply isCode.distance_le_vcDim
  intro i x hx
  obtain ⟨p, rfl⟩ := exists_row i x hx
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩

/-- The support shatters one triple. Four coordinates would need sixteen words. -/
theorem vcDim : family.vcDim = 3 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    have he : 2 ^ t.card ≤ 8 := calc
      _ = t.powerset.card := by rw [Finset.card_powerset]
      _ ≤ family.card := by
        rw [← Finset.shatters_iff.mp (Finset.mem_shatterer.mp ht)]
        exact Finset.card_image_le
      _ ≤ 8 := Finset.card_image_le.trans (by decide)
    by_contra! h
    have hlt : 8 < 2 ^ t.card := (by decide : 8 < (2 : ℕ) ^ 4).trans_le
      (Nat.pow_le_pow_right (by decide) h)
    exact hlt.not_ge he
  · have h : family.Shatters {0, 1, 2} := by decide +kernel
    exact le_trans (by decide : 3 ≤ ({0, 1, 2} : Finset Site).card) h.card_le_vcDim

end TDCSG.Tiling.Parity
