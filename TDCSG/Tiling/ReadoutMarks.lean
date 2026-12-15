/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.Readout

/-!
# A marked tiling and its support observation

Every row tiles the same three points by singletons. The two prototiles have
the same shape and distinct indices. The erased mark is the sample bit. The
retained marks are the sample bit and its exclusive-or with the logical bit.
-/

@[expose] public section

open DiscreteTiling
open TDCSG.Physics.Code
open scoped ComplexConjugate Pointwise

namespace TDCSG.Tiling.Readout.Marks

/-- Two retained sites and one erased site. -/
abbrev Site := Bool ⊕ Unit

/-- Two indices for the same singleton shape. -/
def protoset : Protoset (Equiv.Perm Site) Site Bool where
  tiles _ := ⟨{Sum.inr ()}, ⊥⟩

/-- The row for a logical bit and a sample bit, with one placed tile per site. -/
def rows (p : Bool × Bool) (j : Site) : PlacedTile protoset :=
  ⟨j.elim (fun b ↦ if b then p.1 ^^ p.2 else p.2) (fun _ ↦ p.2),
    Equiv.swap (Sum.inr ()) j⟩

/-- The site carrying the erased mark. -/
def erased : Set Site := Set.range (Sum.inr : Unit → Site)

/-- Observation of a placed tile by its support set. -/
def support (t : PlacedTile protoset) : Set Site := t

/-- The patch obtained by observing the prototile index. -/
def markedPatch := patch PlacedTile.index erased rows

/-- The patch obtained by observing only the set of points of each tile. -/
def supportPatch := patch support erased rows

/-- Each tile occupies exactly its assigned site in every row. -/
@[simp] theorem support_rows (p : Bool × Bool) (j : Site) : support (rows p j) = {j} := by
  rw [support, rows, PlacedTile.coe_mk_coe]
  simp [protoset, Prototile.coe_mk, Protoset.coe_mk, Equiv.Perm.smul_def]

/-- The erased mark varies with the sample alone. -/
@[simp] theorem markedPatch_lost_apply (a i : Bool) (j : erased) :
    markedPatch.lost (a, i) j = i := by
  rcases j with ⟨j, ⟨u, rfl⟩⟩
  rfl

open Classical in
/-- Keeping the two marks gives exact correction of the known erasure. -/
theorem markedPatch_correctable : markedPatch.Correctable := by
  apply (correctable_iff PlacedTile.index erased rows).2
  constructor
  · intro p q h
    have hs := h ⟨Sum.inl false, by simp [erased]⟩
    have hp := h ⟨Sum.inl true, by simp [erased]⟩
    change p.2 = q.2 at hs
    change (p.1 ^^ p.2) = (q.1 ^^ q.2) at hp
    rw [← hs] at hp
    have ha : p.1 = q.1 := by
      cases hp₂ : p.2 <;> simp_all
    exact Prod.ext ha hs
  · intro a b e
    change Nat.card {i : Bool // ∀ j : erased, markedPatch.lost (a, i) j = e j} =
      Nat.card {i : Bool // ∀ j : erased, markedPatch.lost (b, i) j = e j}
    simp only [markedPatch_lost_apply]

private theorem supportPatch_lost_eq (p q : Bool × Bool) :
    supportPatch.lost p = supportPatch.lost q := by
  funext j
  simp [supportPatch]

private theorem supportPatch_kept_eq (p q : Bool × Bool) :
    supportPatch.kept p = supportPatch.kept q := by
  funext j
  simp [supportPatch]

open Classical in
/-- The support observation identifies different logical rows. -/
theorem supportPatch_not_correctable : ¬ supportPatch.Correctable := by
  intro h
  have heq := h.unique (supportPatch_kept_eq (false, false) (true, false))
  exact Bool.false_ne_true (congrArg Prod.fst heq)

open Classical in
/-- Support observations even give the same amplitude array for the two logical basis states. -/
theorem supportPatch_encode_ket_eq :
    supportPatch.encode (ket false) = supportPatch.encode (ket true) := by
  funext e r
  unfold Patch.encode
  have hlost (p : Bool × Bool) : supportPatch.lost p = supportPatch.lost (false, false) :=
    supportPatch_lost_eq p (false, false)
  have hkept (p : Bool × Bool) : supportPatch.kept p = supportPatch.kept (false, false) :=
    supportPatch_kept_eq p (false, false)
  by_cases h : supportPatch.kept (false, false) = r ∧ supportPatch.lost (false, false) = e
  all_goals simp [hlost, hkept, h, Fintype.sum_prod_type, ket]

open Classical in
/-- No decoder of the retained support register recovers every logical outer product. -/
theorem no_support_recovery :
    ¬ ∃ decode : (((erasedᶜ : Set Site) → Set Site) → ((erasedᶜ : Set Site) → Set Site) → ℂ) →
      Bool → Bool → ℂ, ∀ (x y : Bool → ℂ) (b c : Bool),
        decode (Patch.Correctable.erase (supportPatch.encode x) (supportPatch.encode y)) b c =
          x b * conj (y c) := by
  rintro ⟨decode, h⟩
  have hf := h (ket false) (ket false) false false
  have ht := h (ket true) (ket true) false false
  rw [supportPatch_encode_ket_eq, ht] at hf
  simp [ket] at hf

/-- The common support pattern on the full set of sites. -/
def fullSupport (j : Site) : Set Site := {j}

theorem support_comp_rows (p : Bool × Bool) : support ∘ rows p = fullSupport := by
  funext j
  exact support_rows p j

open Classical in
/-- The marked encoder with a register carrying the support pattern of every site. -/
noncomputable def encodeWithSupport (x : Bool → ℂ) (e : erased → Bool)
    (r : (erasedᶜ : Set Site) → Bool) (s : Site → Set Site) : ℂ :=
  markedPatch.encode x e r * ket fullSupport s

open Classical in
/-- The support register copies the observation of each row in the marked superposition. -/
theorem encodeWithSupport_eq_sum (x : Bool → ℂ) (e : erased → Bool)
    (r : (erasedᶜ : Set Site) → Bool) (s : Site → Set Site) :
    encodeWithSupport x e r s =
      ∑ p : Bool × Bool, if markedPatch.kept p = r ∧ markedPatch.lost p = e then
        x p.1 * uniform Bool * ket (support ∘ rows p) s else 0 := by
  simp_rw [support_comp_rows]
  rw [encodeWithSupport, Patch.encode, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

open Classical in
/-- Trace both mark registers out of the encoded outer product. -/
noncomputable def traceMarks (x y : Bool → ℂ) (s t : Site → Set Site) : ℂ :=
  ∑ e : erased → Bool, ∑ r : (erasedᶜ : Set Site) → Bool,
    encodeWithSupport x e r s * conj (encodeWithSupport y e r t)

open Classical in
/-- Discarding every mark retains the same support ket for every input, weighted by the
trace of the logical outer product. -/
theorem traceMarks_eq (x y : Bool → ℂ) (s t : Site → Set Site) :
    traceMarks x y s t = overlap y x * (ket fullSupport s * conj (ket fullSupport t)) := by
  rw [← markedPatch_correctable.encode_isometry false y x]
  unfold traceMarks encodeWithSupport overlap
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul]
  ac_rfl

open Classical in
/-- The two basis states give the same support state and their cross terms vanish. -/
theorem traceMarks_ket (a b : Bool) (s t : Site → Set Site) :
    traceMarks (ket a) (ket b) s t =
      (if b = a then 1 else 0) * (ket fullSupport s * conj (ket fullSupport t)) := by
  rw [traceMarks_eq, overlap_ket]

/-- Even the full support register cannot recover the logical state after tracing out the
marks of the fixed encoder. -/
theorem no_recovery_traceMarks :
    ¬ ∃ decode : ((Site → Set Site) → (Site → Set Site) → ℂ) → Bool → Bool → ℂ,
      ∀ (x y : Bool → ℂ) (b c : Bool), decode (traceMarks x y) b c = x b * conj (y c) := by
  rintro ⟨decode, h⟩
  have heq : traceMarks (ket false) (ket false) = traceMarks (ket true) (ket true) := by
    funext s t
    simp only [traceMarks_ket, ite_true]
  have hf := h (ket false) (ket false) false false
  have ht := h (ket true) (ket true) false false
  rw [heq, ht] at hf
  simp [ket] at hf

end TDCSG.Tiling.Readout.Marks
