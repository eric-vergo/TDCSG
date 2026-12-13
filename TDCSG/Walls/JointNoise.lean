/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FoldCode
public import TDCSG.Walls.FoldCodeThreshold

/-!
# Address erasure with an unknown disk permutation

* `branch_ket` sends logical basis symbol `j` in erased branch `i` to
  `1 / √5` times the point state of `g (P (i+j, i+2j))`.
* `jointKL` proves the combined Knill–Laflamme equations from a common syndrome.
* `lt_of_jointKL` forces the strict necklace bound for any disk placement
  satisfying the combined equations at positive radius.
* `recover` corrects every logical outer product with a single decoder, even
  when the permutation depends on the erased address.
-/

@[expose] public section

open TDCSG.Physics.Code TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.Five.Joint

open FoldCode FoldKnillLaflamme

noncomputable section

variable {r : ℝ} {P : Fin 25 → ℂ}

/-- Coordinates for the surviving pair in the point alphabet. -/
def index : Pair ≃ Fin 25 := finProdFinEquiv

/-- The point label left by logical symbol `j` and erased address `i`. -/
def label (i j : Symbol) : Fin 25 := index (i + j, i + 2 * j)

/-- Apply a permutation after restricting the codeword to one address. -/
def branch (P : Fin 25 → ℂ) (i : Symbol) (g : GG 5 5 r r) (x : Symbol → ℂ) :
    affectedSupport r P → ℂ :=
  wordAmplitude P g fun t ↦ placed .address x i (index.symm t)

/-- The address and the permutation together index the error family. -/
def JointKL (P : Fin 25 → ℂ) : Prop :=
  ∃ α : Symbol → GG 5 5 r r → Symbol → GG 5 5 r r → ℂ,
    ∀ (i d : Symbol) (g h : GG 5 5 r r) (j k : Symbol),
      (∑' z, conj (branch P i g (ket j) z) * branch P d h (ket k) z) =
        α i g d h * (if j = k then 1 else 0)

/-- Sum diagonal address blocks after the corresponding disk permutations. -/
def mixed (P : Fin 25 → ℂ) (g : Symbol → GG 5 5 r r) (x y : Symbol → ℂ) :
    affectedSupport r P → affectedSupport r P → ℂ :=
  Patch.Correctable.erase (fun i ↦ branch P i (g i) x) (fun i ↦ branch P i (g i) y)

/-- Discard the disk syndrome, then apply the address decoder. -/
def decode (hs : CommonSyndrome (r := r) P 0)
    (ρ : affectedSupport r P → affectedSupport r P → ℂ) : Symbol → Symbol → ℂ :=
  (correctable .address).decode 0 fun s t ↦ decodeTrace hs ρ (index s) (index t)

private theorem placed_ket (i j : Symbol) (t : Fin 25) :
    placed .address (ket j) i (index.symm t) =
      if label i j = t then uniform Symbol else 0 := by
  rw [placed_eq_encode, Patch.encode, Finset.sum_eq_single (j, i)]
  · simp only [patch, place, row, Fin.isValue, Equiv.refl_apply, Equiv.eq_symm_apply, and_true,
      ket, ↓reduceIte, one_mul, label]
    exact if_congr Iff.rfl rfl rfl
  · rintro ⟨k, d⟩ _ h
    by_cases he : k = j
    · have hd : d ≠ i := fun hi ↦ h (Prod.ext he hi)
      simp [patch, place, row, hd]
    · simp [ket, he]
  · simp

/-- Each conditional basis amplitude is supported at a single physical point. -/
theorem branch_ket (i j : Symbol) (g : GG 5 5 r r) (z : affectedSupport r P) :
    branch P i g (ket j) z =
      if affectedPoint P g (label i j) = z then uniform Symbol else 0 := by
  unfold branch wordAmplitude
  rw [Finset.sum_eq_single (label i j)]
  · simp [placed_ket]
  · intro t _ ht
    simp [placed_ket, Ne.symm ht]
  · simp

theorem branch_overlap (i d : Symbol) (g h : GG 5 5 r r) (j k : Symbol) :
    (∑' z, conj (branch P i g (ket j) z) * branch P d h (ket k) z) =
      if g.val (P (label i j)) = h.val (P (label d k)) then
        conj (uniform Symbol) * uniform Symbol else 0 := by
  simp only [branch_ket]
  rw [tsum_eq_single (affectedPoint P g (label i j))]
  · simp [← Subtype.val_inj, affectedPoint, eq_comm]
  · intro z hz
    simp [Ne.symm hz]

private theorem label_eq_iff (i d j k : Symbol) : label i j = label d k ↔ i = d ∧ j = k := by
  change index ((patch .address).kept (j, i)) = index ((patch .address).kept (k, d)) ↔ _
  rw [Equiv.apply_eq_iff_eq, (kept_bijective .address).1.eq_iff, Prod.mk.injEq, and_comm]

/-- Combined Knill–Laflamme with coefficient `1/5` for matching addresses and syndromes. -/
theorem jointKL (hs : CommonSyndrome (r := r) P 0) : JointKL (r := r) P := by
  refine ⟨fun i g d h ↦ if i = d ∧ g.val (P 0) = h.val (P 0) then 1 / 5 else 0, ?_⟩
  intro i d g h j k
  have hu : conj (uniform Symbol) * uniform Symbol = 1 / 5 := by
    rw [eq_div_iff (by norm_num : (5 : ℂ) ≠ 0), mul_comm]
    simpa [Symbol] using uniform_normalized Symbol
  simp only [branch_overlap, hu, hs g h (label i j) (label d k), label_eq_iff]
  by_cases hjk : j = k <;> simp [hjk]

/-- A single nonzero conditional branch with one site per symbol already forces point-code
Knill–Laflamme. The complex amplitudes may depend on the symbol. -/
theorem pointKL_of_monomial {N : ℕ} {Q : Fin N → ℂ} {c : Fin N → ℂ}
    {a : Fin N} (ha : c a ≠ 0) (α : GG 5 5 r r → GG 5 5 r r → ℂ)
    (he : ∀ (g h : GG 5 5 r r) (j k : Fin N),
      (if g.val (Q j) = h.val (Q k) then conj (c j) * c k else 0) =
        α g h * (if j = k then 1 else 0)) :
    KL (r := r) Q := by
  have mass (j : Fin N) : conj (c j) * c j = α 1 1 := by simpa using he 1 1 j j
  have hα : α 1 1 ≠ 0 := by
    rw [← mass a]
    exact mul_ne_zero ((map_ne_zero _).mpr ha) ha
  have hc (j : Fin N) : c j ≠ 0 := by
    intro hj
    apply hα
    rw [← mass j, hj, mul_zero]
  refine ⟨fun g h ↦ α g h / α 1 1, ?_⟩
  intro g h j k
  have hh := he g h j k
  by_cases hjk : j = k
  · subst k
    simp only [mass, ite_true, mul_one] at hh ⊢
    rw [← hh]
    split <;> simp [hα]
  · have hn : g.val (Q j) ≠ h.val (Q k) := by
      intro heq
      simp [hjk, heq, hc] at hh
    simp [hn, hjk]

/-- Fixing even one erased address suffices for necessity. -/
theorem lt_of_jointKL (hr : 0 < r) (hm : ∀ t, P t ∈ closedUnion r)
    (h : JointKL (r := r) P) : r < necklaceRadius 5 := by
  obtain ⟨α, hα⟩ := h
  refine (exists_point_code_iff hr (N := 5) (by decide)).mp
    ⟨fun j ↦ P (label 0 j), fun j ↦ hm _, ?_⟩
  have hu : uniform Symbol ≠ 0 := by simp [uniform, Symbol]
  refine pointKL_of_monomial (c := fun _ ↦ uniform Symbol) (a := 0) hu
    (fun g h ↦ α 0 g 0 h) ?_
  intro g h j k
  exact (branch_overlap 0 0 g h j k).symm.trans (hα 0 0 g h j k)

/-- The first trace restores the whole matrix on surviving pairs, with the address still
erased. A finite syndrome set justifies interchanging the two traces. -/
theorem trace_mixed (hs : CommonSyndrome (r := r) P 0) (g : Symbol → GG 5 5 r r)
    (x y : Symbol → ℂ) (s t : Pair) :
    decodeTrace hs (mixed P g x y) (index s) (index t) =
      Patch.Correctable.erase (placed .address x) (placed .address y) s t := by
  simp only [decodeTrace, mixed, Patch.Correctable.erase, branch, wordAmplitude_equiv hs,
    Equiv.symm_apply_apply]
  rw [tsum_eq_sum (s := syndromeSupport (P 0) g)]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (syndromePoint (P 0) (g i))]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · intro hz
      exact (hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
  · intro z hz
    apply Finset.sum_eq_zero
    intro i _
    have hn : syndromePoint (P 0) (g i) ≠ z :=
      fun h ↦ hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    simp [hn]

/-- The decoder is independent of the unknown permutation in each erased branch. -/
theorem recover (hs : CommonSyndrome (r := r) P 0) (g : Symbol → GG 5 5 r r)
    (x y : Symbol → ℂ) (b c : Symbol) :
    decode hs (mixed P g x y) b c = x b * conj (y c) := by
  simp only [decode, trace_mixed]
  exact FoldCode.recover .address x y b c

end

end TDCSG.Five.Joint

end
