/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Exact recovery from a finite patch erasure

For a table indexed by logical symbol and uniform sample, assume equal
multiplicities of each lost pattern and unique identification of the row
from the surviving pattern. Targets:

* `unpack_isometry`: a relabelling of the surviving basis preserves overlaps on support.
* `unpack_encode`: the decoded state factors as input times a fixed state.
* `knill_laflamme`: every lost-register matrix element is scalar on the code.
* `recover`: discarding the lost register and decoding recovers every outer product.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.Code

variable {L I E R : Type*}

/-- A row of the table has an erased pattern and a retained pattern. -/
structure Patch (L I E R : Type*) where
  lost : L × I → E
  kept : L × I → R

/-- Complex overlap, conjugate-linear in the first amplitude. -/
def overlap {X : Type*} [Fintype X] (x y : X → ℂ) : ℂ :=
  ∑ i, conj (x i) * y i

/-- A normalized uniform amplitude on a nonempty finite set. -/
def uniform (I : Type*) [Fintype I] : ℂ := ↑(Real.sqrt (Fintype.card I : ℝ))⁻¹

theorem uniform_normalized (I : Type*) [Fintype I] [Nonempty I] :
    (Fintype.card I : ℂ) * (conj (uniform I) * uniform I) = 1 := by
  have h : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold uniform
  rw [Complex.conj_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    mul_inv_cancel₀ h, Complex.ofReal_one]

namespace Patch

variable (P : Patch L I E R) [Fintype I] [DecidableEq E]

/-- Sufficient conditions for erasure correction. The lost pattern may repeat. -/
structure Correctable : Prop where
  unique : Function.Injective P.kept
  counts : ∀ (a b : L) (e : E),
    Fintype.card {i // P.lost (a, i) = e} = Fintype.card {i // P.lost (b, i) = e}

/-- Coordinates outside the retained support vanish. -/
def Supported (f : R → ℂ) : Prop := ∀ r, r ∉ Set.range P.kept → f r = 0

variable [Fintype L] [DecidableEq R]

/-- Uniformly superpose the rows within each logical symbol. -/
def encode (x : L → ℂ) (e : E) (r : R) : ℂ :=
  ∑ p : L × I, if P.kept p = r ∧ P.lost p = e then x p.1 * uniform I else 0

theorem supported_encode (x : L → ℂ) (e : E) : P.Supported (P.encode x e) := by
  intro r hr
  exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h => hr ⟨p, h.1⟩

namespace Correctable

variable {P} (h : P.Correctable) (a : L)

/-- Match the samples of logical symbol `b` to those of a reference symbol `a`
by an independent bijection within each lost pattern. -/
def align (b : L) : Equiv.Perm I :=
  Equiv.ofFiberEquiv fun e => Fintype.equivOfCardEq (h.counts a b e)

omit [Fintype L] [DecidableEq R] in
theorem align_lost (b : L) (i : I) :
    P.lost (b, h.align a b i) = P.lost (a, i) :=
  Equiv.ofFiberEquiv_map (f := fun j => P.lost (a, j)) (g := fun j => P.lost (b, j))
    (fun e => Fintype.equivOfCardEq (h.counts a b e)) i

/-- Coherent decoding on retained basis states. The second coordinate is discarded. -/
def unpack (f : R → ℂ) (p : L × I) : ℂ :=
  f (P.kept (p.1, h.align a p.1 p.2))

variable [Fintype R]

omit [DecidableEq R] in
theorem unpack_isometry {f g : R → ℂ} (hf : P.Supported f) :
    overlap (h.unpack a f) (h.unpack a g) = overlap f g := by
  classical
  let F := fun r => conj (f r) * g r
  calc
    _ = ∑ p, F (P.kept p) :=
      (Equiv.prodCongrRight (h.align a)).sum_comp (F ∘ P.kept)
    _ = ∑ r ∈ Finset.univ.image P.kept, F r := (Finset.sum_image h.unique.injOn).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      have hn : r ∉ Set.range P.kept := fun ⟨p, hp⟩ =>
        hr (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
      simp [F, hf r hn]

/-- The fixed joint amplitude of the lost register and the decoder's spare register. -/
def ancilla (P : Patch L I E R) (a : L) (e : E) (i : I) : ℂ :=
  if P.lost (a, i) = e then uniform I else 0

omit [Fintype R] in
theorem unpack_encode (x : L → ℂ) (e : E) (b : L) (i : I) :
    h.unpack a (P.encode x e) (b, i) = x b * ancilla P a e i := by
  unfold unpack encode
  rw [Finset.sum_eq_single (b, h.align a b i)]
  · simp [h.align_lost, ancilla]
  · exact fun p _ hp => ite_eq_right fun he => hp (h.unique he.1)
  · simp

include h in
/-- Erasure form of Knill–Laflamme. Inputs may differ and need no normalization. -/
theorem knill_laflamme (x y : L → ℂ) (e d : E) :
    overlap (P.encode x e) (P.encode y d) =
      overlap x y * overlap (ancilla P a e) (ancilla P a d) := by
  rw [← h.unpack_isometry a (P.supported_encode x e)]
  unfold overlap
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.unpack_encode, h.unpack_encode, map_mul]
  ring

variable [Fintype E] [Nonempty I]

omit [Fintype R] [Fintype L] [DecidableEq R] in
theorem ancilla_normalized (P : Patch L I E R) (a : L) :
    ∑ e, overlap (ancilla P a e) (ancilla P a e) = 1 := by
  unfold overlap
  rw [Finset.sum_comm]
  suffices (∑ _ : I, conj (uniform I) * uniform I) = 1 by
    refine Eq.trans (Finset.sum_congr rfl ?_) this
    intro i _
    rw [Finset.sum_eq_single (P.lost (a, i))]
    · simp [ancilla]
    · intro d _ hd
      simp [ancilla, Ne.symm hd]
    · simp
  simpa [nsmul_eq_mul] using uniform_normalized I

include h a in
theorem encode_isometry (x y : L → ℂ) :
    ∑ e, overlap (P.encode x e) (P.encode y e) = overlap x y := by
  simp_rw [h.knill_laflamme a]
  rw [← Finset.mul_sum, ancilla_normalized, mul_one]

/-- Trace the lost register out of an outer product. -/
def erase (u v : E → R → ℂ) (r s : R) : ℂ :=
  ∑ e, u e r * conj (v e s)

/-- Relabel retained rows by logical symbol and aligned sample, then trace out the sample. -/
def decode (ρ : R → R → ℂ) (b c : L) : ℂ :=
  ∑ i, ρ (P.kept (b, h.align a b i)) (P.kept (c, h.align a c i))

omit [Fintype R] in
/-- Exact recovery including coherences between distinct inputs. -/
theorem recover (x y : L → ℂ) (b c : L) :
    h.decode a (erase (P.encode x) (P.encode y)) b c = x b * conj (y c) := by
  unfold decode erase
  rw [Finset.sum_comm]
  calc
    _ = x b * conj (y c) * ∑ e, overlap (ancilla P a e) (ancilla P a e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      unfold overlap
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change h.unpack a (P.encode x e) (b, i) * conj (h.unpack a (P.encode y e) (c, i)) = _
      rw [h.unpack_encode, h.unpack_encode, map_mul]
      ring
    _ = _ := by rw [ancilla_normalized, mul_one]

end Correctable
end Patch

/-- Computational basis amplitude. -/
def ket {X : Type*} [DecidableEq X] (b i : X) : ℂ := if i = b then 1 else 0

theorem overlap_ket [Fintype L] [DecidableEq L] (b c : L) :
    overlap (ket b) (ket c) = if b = c then 1 else 0 := by
  unfold overlap
  rw [Finset.sum_eq_single b]
  · simp [ket]
  · intro i _ hi
    simp [ket, hi]
  · simp

/-- An unaveraged classical record as a product basis vector. -/
def raw [DecidableEq E] [DecidableEq R] (p : E × R) (e : E) (r : R) : ℂ :=
  ket p.1 e * ket p.2 r

/-- Erasing a differing site kills the off-diagonal logical matrix unit.
Even a decoder given the entire reduced matrix cannot distinguish its sign. -/
theorem raw_coherence_zero [Fintype E] [DecidableEq E] [DecidableEq R]
    {p q : E × R} (hne : p.1 ≠ q.1) :
    Patch.Correctable.erase (raw p) (raw q) = 0 := by
  funext r s
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : e = p.1
  · simp [raw, ket, h, hne]
  · simp [raw, ket, h]

end TDCSG.Physics.Code
