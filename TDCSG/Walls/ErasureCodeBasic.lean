/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Group
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# A known erased register followed by a collective disk permutation

The encoding columns have arbitrary complex amplitudes on binary tuples.
Erasing a known position gives two branches, one for each possible lost bit.
The same physical permutation acts in every surviving position. Different
branches and the two sides of an overlap may use different permutations.
-/

@[expose] public section

open scoped ComplexConjugate

namespace TDCSG.Five

variable {n K : ℕ}

/-- Orthonormal logical columns on the binary register space. -/
def ErasureIsometry (V : Fin K → (Fin (n + 1) → Bool) → ℂ) : Prop :=
  ∀ k l, ∑ x, conj (V k x) * V l x = if k = l then 1 else 0

/-- Conditional amplitude on the surviving ordered positions. -/
noncomputable def erasureSlice (V : Fin K → (Fin (n + 1) → Bool) → ℂ)
    (i : Fin (n + 1)) (b : Bool) (k : Fin K) (x : Fin n → Bool) : ℂ :=
  V k (i.insertNth b x)

/-- The overlap of two error branches. A term contributes exactly when the
two physical output tuples agree at every surviving position. -/
noncomputable def erasureOverlap (V : Fin K → (Fin (n + 1) → Bool) → ℂ)
    (i : Fin (n + 1)) (b b' : Bool) (A B : ℂ) (g h : Equiv.Perm ℂ) (k l : Fin K) : ℂ :=
  ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    if ∀ j, g (if x j then B else A) = h (if y j then B else A) then
      conj (erasureSlice V i b k x) * erasureSlice V i b' l y
    else 0

/-- Knill–Laflamme equations at each known erasure position, for every
pair of lost bits and every pair of actual disk permutations. -/
def ErasureKL (r : ℝ) (A B : ℂ) (V : Fin K → (Fin (n + 1) → Bool) → ℂ) : Prop :=
  ∀ i b b' (g h : GG 5 5 r r), ∃ c : ℂ, ∀ k l,
    erasureOverlap V i b b' A B g.val h.val k l = if k = l then c else 0

/-- The same equations for every collective permutation of the plane. -/
def ErasureConditionalKL (A B : ℂ) (V : Fin K → (Fin (n + 1) → Bool) → ℂ) : Prop :=
  ∀ i b b' (g h : Equiv.Perm ℂ), ∃ c : ℂ, ∀ k l,
    erasureOverlap V i b b' A B g h k l = if k = l then c else 0

theorem ErasureConditionalKL.erasureKL {A B : ℂ}
    {V : Fin K → (Fin (n + 1) → Bool) → ℂ} (h : ErasureConditionalKL A B V) (r : ℝ) :
    ErasureKL r A B V := fun i b b' g g' ↦ h i b b' g.val g'.val

/-- Two translates of the physical alphabet overlap at exactly one site.
This allows a collision of opposite bits as well as of like bits. -/
def ErasureSingleton (r : ℝ) (A B : ℂ) : Prop :=
  ∃ (g h : GG 5 5 r r) (z : ℂ), g.val '' ({A, B} : Set ℂ) ∩ h.val '' ({A, B} : Set ℂ) = {z}

private theorem pair_of_two_mem {x y a b : ℂ} (hx : x ∈ ({a, b} : Set ℂ))
    (hy : y ∈ ({a, b} : Set ℂ)) (hne : x ≠ y) : ({a, b} : Set ℂ) = {x, y} := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  grind

/-- Absence of singleton intersections is exactly the block condition.
Two translates of the alphabet must coincide or be disjoint. -/
theorem not_erasureSingleton_iff {A B : ℂ} {r : ℝ} (hAB : A ≠ B) :
    ¬ ErasureSingleton r A B ↔ ∀ g h : GG 5 5 r r,
      g.val '' ({A, B} : Set ℂ) = h.val '' ({A, B} : Set ℂ) ∨
      Disjoint (g.val '' ({A, B} : Set ℂ)) (h.val '' ({A, B} : Set ℂ)) := by
  simp only [ErasureSingleton, Set.image_insert_eq, Set.image_singleton]
  constructor
  · intro hc g h
    by_cases hd : Disjoint ({g.val A, g.val B} : Set ℂ) {h.val A, h.val B}
    · exact .inr hd
    obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.mp hd
    left
    by_contra hne
    refine hc ⟨g, h, z, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hz, hz'⟩)⟩
    rintro y ⟨hy, hy'⟩
    rw [Set.mem_singleton_iff]
    by_contra hyz
    exact hne ((pair_of_two_mem hy hz hyz).trans (pair_of_two_mem hy' hz' hyz).symm)
  · rintro h ⟨g, g', z, hz⟩
    rcases h g g' with he | hd
    · rw [he, Set.inter_self] at hz
      have hm (x : ℂ) (hx : x ∈ ({g'.val A, g'.val B} : Set ℂ)) : x = z :=
        Set.mem_singleton_iff.mp (hz ▸ hx)
      exact hAB (g'.val.injective ((hm _ (by simp)).trans (hm _ (by simp)).symm))
    · rw [Set.disjoint_iff_inter_eq_empty.mp hd] at hz
      exact Set.singleton_nonempty z |>.ne_empty hz.symm

end TDCSG.Five
