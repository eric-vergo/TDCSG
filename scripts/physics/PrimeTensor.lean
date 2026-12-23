/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.PrimeTensorInverse
import TDCSG.Physics.PrimeTensorPolynomial
import TDCSG.Physics.BlindSpectrum
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

open TDCSG.Physics.PrimeTensor TDCSG.Physics.BlindSpectrum
open scoped ComplexConjugate

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem pentagon : Geometric band 1 (-1) (Complex.I / 10) := by
  refine ⟨one_ne_zero, by simp, by simp, by norm_num [map_ofNat, neg_div], ?_⟩
  intro k hk
  simp [band, hk]

example : (cut (fourierGram p) {0, 1}).rank = 1 := by
  have he : fourierGram p = circ band := by ext; simp [fourierGram, circ, dft_p]
  rw [he]
  exact pentagon.pair (by decide)

example : (cut (fourierGram q) {0, 3}).rank = 1 := by
  have he : fourierGram q = circ (band ∘ double) := by
    ext
    simp [fourierGram, circ, dft_q]
  have hg : Geometric (band ∘ double) 3 (-1) (Complex.I / 10) := by
    refine ⟨by decide, pentagon.2.1, pentagon.2.2.1, pentagon.2.2.2.1, ?_⟩
    intro k hk
    rw [Function.comp_apply, show double (k * 3) = k from
      (by decide : ∀ k : ZMod 5, double (k * 3) = k) k]
    simp [band, hk]
  rw [he]
  exact hg.pair (by decide)

#print axioms cut_submodular
#print axioms pair_of_cut
#print axioms cut_iff
#print axioms TDCSG.Physics.PrimeTensor.weighted_charpoly_eq
#print axioms pivot_outgoing
#print axioms character_of_pivot
#print axioms irreducible_circ

-- Independent rank test by vanishing rectangles around a nonzero entry.
private def rankOne (f : List GaussianInt) (s : List ℕ) : Bool := Id.run do
  let entry (i j : ℕ) := f[(i + f.length - j) % f.length]!
  let t := (List.range f.length).filter (!s.contains ·)
  for i in t do
    for j in s do
      if entry i j != 0 then
        return t.all fun k => s.all fun l => entry k l * entry i j == entry k j * entry i l
  return false

private def hasCut (f : List GaussianInt) : Bool :=
  (List.range f.length).sublists.any fun s =>
    2 ≤ s.length && 2 ≤ f.length - s.length && rankOne f s

private def hasPair (f : List GaussianInt) : Bool :=
  (List.range (f.length - 1)).any fun j => rankOne f [0, j+1]

-- Compare successive ratios by cross multiplication, checking all bands first.
private def geometric (f : List GaussianInt) : Bool :=
  (List.range f.length).any fun a =>
    let g (k : ℕ) := f[(a * k) % f.length]!
    a.gcd f.length == 1 && f.tail.all (· != 0) &&
      (List.range (f.length - 2)).all fun k => g (k+2) * g 1 == g (k+1) * g 2

private def bands (half : List GaussianInt) : List GaussianInt :=
  [12] ++ half ++ half.reverse.map (fun z => ⟨z.re, -z.im⟩)

private def choices : ℕ → List (List GaussianInt)
  | 0 => [[]]
  | m+1 =>
    let z : List ℤ := [-1, 0, 1]
    (choices m).flatMap fun tail => z.flatMap fun x => z.map fun y => ⟨x, y⟩ :: tail

private def census (m : ℕ) : ℕ × ℕ × ℕ :=
  (choices m).foldl (fun (count, hits, errors) l =>
    let f := bands l
    let h := hasCut f
    (count + 1, hits + h.toNat, errors + (h != hasPair f || h != geometric f).toNat))
    (0, 0, 0)

#guard census 2 == (81, 14, 0)
#guard census 3 == (729, 20, 0)

-- Composite order with a dense cross block and no two-site cut.
private def nine := bands [1, 1, ⟨0, 1⟩, 1]
#guard rankOne nine [0, 3, 6] && !hasPair nine && !geometric nine

-- Constant absolute values alone do not imply a cut.
#guard !hasCut (bands [1, ⟨0, 1⟩])
