/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.BlindSpectrum
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

open TDCSG.Physics.BlindSpectrum

example : ∀ d : ZMod 5 → ℝ,
    (weightedFourierGram p d).charpoly = (weightedFourierGram q d).charpoly := charpoly_eq

example : (weightedFourierGram p (fun j => j.val)).charpoly =
    (weightedFourierGram q (fun j => j.val)).charpoly := charpoly_eq _

example : ¬ ∀ j, q j = p (-j) := by simpa using (not_dihedral 0).2

#print axioms five
#print axioms weighted_charpoly_eq
#print axioms fourierGram_apply
#print axioms entry_ne

private def sites := List.range 5

-- Exact Gaussian entries of ten times the Fourier Gram matrix.
private def entry (i j : ℕ) : GaussianInt :=
  if i = j then 10 else ⟨0, if (i + 5 - j) % 5 % 2 = 0 then 1 else -1⟩

private def sign (permutation : List ℕ) : GaussianInt :=
  let inversions := permutation.zipIdx.foldl
    (fun count (k, i) => count + (permutation.drop (i + 1)).countP (· < k)) 0
  if inversions % 2 = 0 then 1 else -1

private def principalMinor (a h : ℕ) (s : List ℕ) : GaussianInt :=
  let relabel k := (a * k + h) % 5
  let t := s.map relabel
  (t.permutations.map fun perm => sign (perm.map (fun k => t.idxOf k)) *
    ((t.zip perm).map (fun (i, j) => entry i j)).prod).sum

-- Coefficients in descending degree. A diagonal contributes one mass per used index.
private def coefficients (a h : ℕ) (d : List ℕ) : List GaussianInt :=
  let mass (i : ℕ) : ℕ := d[i]!
  (List.range 6).map fun k =>
    let minors := sites.sublists.filter (fun s => s.length == k)
    (-1) ^ k * (minors.map fun s => principalMinor a h s *
      ((s.map fun i => (mass i : GaussianInt)).prod)).sum

#guard (List.range 6).map (fun k => principalMinor 1 0 (List.range k)) ==
  [1, 10, 99, 970, 9401, 90050]

#guard coefficients 1 0 [1, 1, 1, 1, 1] == [1, -50, 990, -9700, 47005, -90050]
#guard coefficients 1 0 [0, 1, 2, 3, 5] == [1, -110, 4059, -59170, 282030, 0]
#guard coefficients 2 0 [1, 2, 3, 5, 8] == [1, -190, 12771, -377330, 4869718, -21612000]

#guard [[1, 1, 1, 1, 1], [0, 1, 2, 3, 5], [1, 2, 3, 5, 8]].all fun d =>
  sites.all fun shift =>
    let rotated := sites.map fun i => d[(i + shift) % 5]!
    [1, 2, 3, 4].all fun a =>
      sites.all fun h => coefficients a h rotated == coefficients 1 0 d

-- Coefficients of u and v in the actual masses after subtracting 1/5 and multiplying by 50.
private def deviations : List (ℤ × ℤ) := [(0, 0), (1, 0), (0, 1), (0, -1), (-1, 0)]

private def distanceCoefficients (a h : ℕ) : ℤ × ℤ :=
  sites.foldl (fun (u, v) j =>
    let (up, vp) := deviations[(a * j + h) % 5]!
    let (uq, vq) := deviations[(3 * j) % 5]!
    let (du, dv) := (up - uq, vp - vq)
    -- Here v > 2u > 0, so a nonzero v coefficient decides the sign.
    if dv < 0 || (dv == 0 && du < 0) then (u - du, v - dv) else (u + du, v + dv)) (0, 0)

#guard sites.map (distanceCoefficients 1) == [(0, 4), (2, 4), (2, 2), (2, 2), (2, 4)]
#guard sites.map (distanceCoefficients 4) == [(0, 4), (2, 2), (2, 4), (2, 4), (2, 2)]
