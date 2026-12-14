# Referee report on simultaneous positive detectors

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The sharp squared operator error passes independent review.
`TDCSG.Physics.Holography.SimplexDetector.optimal` is public through
`import TDCSG`. For $m=k+1\ge3$ matched sectors, the theorem
assumes orthonormal right labels and unit left vectors with a common
real overlap $-1/k<r<1$. It minimizes over all positive effects on
the left summing to the ambient identity. The attaining measurement
and lower bound extend to both endpoints for the explicit simplex
family through `Frame.optimal_record`.
[Proof and formulas](physics-simplex-detector.md)

## Mathematical checks

1. The common Gram matrix is $(1-r)I+rJ$, with eigenvalues $1-r$ on
   the sum-zero space and $1+kr$ on the constant line. Both are
   positive in the general theorem's range. This also shows that
   every overlap in that range occurs, by taking the columns of the
   Gram matrix's positive square root. In the downstream check below,
   four left labels in five dimensions have overlap $1/5$ and the
   right labels live in four dimensions. The cardinality hypothesis
   makes the scalar parameter $k$ exactly one less than the number
   of labels.
2. Orthogonality of the right factors makes the product record an
   isometric encoder. For each fixed effect the error columns retain
   their distinct orthogonal right labels, so the squared norm on a
   superposition is a weighted sum of the full column errors. A
   single-label input attains the largest column error. In an
   arbitrary left space, positivity and summation to identity give
   $0\le F_i\le I$. Cauchy–Schwarz for the positive form of $F_i$
   gives $|\langle F_i x,y\rangle|\le\|x\|\|y\|$. Thus the
   algebraically specified effects are bounded contractions and
   extend to the completion if needed.
3. The lower bound uses only correct labels. In the simplex frame
   let $s=\sum_i\operatorname{Re}\langle F_i v,w_i\rangle$ and
   $q=\sum_i\operatorname{Re}\langle F_i w_i,w_i\rangle$. Positivity
   on $w_i-sv$, summed over $i$, gives $q-s^2\ge0$. For each
   fixed $i$ the sum over $j$ of the positive tests at $kw_j+w_i$
   has cross terms totaling zero by centering. The $j=i$ summand
   then gives
   $(k+1)\langle F_i w_i,w_i\rangle\le
   k\sum_j\langle F_i w_j,w_j\rangle$.
   Summing and using the identity resolution gives $q\le k$. The
   lower bound therefore also applies to effects with complex
   entries and components outside the left input span. The
   support inequalities follow by expanding the dot product of the
   proposed error vector with the difference of the two error vectors.
   The resulting expressions are $(-kr)b^2(k-q)$ for the horizontal
   boundary and $b^2(k-t^2)((s-t)^2+q-s^2)$ for the curved boundary.
4. In the attaining family the block of $mF_i$ in the plane
   $(v,w_i)$ is $\left(\begin{smallmatrix}1&t\\t&y\end{smallmatrix}\right)$.
   On the remainder of the simplex span its eigenvalue is
   $z=(k-y)/(k-1)$, and on the unused dimensions it is one.
   The tight simplex frame identity and $\sum_iw_i=0$ give the
   identity resolution after normalization. On a wrong label
   $j\ne i$ the component of $w_j$ perpendicular to $w_i$ has
   squared norm $1-1/k^2$. This contributes the third term of
   `wrong`. On the horizontal branch the correct squared
   numerator exceeds it by $(k^2-1)r^2a^2$. For the curved branch,
   put $x=2t+p$. The stationary equation and $t^2\le k$ imply
   $x^2\ge(2k+1)^2/k\ge12$. After factoring out the common
   square, the right-minus-left quantity in the wrong-label
   comparison is bounded below by
   $9k^2-4k-16=(k-2)(9k+14)+12>0$.
5. At $r=-1/k$ the squared error is $1/m^2$ and the constructed
   correct and wrong columns have equal errors. At $r=1$ all left
   vectors coincide, and equal splitting by $F_i=I/m$ has
   correct squared error $k^2/m^2$ and wrong squared error $1/m^2$.
   In Lean the closed-range theorem takes a simplex frame as input,
   with a perpendicular unit vector even at the singular endpoints.
   The theorem from a common Gram matrix alone uses strict
   inequalities.

## Three-sector control

At $r=17/20$, $b^2=1/10$ and $a=3b$. The positive optimum uses
$(t,y)=(1,1)$. For label $i$, the error on its own left state is
$(b/3)(-5v+w_i)$, giving squared norm $13/45$. The component along
the input state has squared norm $49/225$, so $16/225$ of the squared
norm leaks outside the product code. This control distinguishes the
stated operator error from an error after compression.

With $(t,y)=(5/4,1)$ the block determinant is $-9/16$ before
normalizing by three. The correct and wrong squared errors are
$41/144$ and $217/1152$, respectively. The sum of the symmetric
operators is still the identity. The gain over the positive optimum
is $1/240$ in squared error. `Three.strict_improvement` proves the
existence of this improvement and rules out positive effects at
$41/144$. The optimum over symmetric effects without positivity
remains open in this development.

For Taylor-cut applications one must identify matched products with
orthonormal right labels and the prescribed real left overlaps. The
next test with complex overlaps is to vary the phase of the cyclic
product of three inner products at fixed magnitudes. Its phase
survives independent rephasing of the three labels.

## Public checks

The aggregate command
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed 9,964 jobs, with the 20 existing unused-tactic warnings in
the eightfold and twelvefold radius files.
All five source files passed independent elaboration. The engine
suite passed all 4,654 checks. PILean checked 16 animations with zero
errors and no pair of labels closer than three pixels.

The ten fresh downstream examples below passed from the top-level
import. All 87 public declarations in the five modules passed
`#check` and `#print axioms`. The generated triangle matcher
raised the usual warning about unstable auxiliary names. The
union of the axioms is `propext`, `Classical.choice` and
`Quot.sound`. The source scan found no proof placeholders,
`native_decide` or new axioms.

The default Lean 4.36.0 kernel checked the 166,432,590-byte export
from an empty environment. It contained all roots with their expected
declaration kinds and included 20,838 theorems, 6,764 definitions,
768 inductive types, 854 constructors and 770 recursors.

| Defining module under `TDCSG.Physics` | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `SimplexDetector` | 14 | 4 | 0 | 0 | 0 |
| `SimplexDetectorEffect` | 9 | 3 | 0 | 0 | 0 |
| `SimplexDetectorLower` | 12 | 4 | 1 | 1 | 1 |
| `SimplexDetectorScalar` | 8 | 7 | 1 | 1 | 1 |
| `SimplexDetectorThree` | 16 | 4 | 0 | 0 | 0 |

## Reproducing the checks

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and its [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
with the same environment as the aggregate build and this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Physics.SimplexDetector, `TDCSG.Physics.SimplexDetectorEffect,
    `TDCSG.Physics.SimplexDetectorLower, `TDCSG.Physics.SimplexDetectorScalar,
    `TDCSG.Physics.SimplexDetectorThree].contains m
```

Use both `#check` and `#print axioms` on each root. The name
`Frame.perp'` contains an apostrophe, so parse the name up to the
closing quote before the message text. The
[standalone examples](#downstream-examples) use only `import TDCSG`.
Save the block in a fresh file and pass it to
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`.

### Downstream examples

<details>
<summary>Lean source for the ten checks</summary>

```lean
import TDCSG

open TDCSG.Physics.Holography.SimplexDetector
open scoped InnerProductSpace TensorProduct

noncomputable section

private def standard (i : Fin 5) : EuclideanSpace ℂ (Fin 5) :=
  EuclideanSpace.single i 1

private def fourLeft (i : Fin 4) :=
  (2 / (Real.sqrt 5 : ℂ)) • standard i.castSucc +
    (1 / (Real.sqrt 5 : ℂ)) • standard 4

private def fourRight (i : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  EuclideanSpace.single i 1

private theorem standard_inner (i j : Fin 5) :
    ⟪standard i, standard j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single) i j

private theorem four_common : Common fourLeft (1 / 5) := by
  have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn : (Real.sqrt 5 : ℂ) ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  intro i j
  have hi : i.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last i
  have hj : (4 : Fin 5) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  simp only [fourLeft, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    standard_inner, ite_eq_right hi, ite_eq_right hj, ite_true, Fin.castSucc_inj, map_div₀,
    map_ofNat, Complex.conj_ofReal, map_one, mul_zero, add_zero, zero_add]
  split <;> push_cast <;> field_simp <;> linear_combination -hs

example : IsLeast {E | Realizable fourLeft fourRight E} (optimum 3 (1 / 5)) :=
  optimal (by norm_num) (by norm_num) (by norm_num) (by norm_num) four_common
    EuclideanSpace.orthonormal_single

example (c : Fin 4 → ℂ) :
    ‖record fourLeft fourRight c‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  rw [record_sq EuclideanSpace.orthonormal_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (fourLeft j), four_common j j, ite_eq_left rfl]
  simp

example : IsLeast {E | Realizable (Three.left (-1 / 2)) Three.basis E} (1 / 9) :=
  Three.planar_limit

example : IsLeast {E | Realizable (Three.left 1) Three.basis E} (4 / 9) :=
  Three.coincident_limit

example : Realizable (Three.left 0) Three.basis 0 :=
  Three.orthogonal.1

example : ¬ Realizable (Three.left (-1 / 4)) Three.basis (1 / 37) := by
  intro h
  have := Three.negative.2 h
  norm_num at this

example : Realizable (Three.left (17 / 20)) Three.basis (13 / 45) :=
  Three.positive.1

example : ¬ Realizable (Three.left (17 / 20)) Three.basis (41 / 144) :=
  Three.strict_improvement.1

example (i : Fin 3) :
    (scaledEffect 2 1 1 (Three.basis 0) Three.triangle i).IsPositive :=
  Three.frame.positive (by norm_num) (by norm_num) i

example :
    ‖scaledEffect 2 1 1 (Three.basis 0) Three.triangle (0 : Fin 3)
      (state (3 * Real.sqrt (1 / 10)) (Real.sqrt (1 / 10))
        (Three.basis 0) Three.triangle (1 : Fin 3))‖ ^ 2 = 53 / 40 := by
  rw [Three.frame.incorrect (by decide : (0 : Fin 3) ≠ 1)]
  have hb : Real.sqrt (1 / 10) ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
  unfold wrong axis
  linear_combination 53 * hb / 4
```

</details>
