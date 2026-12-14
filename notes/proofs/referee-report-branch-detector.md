# Review of branch fidelity and simultaneous adjoint tests

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The two developments pass review. A single analytic loop can give constant
Hermitian fidelity of nonzero finite-dimensional branch readings only at
fidelity one. On the matched simplex code, requiring both each selector
and its adjoint gives the same sharp squared error as requiring symmetric
selectors. Positivity increases that error at every nonsingular nonzero
overlap. Both developments and their examples are available through
`import TDCSG`.

## Branch fidelity after one loop

- `Along` uses the existing scalar `Lift`, which requires an actual
  continuous path of analytic elements projecting to the given base path at
  every time. `along_iff_coord` uses finite basis coordinates, constant
  readings, and closure of scalar lifts under addition and multiplication.
  This supplies one common base loop and genuine transport of polynomial
  identities. Uniqueness makes the lift of the zero germ return as zero.
  [Scalar lift](../../TDCSG/Continuation/BridgeLift.lean) ·
  [Readings and polarization](../../TDCSG/Continuation/BranchDetectorPolarization.lean)
- Polarization differentiates the zero pairing in directions $1$ and
  $i$. Adding the equations with the appropriate factor of $i$ retains
  only the complex-linear slot. Iterating this argument gives all the
  derivatives of the pairing with the left vector frozen. Analytic
  uniqueness then gives the zero germ. With the terminal vector frozen
  at the base point, continuation of that one reading would contradict
  its positive squared norm. For positive fidelity, the same
  polarization on a common disk gives the swap identity on the entire
  complex span of the local tensors.
  [Rigidity proof](../../TDCSG/Continuation/BranchDetector.lean)
- The fibre condition makes the map from $y$ to its pairing with $v$
  and the quotient of $v\otimes y$ injective. A left inverse gives the
  linear system with identity matrix at $v$. Its determinant and
  adjugate have homogeneous degrees $d$ and $d-1$ in dimension $d$.
  The proof multiplies each transported equation and each incidence
  test by the determinant before using the homogeneous ideal. This
  handles singular inputs and ensures that the resulting polynomial
  witness is nonzero at $v$. The successors are algebraic incidences.
  The proof needs no continuation of the terminal germ around a second
  loop.
  [Adjugate](../../TDCSG/Continuation/BranchDetectorAdjugate.lean) ·
  [Successor and chain](../../TDCSG/Continuation/BranchDetectorChain.lean)
- Unit vectors in the chain have diagonal Gram moduli one and adjacent
  moduli $\sqrt c$. In the gap induction, the factor being divided out
  is a positive earlier entry, and $c\le1$ bounds each successive
  modulus by $\sqrt c$ times the preceding modulus. Any two different
  chain indices therefore have pairing modulus at most $\sqrt c<1$.
  A convergent subsequence in the compact unit sphere would have
  consecutive pairings approaching one. The compact-chain result
  itself applies in any complex inner product space with the stated
  compactness.
  [Gram recursion](../../TDCSG/Continuation/BranchDetectorGram.lean)
- If the terminal germ is nonzero, the initial germ is nonzero by
  zero transport in each basis coordinate. At nearby points where both
  values are nonzero, prepend a segment to the base point and append its
  reverse. The two endpoint representatives give the local segment
  lifts separately. This permits isolated zeros at the marked point.
  The zero pair is a genuine degenerate case in which the fidelity
  equation imposes no constraint on its parameter. The square-root
  controls exhibit both a scalar sign change that preserves the line
  and two distinct paired lines that are orthogonal at $1$. Multiplying
  the scalar branch by $z-1$ also gives a branch change with coincident
  zero marked values.
  [Proof guide](holonomy-branch-detector.md) ·
  [Square-root controls](../../TDCSG/Continuation/BranchDetectorExamples.lean)

The finite-dimensional obstruction concerns the normalized Hermitian
overlap on an open neighbourhood. The infinite-dimensional logarithmic
example in the guide gives intermediate constant fidelity by the
exponential kernel. Its normalized Gram chain escapes compactness.
A two-line detector can be tested pointwise on the loop and pass
orthogonality there even though the overlap varies transversely.

## Simultaneous adjoint tests on the simplex code

- The tested pairing holds for all ambient input pairs. It forces the
  adjoint family to sum to identity as well. Averaging preserves the
  identity sum and the uniform error bound and produces a symmetric
  family. These are everywhere-defined algebraic linear maps on complex
  inner product spaces. The attaining maps are built from rank-one maps
  and the identity. The orthonormal right labels reduce the squared
  norm on any coherent code input to the weighted sum of the squared
  column errors. In particular the test includes components outside
  the left input span.
  [Definitions and reduction](../../TDCSG/Physics/SimplexAdjointLower.lean) ·
  [Coherent code bound](../../TDCSG/Physics/SimplexDetector.lean)
- The shifted pairing identity uses symmetry to cancel the terms
  involving maps and uses the ambient identity sum to allow one common
  shift for each input column. For $m=k+1$ and $T=\|\sum_{i\ne j}u_i\|$,
  the chosen shift gives the correct test vector length $(mT-b)/k$ and
  $k$ wrong test vector lengths $b$. Applying absolute value to the
  total real pairing gives a lower bound for both signs of $r$.
  $T$ is positive throughout the closed admissible range, including the
  singular left endpoint. The lower bound uses only the common overlaps
  and the map conditions.
  [Shifted lower bound](../../TDCSG/Physics/SimplexAdjointLower.lean)
- In the interior, the simplex blocks make the two signed correct
  components proportional to $(ka,-b)$, with factor $c/T$ in the
  notation of the guide. The negative sign in the second component
  gives $kd-Y=c$. The wrong-column identity then gives the same
  squared error as the correct column. At $r=-1/k$ the input vectors
  sum to zero and the scaled rank-one maps sum to the projection
  onto their span. Dividing the complementary projection equally
  gives the ambient identity sum and remains positive. At $r=1$ all
  left vectors coincide and $I/m$ attains the lower bound.
  [Attainment, including endpoints](../../TDCSG/Physics/SimplexAdjointAttain.lean)
- The strict negative-overlap comparison uses $0<b<1$. The positive
  comparison uses the root of the positive optimizer's quadratic
  and a strict bound on the ratio of its two residuals. The comparison
  gives equality exactly at $-1/k,0,1$. For the forward-only action,
  the dual frame exists throughout the interior and the complement
  of its identity on the input span can be shared among the selectors.
  For three labels at $17/20$, the two-test optimum
  $289(19-\sqrt{37})/14580$ lies strictly between $1/4$ and the
  symmetric trial error $41/144$. The positive optimum is $13/45$.
  [Positivity and forward action](../../TDCSG/Physics/SimplexAdjoint.lean) ·
  [Three-label checks](../../TDCSG/Physics/SimplexAdjointThree.lean) ·
  [Positive optimum](../../TDCSG/Physics/SimplexDetectorThree.lean)

The common real overlap and orthonormal opposite labels are essential
to the stated sharp formula. An explicit oblique reflection between
two moving lines is a useful link between the developments. The
reflection's norm records how oblique the two projective branches
are, while the simplex action test measures the cost of approximating
selectors with adjoints. A next concrete test is three labels with
fixed overlap magnitudes and variable phase of the cyclic product
of their pairings.

## Annulus arguments

These four arguments were checked separately from the Lean proof.

- In the qubit proof the determinant is nonvanishing with odd winding.
  Dividing by its square root gives half-integer Laurent exponents.
  Opposite boundary log-norm differences are odd. The harmonic solution
  therefore has zero circular mean and zero conjugate period. The
  balancing preserves the product of opposite norms. Parseval compares
  the two boundary means with the unit-circle mean, giving the sharp
  bound by taking the smaller annulus to the original one.
- The holomorphic oblique reflection has squared Hilbert–Schmidt norm
  $2(1+c(w))/(1-c(w))$, where $c(w)$ is fidelity. Its odd Laurent modes
  give the same bound. Monotone convergence of the weighted Laurent
  energies to the boundary radii establishes the equality case on the
  open annulus. Equality leaves only modes $+1,-1$ and forces unitary
  values on the unit circle. If $U=wA+w^{-1}B$, this gives $B=A^*$.
  The involution identities make $A$ a rank-one partial isometry
  between orthogonal lines, yielding the projective $(1,w)$ model.
- For the square $d$-ray frame, the determinant winding $N$ is
  congruent to $d(d-1)/2$ modulo $d$. The Fourier-transformed columns
  thus occupy the centered Laurent classes $k-(d-1)/2+d\mathbb Z$
  up to order. Balancing with a holomorphic function whose modes
  exclude multiples of $d$ leaves the determinant exactly unchanged.
  The unit-circle energy product is at least one by Hadamard and
  Jensen, and the two-circle energy bound follows by Parseval and
  the arithmetic-geometric mean inequality. The weighted monomials
  attain the determinant bound in the limit at both radial edges.
- For $d\ge2$ and $L=\log R>0$, the extra monomial and a radial
  rescaling increase the two endpoint log-determinant values to
  first order. The sum of the extra-coordinate derivatives is
  $\cosh((3d-1)L)-\cosh((d+1)L)>0$. A suitable rescaling makes
  the two derivatives equal. Continuity on endpoint intervals and
  strict slack on the remaining closed interior interval then
  improve the worst determinant. This establishes the improvement
  from dimension $d$ to $d+1$. Optimality at larger dimensions
  and the proposed general estimate for powers of the reflection
  remain open.

## Verification

The aggregate `lake build TDCSG` passed 10,126 jobs, with 20 existing
unused-tactic warnings in the eightfold and twelvefold radius files.
The `lake test` run passed 4,654 engine checks. PILean checked 16
animations with zero errors and no pair of labels closer than three
pixels.
Lean 4.36.0 checked the ten source files separately and seven fresh
downstream examples through `import TDCSG`. The examples exercise the
nonzero-germ theorem at a marked zero, the vacuous zero pair, positive
fidelity off the unit circle, errors below the positive- and
negative-overlap optima, all three equality points, and the attainable
positive endpoint. The source scan found no proof placeholders,
`native_decide` or new axioms.

All 81 public roots passed `#check` and `#print axioms`. The two exports
contained every root with its expected declaration kind, and the
default Lean kernel replayed both from an empty environment. The only
axioms in either export and in the declaration audit were `propext`,
`Classical.choice` and `Quot.sound`.

| Batch | Roots | Export bytes | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Branch detector | 47 | 339,227,023 | 37,778 | 9,919 | 960 | 1,066 | 962 |
| Simplex adjoint | 34 | 170,363,451 | 20,895 | 6,768 | 768 | 854 | 770 |

### Reproducing the replay

Use the [declaration-kind procedure](referee-report-walls-star.md#reproducing-the-replay)
with this module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.BranchDetector, `TDCSG.Continuation.BranchDetectorAdjugate,
    `TDCSG.Continuation.BranchDetectorChain, `TDCSG.Continuation.BranchDetectorExamples,
    `TDCSG.Continuation.BranchDetectorGram, `TDCSG.Continuation.BranchDetectorPolarization,
    `TDCSG.Physics.SimplexAdjoint, `TDCSG.Physics.SimplexAdjointAttain,
    `TDCSG.Physics.SimplexAdjointLower, `TDCSG.Physics.SimplexAdjointThree].contains m
```

Save the inventory source as `.lake/BranchDetectorRoots.lean` with
`import TDCSG`. Run the build, audit through the top-level import, and
replay the two batches from the repository root.

```bash
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
d=$(mktemp -d .lake/branch-detector-replay.XXXXXXXX)
caffeinate -i lake env lean .lake/BranchDetectorRoots.lean > "$d/roots.log"
for batch in branch simplex; do
  case "$batch" in
    branch) module=TDCSG.Continuation; prefix=$module.BranchDetector ;;
    simplex) module=TDCSG.Physics; prefix=$module.SimplexAdjoint ;;
  esac
  awk -v prefix="$prefix" '$1 == "ROOT" && index($2, prefix) == 1 {print $3}' \
    "$d/roots.log" | LC_ALL=C sort -u > "$d/$batch.names"
  {
    printf 'import TDCSG\n'
    sed 's/^/#check /' "$d/$batch.names"
    sed 's/^/#print axioms /' "$d/$batch.names"
  } > "$d/$batch.lean"
  caffeinate -i lake env lean "$d/$batch.lean" > "$d/$batch.axioms"
  caffeinate -i lake env leanexport "$module" -- $(cat "$d/$batch.names") > "$d/$batch.ndjson"
  caffeinate -i lake env leanchecker --from-export "$d/$batch.ndjson"
done
```

<details>
<summary>Downstream Lean examples</summary>

```lean
import TDCSG

open Filter Topology
open scoped InnerProductSpace TensorProduct
open TDCSG.Continuation.AnalyticPath TDCSG.Continuation.AnalyticPath.BranchDetector

-- A real branch change with a coincident marked value: both germs vanish at one.
example :
    ∃ (γ : Path (1 : ℂ) 1) (f g : ℂ → ℂ),
      Along γ f g ∧ f 1 = 0 ∧ g 1 = 0 ∧
      ¬ (∀ᶠ z in 𝓝 (1 : ℂ), f z = g z) ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), f z ≠ 0 ∧ ∃ a : ℂ, a ≠ 0 ∧ g z = a • f z := by
  obtain ⟨γ, a, ha, _, hsq, _⟩ := squareRoot_scalar
  let f := fun z : ℂ ↦ (z - 1) * a z
  let g := fun z : ℂ ↦ (z - 1) * (-a z)
  have h : Lift γ f g := (entire γ (f := fun z ↦ z - 1)
    (fun _ ↦ analyticAt_id.sub analyticAt_const)).mul (ha LinearMap.id)
  have hl : Along γ f g := by
    simpa only [smul_eq_mul, mul_one, zero_add] using along_affine (0 : ℂ) 1 h
  have hf : ∀ᶠ z in 𝓝[≠] (1 : ℂ), f z ≠ 0 := by
    have h₀ : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 0 :=
      IsOpen.eventually_mem isOpen_compl_singleton (by simp)
    have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ≠ (1 : ℂ) := self_mem_nhdsWithin
    filter_upwards [hsq.filter_mono nhdsWithin_le_nhds,
      h₀.filter_mono nhdsWithin_le_nhds, hd] with z hz hz0 hz1
    exact mul_ne_zero (sub_ne_zero.mpr hz1) (fun he ↦ hz0 (by simpa [he] using hz.symm))
  have hn : g = -f := by ext z; simp [f, g, Pi.neg_apply]
  have hg : ¬ ∀ᶠ z in 𝓝 (1 : ℂ), g z = 0 := by
    intro he
    have hbad : ∀ᶠ z in 𝓝[≠] (1 : ℂ), False := by
      filter_upwards [hf, he.filter_mono nhdsWithin_le_nhds] with z hz he'
      exact hz (by simpa [hn] using he')
    exact hbad.exists.choose_spec
  refine ⟨γ, f, g, hl, by simp [f], by simp [g], ?_, (rigidity_germ (c := 1) hl hg ?_).2⟩
  · intro he
    have hbad : ∀ᶠ z in 𝓝[≠] (1 : ℂ), False := by
      filter_upwards [hf, he.filter_mono nhdsWithin_le_nhds] with z hz he'
      rw [hn, Pi.neg_apply] at he'
      exact hz (by linear_combination he' / 2)
    exact hbad.exists.choose_spec
  · simp [hn, RCLike.inner_apply]

-- A zero germ can be paired with itself and gives no numerical constraint.
example (γ : Path (0 : ℂ) 0) (c : ℝ) :
    Along γ (0 : ℂ → ℂ) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ‖⟪(0 : ℂ → ℂ) z, (0 : ℂ → ℂ) z⟫_ℂ‖ ^ 2 =
        c * (‖(0 : ℂ → ℂ) z‖ * ‖(0 : ℂ → ℂ) z‖) ^ 2 := by
  refine ⟨?_, Eventually.of_forall fun _ ↦ by simp⟩
  intro L
  simpa only [Function.comp_def, Pi.zero_apply, map_zero] using
    entire γ (f := fun _ ↦ 0) (fun _ ↦ analyticAt_const)

-- Opposite square-root rays have strictly positive fidelity off the unit circle.
example {u z : ℂ} (hs : u ^ 2 = z) (hz : ‖z‖ ≠ 1) :
    0 < ‖⟪pair u, pair (-u)⟫_ℂ‖ ^ 2 / (‖pair u‖ * ‖pair (-u)‖) ^ 2 := by
  rw [pair_fidelity hs]
  exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hz.symm) (by positivity))

namespace TDCSG.Physics.Holography.SimplexDetector.Adjoint

-- A nonpositive three-label effect family cannot pass both tests below the optimum.
example :
    ¬ Tested (Three.left (17 / 20)) Three.basis (1 / 4) := by
  intro h
  have he := three_positive.1.2 h
  have hs : Real.sqrt 37 < 25 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)]
  nlinarith

-- A negative overlap is a real positive-error problem even without positivity.
example :
    ¬ Tested (Three.left (-1 / 4)) Three.basis 0 := by
  intro h
  have he := (three (-1 / 4) (by norm_num) (by norm_num)).2 h
  unfold value amplitude at he
  have hn : (2 : ℝ) ^ 2 * (-1 / 4) ≠ 0 := by norm_num
  have hd : 0 < Real.sqrt (2 + 2 * (2 - 1) * (-1 / 4)) +
      (2 - 1) * Real.sqrt (2 * (1 - (-1 / 4)) / (2 + 1)) := by positivity
  exact (div_pos (sq_pos_of_ne_zero (div_ne_zero hn hd.ne'))
    (by norm_num)).not_ge he

-- All three equality cases hold for the positive and symmetric value formulas.
example :
    value 2 (-1 / 2) = optimum 2 (-1 / 2) ∧
    value 2 0 = optimum 2 0 ∧ value 2 1 = optimum 2 1 := by
  exact ⟨(equality_iff le_rfl le_rfl (by norm_num)).2 (Or.inl rfl),
    (equality_iff le_rfl (by norm_num) (by norm_num)).2 (Or.inr (Or.inl rfl)),
    (equality_iff le_rfl (by norm_num) le_rfl).2 (Or.inr (Or.inr rfl))⟩

-- The lower singular endpoint is attained by a positive measurement on a distinct frame.
example :
    IsLeast {E | Realizable (Three.left (-1 / 2)) Three.basis E} (1 / 9) :=
  Three.planar_limit

end TDCSG.Physics.Holography.SimplexDetector.Adjoint
```

</details>
