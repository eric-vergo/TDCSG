# Review of returning membership scans and cyclic branch detectors

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Both developments pass review with the selector argument below.
[Returning scans](walls-scan.md) give the exact fivefold localization
threshold. [Cyclic detectors](tensor-annulus-gram.md) give the sharp
two-coordinate bound on every symmetric open annulus. Both results
are available through `import TDCSG`. The rates for specific scans,
the detector equality cases and the higher-dimensional optimizations
are written mathematics.

## One returning scan

- [Records](../../TDCSG/Walls/ScanBasic.lean) use a signed permutation
  after each observation. The inverse letter has the same closed
  test, and a turn at the centre has bit one. Both inactive branches
  agree by identity and both active branches by one isometry.
  Agreement of a record therefore preserves distance, including on
  every prefix. Reversal inverts the actual word even where it skipped
  turns. The downstream two-turn example starts on both rims, then
  leaves the second disk before that disk is queried.
- [Uniform localization](../../TDCSG/Walls/Scan.lean) uses an
  ultrafilter on finite menus. The second limit is taken after the
  same access word as the first, without interchanging a discontinuous
  word and a limit. At the threshold the first limit avoids the
  exceptional necklace. The strict separator is needed only there,
  since matching bits then force the second word to follow the same
  unrestricted branch. The contradiction uses closedness of the
  invariant union. Below threshold the open ball of common signatures
  supplies two distinct seeds. At radius zero membership already
  distinguishes the two isolated centres.
- [Area](../../TDCSG/Walls/ScanArea.lean) counts first disagreements
  under measure-preserving physical prefixes. With $h=r/(4N+2)$
  the excess area left by the union bound is $\pi h^2$. Excluding
  both edges of each forbidden band from the safe set allows a closed
  ball, so its real-diameter endpoints give the decoder lower bound
  even for the empty word. A bound on all later disagreements from
  that same first split would need more information. For bounded
  returning blocks the expected number is at most the fixed maximum
  block length times the sum of first-split probabilities. Taking
  the displacement constant small makes this expectation less than
  $2t+1$, which also handles $t=0$.
- [The lift](../../TDCSG/Walls/ScanLift.lean) budgets coarse repeats,
  every route, every copy of the local word and all reversals. The
  coarse bits contain the route records. A common coarse class thus
  uses one isometry on the selected route. The downstream examples
  force the coarse alternative for distances at least the target
  ball diameter and verify the nearest-record $2t$ bound directly
  for the actual mismatch function.

### Geometry and errors in the written proof

The [cloud](walls-star-code.md) supplies fixed words on a ball about
$-E$ for both scan steps and both small offsets. The points $P_i$
on the left rim lie in the open right disk. Removing the finite
necklace still allows independent normals transverse to the step.
The [strict endpoint theorem](../../TDCSG/Continuation/AttainmentExact.lean)
applies to both endpoints of each prescribed module translation.
Choose the interval small inside the resulting slack, then the offset
error small relative to its length, then the patch. The two crossing
functions have derivative rows $-\nu_i/(\nu_i\cdot e)$ at the
respective contacts. On a convex patch the integrated derivative
differs from a fixed invertible matrix by less than its least singular
value. The half-open disagreement intervals are therefore stable
under the rim convention.

A Fibonacci denominator $m$ gives a perturbed uniform grid with
at most a bounded number of changed memberships at both ends.
One interval witnesses $cN|x-y|-C$ mismatches after lifting, reducing
$c$ if necessary for the separate coarse alternative on the bounded
union. For protected parity, a return gap $j$ has
$|j\tau-b|\ge1/(3j)$ since the product with the conjugate is a
nonzero integer and $|j\varphi+b|\le\sqrt5 j+1/2$. Alternating
gaps then give linear distance above a constant multiple of $1/N$.
Parity must accumulate the true bits before substitutions. The spin
implementation assumes reliable controls and a classical seed.

For a word of length $N$, a pulled centre has conjugate norm at most
$2N+1$ by summing the translated centre displacements. The quartic
norm of any distinct-centre difference is a positive integer, giving
physical separation at least $1/(4N+2)$. Only $O(N^2)$ centres matter
in a bounded region. The $O(N^4)$ strata of the circle arrangement
include edges, tangencies and vertices. They suffice even for noiseless
adaptive trees because every next branch is fixed on a stratum. This
proves the packing lower bound and supports the independent-flip union
bound for the fixed protected scan. It gives no fast enumeration.

The adaptive step uses the [calibrated product](critical-projection-height.md)
and [strict depth bound](../../TDCSG/Walls/DepthWindow.lean).
Normal, tangent and two internal scales have product one. A scaled
vector of norm $b$ has physical length at most $2bT$ when $NT\ge1$,
so the product inequality bounds $b$ away from zero. The cone in
the Voronoi cell then bounds its covering radius. With $T=N^{-2/3}$
the normal error and squared tangential error are both $O(N^{-4/3})$.
The rounded vector lies in the translation class inside the central
budget, so the short word has slope one and uniform slack. The fixed
patch accommodates every candidate, including a wrong one.

At a feasible honest visit the extreme tests at $\pm3\delta$ first
give $|x-u|=O(\delta)$ by absorption on that patch. A fine grid then
puts every feasible child within $\delta/2$ of the seed. Consecutive
weights satisfy $w_{j+1}\le2w_j$. Each pop of a bad node consumes
a distinct erroneous push, while every good-node pop costs its own
erroneous vote. With $E'$ substitutions the total pop charge is at
most $3E'$. After canceled pushes, final stack and failed root visits,
the terminal weight is at least $(K-C)w_m-7E'$. Choosing the error
fraction small also protects every coarse majority. A strict majority
of terminal estimates is then accurate and the coordinate medians
suffice. No corruption of the stored state or the physical commands is
allowed. The adaptive upper and packing lower exponents still differ.

## Holomorphic branch detectors

The [energy proof](../../TDCSG/Physics/AnnulusGramEnergy.lean)
uses Cauchy transport of $w^{-n}f(w)$ between interior circles, valid
for both signs of $n$ because the closed subannulus avoids zero.
The angular measure in Parseval is normalized. A half-turn kills the
constant term. Every remaining mode has reciprocal growth at least
$r^2+r^{-2}$. The limit at $R$ concerns just a scalar inequality,
so the detector needs no extension to the boundary.

The [two-coordinate proof](../../TDCSG/Physics/AnnulusGram.lean)
uses the Euclidean sum of squared coordinate norms. Its Gram and
fidelity identity requires two nonzero vectors. A positive determinant
guarantee makes the wedge nowhere zero, so each entry of the odd
reflection is a quotient of holomorphic functions there. Hermitian
conjugation enters the energy estimate only. Its squared entry sum
lies between $2$ and $4/m-2$, giving $m\le(2R/(R^2+1))^2$.
The model $(1,w)$ attains the uniform bound on the open annulus.
For $R=2$ that guarantee is $16/25$, and every such detector exceeds
squared overlap $1/3$ somewhere.

### Matching dimension and one extra coordinate in writing

- The alternating projection uses the factor $d!$ for normalized
  wedges. Principal deletion determinants give individual selector
  norms squared by cofactors. The three-label example changes a
  specified label cost at fixed volume. Complex cyclic expectations
  can distinguish conjugate triples with equal principal minors.
- The balancing data have vanishing cyclic sum. The two boundary
  equations for each positive frequency are invertible and smooth
  data give absolute convergence on each closed subannulus. The
  resulting scaling factors multiply to one. The determinant root
  introduces a constant phase under a lifted sheet increment. After
  Fourier mixing, each residue class has a unique shortest mode, even
  when the exponents are half-integral. Although balancing depends on
  the subannulus, the penalty for nonminimal modes stays bounded away
  from zero near the limiting radius. Subsequence convergence in
  mean square and then almost everywhere preserves the determinant
  modulus. Equality in Hadamard and arithmetic–geometric mean fixes
  orthogonal coefficient vectors of the stated lengths. The unmixed
  first column stays on the same ray, so analytic uniqueness of its
  limiting polynomial wedge gives the global classification.
- For exact selectors, the constant determinant of $U^k$ forces the
  first moment of the paired Laurent trace products to vanish. The
  affine interpolant of $\cosh(2n\log r)$ at $-k,d-k$ lies strictly
  below that function in absolute value at all other lattice points.
  Reflection about the closer endpoint gives the lower side of this
  inequality. Discrete Parseval in the label index and the paired
  trace estimates give the sharp cost $\sinh(dL)/(d\sinh L)$.
  At equality the nonnegative gaps for $k=1$ vanish mode by mode.
  Only the two shifts survive and their inverse coefficients are
  the adjoints. The moment equations give ranks $d-1,1$ after the
  partial isometry identities.
- **Selector rigidity requires an inclusion.** With $K_s=\ker A^s$,
  the spaces $K_s^\perp$ and $K_{s-1}^\perp$ have dimensions $d-s$
  and $d-s+1$. Surjectivity between them is impossible. The guide
  proves $AK_s=K_{s-1}$ and uses $A^*A=I-P_{K_1}$ to deduce
  $A(K_s^\perp)\subseteq K_{s-1}^\perp$. Thus $A^j e_0$ is a unit
  vector in $K_{d-j}\cap K_{d-j-1}^\perp$. The closing phase is fixed
  by $U^d=I$. This yields the unweighted monomials in reverse basis
  order, including $d=2$.
- For rectangular monomial frames the Fourier eigenvalues are the
  residue masses times $d/\sum m_k$. The endpoint sum of first
  derivatives under the extra-coordinate perturbation is
  $\cosh((3d-1)L)-\cosh((d+1)L)>0$. The radial adjustment balances
  the two derivatives, and the compact interior retains strict slack.
  The three-coordinate two-sheet example minimizes the worst overlap
  in its stated family. Tensor powers followed by combining equal
  total degrees preserve all pairings and approach volume one
  uniformly. The unrestricted three-coordinate optimum remains open.

Both questions separate the information in a reading from the motion
that produces it. A next test for scans is the largest gap between
actual rim crossings in a fixed cone of normals. For detectors, test
whether the optimized three-coordinate quadratic can be improved by
adding negative Laurent modes in those same coordinates.

## Verification

Lean 4.36.0 checked all six source files separately and through
`lake build TDCSG` with 10,138 jobs. The 20 existing unused-tactic
warnings concern the eightfold and twelvefold radius files.
The `lake test` run passed all 4,654 engine checks. PILean found no
errors in 16 animations and no pair of labels closer than three pixels.
Nine downstream examples used `import TDCSG`. No source contained a
proof placeholder, `native_decide` or a new axiom.

All 71 public roots passed `#check` and `#print axioms`. Explicit
checks of the two generated match helpers produced auxiliary-name
warnings. The default Lean kernel accepted each export from an empty
environment. An independent inventory of the export records confirmed
every root by name and declaration kind. In both audits the only
axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Batch | Roots | Export bytes | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Returning scan | 38 | 373,666,522 | 41,495 | 10,491 | 1,002 | 1,108 | 1,004 |
| Annular Gram | 33 | 283,612,702 | 34,384 | 9,225 | 942 | 1,030 | 944 |

### Reproducing the replay

Use the [declaration-kind inventory](referee-report-walls-star.md#reproducing-the-replay)
with `import TDCSG` and the following selector. Save the inventory
as `.lake/ScanAnnulusRoots.lean`.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.Scan, `TDCSG.Walls.ScanArea, `TDCSG.Walls.ScanBasic,
    `TDCSG.Walls.ScanLift, `TDCSG.Physics.AnnulusGram,
    `TDCSG.Physics.AnnulusGramEnergy].contains m
```

Run from the project root with the dependencies installed.

```bash
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
d=$(mktemp -d .lake/scan-annulus.XXXXXXXX)
caffeinate -i lake env lean .lake/ScanAnnulusRoots.lean > "$d/roots.log"
for batch in scan gram; do
  case "$batch" in
    scan) module=TDCSG.Walls; prefix=$module.Scan ;;
    gram) module=TDCSG.Physics; prefix=$module.AnnulusGram ;;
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

open TDCSG TDCSG.Scan TDCSG.Supercritical Metric

-- The input is on both rims. The first turn takes it off the second disk.
example : bits 2 1 [.aInv, .b] 0 = [true, false] := by
  have hm : (0 : ℂ) ∈ closedBall Letter.aInv.center 1 := by
    norm_num [Letter.center, leftCenter, mem_closedBall, dist_eq_norm]
  have he : Letter.aInv.perm 2 1 0 = -2 := by
    rw [Letter.perm_apply_of_mem hm]
    have h : 2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ) = Real.pi * Complex.I := by
      push_cast
      ring
    simp only [Letter.glob, Letter.factor, Letter.center, leftCenter, h, Complex.exp_pi_mul_I]
    ring
  have hn : (-2 : ℂ) ∉ closedBall Letter.b.center 1 := by
    rw [Letter.center, rightCenter, mem_closedBall, dist_eq_norm,
      show (-2 : ℂ) - 1 = -3 by norm_num]
    norm_num
  simp [bits, hm, he, hn]

-- The centre still fires, even at radius zero.
example : bits 5 0 [.bInv] 1 = [true] ∧ bits 5 0 [.bInv] (-1) = [false] := by
  norm_num [bits, Letter.center, rightCenter, mem_closedBall, dist_eq_norm]

example (f : List Bool → ℂ) :
    ∃ x ∈ closedUnion 2, 1 / 3 ≤ dist x (f (bits 5 2 [.a] x)) := by
  have h := decoder_lower 5 (by norm_num : (0 : ℝ) < 2) [.a] f
  norm_num at h ⊢
  exact h

example {ε : ℝ} (h : 0 < ε) :
    ∃ w, (∀ x, applyWord 5 (necklaceRadius 5) w x = x) ∧
      ∀ x ∈ closedUnion (necklaceRadius 5), ∀ y ∈ closedUnion (necklaceRadius 5),
        ε ≤ dist x y → 0 < score 5 (necklaceRadius 5) w x y := by
  obtain ⟨w, hw, hs⟩ := finite_scan (le_refl (necklaceRadius 5)) h
  exact ⟨w, hw, fun x hx y hy hd ↦
    Nat.pos_of_ne_zero (fun he ↦ hd.not_gt (hs x hx y hy (mismatches_eq_zero.mp he)))⟩

example {r δ : ℝ} {z : ℂ} (hr : necklaceRadius 5 ≤ r)
    (hz : z ∈ openUnion r) (hd : 0 < δ) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ w, (∀ x, applyWord 5 r w x = x) ∧ w.length ≤ C * (N + 1) ∧
      ∀ x ∈ closedUnion r, ∀ y ∈ closedUnion r, 2 * δ ≤ dist x y → N ≤ score 5 r w x y := by
  obtain ⟨C, hC⟩ := lift_scan hr hz hd
  refine ⟨C, fun N ↦ ?_⟩
  obtain ⟨w, hw, hl, hs⟩ := hC N []
  refine ⟨w, hw, by simpa using hl, fun x hx y hy hxy ↦ ?_⟩
  rcases hs x hx y hy with he | ⟨p, hp, q, hq, he, _⟩
  · exact he
  have ht := dist_triangle p z q
  rw [dist_comm z q] at ht
  linarith [mem_ball.mp hp, mem_ball.mp hq]

open TDCSG.Physics.AnnulusGram

example : target 2 = 16 / 25 ∧
    ∀ w ∈ region 2, 16 / 25 ≤ gram (model w) (model (-w)) := by
  have h : target 2 = 16 / 25 := by norm_num [target]
  exact ⟨h, fun w hw ↦ h ▸ (model_bound (by norm_num : (1 : ℝ) < 2) w hw).2⟩

example {f : ℂ → ℂ × ℂ} (hf : DifferentiableOn ℂ f (region 2))
    (hn : ∀ w ∈ region 2, f w ≠ 0) :
    ∃ w ∈ region 2, 1 / 3 < fidelity (f w) (f (-w)) := by
  by_contra! h
  have he : (((2 : ℝ) ^ 2 - 1) / (2 ^ 2 + 1)) ^ 2 ≤ 1 / 3 :=
    (sharp_fidelity (by norm_num : (1 : ℝ) < 2)).2 ⟨f, hf, fun w hw ↦ ⟨hn w hw, h w hw⟩⟩
  norm_num at he

example :
    ((2 : ℝ) ^ 2 + (2 : ℝ)⁻¹ ^ 2) * energy (fun w ↦ w⁻¹) 1 ≤
      energy (fun w ↦ w⁻¹) 2 + energy (fun w ↦ w⁻¹) (2 : ℝ)⁻¹ := by
  refine odd_energy (R := 3) ?_ (fun _ _ ↦ inv_neg) (by norm_num) (by norm_num)
  refine differentiableOn_id.inv ?_
  intro w hw
  exact norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 3⁻¹) hw.1)

-- A nearest attainable record is no farther than twice the substitution budget.
example {n : ℕ} {r : ℝ} {w : List Letter} {x y : ℂ} {a : List Bool} {t : ℕ}
    (ha : a.length = w.length) (hx : mismatches (bits n r w x) a ≤ t)
    (hy : mismatches (bits n r w y) a ≤ mismatches (bits n r w x) a) :
    score n r w x y ≤ 2 * t := by
  have tri (b c a : List Bool) (hb : b.length = a.length) (hc : c.length = a.length) :
      mismatches b c ≤ mismatches b a + mismatches c a := by
    induction a generalizing b c with
    | nil => simp_all [mismatches]
    | cons i a ih =>
      cases b with
      | nil => simp at hb
      | cons j b =>
        cases c with
        | nil => simp at hc
        | cons k c =>
          have hi := ih b c (by simpa using hb) (by simpa using hc)
          cases i <;> cases j <;> cases k <;> simp [mismatches] <;> omega
  unfold score
  have h := tri (bits n r w x) (bits n r w y) a (by simp [ha]) (by simp [ha])
  omega
```

</details>
