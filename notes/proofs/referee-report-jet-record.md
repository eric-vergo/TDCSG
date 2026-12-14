# Independent review of finite jet obstructions and record recovery

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I checked the five Lean modules and their proof guides. The finite jet
criterion, two-letter operator optimum and uniform three-letter loss
pass review. The analytic application to the detuned kernel and the
channel arguments remain written proofs. Both groups of declarations
are public through `TDCSG` and their topic imports.
[Jet guide](holonomy-jet-obstruction.md) · [Record guide](physics-record-holonomy.md)

## Finite jet obstruction and detuned frequencies

The algebraic argument needs characteristic zero in two places. A line
of periods follows from the infinite sequence of natural multiples of
one period, and vanishing everywhere determines a polynomial over the
resulting infinite field. Each difference drops the total degree by at
least one. Induction then uses the independent choices from the
remaining blocks. Repeated blocks are permitted. The characteristic
$p$ control $X^p-X$ on repeated copies of the direction $1$ and the
degree-$d$ control with $d-1$ blocks both give the advertised failures.

The analytic argument lifts derivatives along the same path and
transports all coefficient values as function germs. The coefficient
evaluations in the general theorem need joint faithfulness on a
punctured neighbourhood. The polynomial version supplies this by
infinite evaluation, and rational coefficients follow in the written
argument by clearing denominators. The lift hypothesis supplies every
combined choice, including skips. Individual returns alone give no
such hypothesis. The square-root example has a marked zero and a
nonzero jump nearby, as required by the punctured spanning condition.
The displayed quadratic is a nonzero polynomial relation in the value.
The Wronskian and terminal-count arguments in the guide apply to
analytic germs, with the terminal count referring to identities of
germs. [Jet interpolation](../../TDCSG/Continuation/JetObstructionBasic.lean) ·
[Analytic transport](../../TDCSG/Continuation/JetObstruction.lean) ·
[Collision example](../../TDCSG/Continuation/JetObstructionExamples.lean)

At fixed real detuning $a$, subtracting $a$ from each logit leaves
the difference of the two circle equations unchanged and lowers the
coefficient of $h$ in $Y^2$ by $a$. The compact-box contraction
therefore persists on every strictly feasible interior region.
The winding error is bounded by $1/N$ and the limiting boundary has
zero volume. This gives the distinct-record limit for the auxiliary
step. The physical two-block word uses the even powers. The
coordinate change to the unit triangle has Jacobian
$x'(t)=(a/\sinh a)e^{a(2t-1)}$. Dividing out this common factor
gives the kernel used to analyze complex $a$. I checked the eigenvalue
equation in both directions, including its removable case at $k=0$,
and the fibre identity $V^2=(T+a^2)^{-1}$.
[Tangent geometry and counting](physics-tangent-spectrum.md)

The critical point equation gives simple ramification away from
$T=0$, where the derivative is $1/3$. The relation $T=-a(1+a)$ at a
critical point makes critical values distinct and locally finite.
For bounded $a$ only finitely many sheets can participate in
permutations or windings. The remaining roots each stay in a disk
near one half-odd integral multiple of $\pi$ in the $k$ variable.
The finite-sheet product extends over the whole parameter disk
without zeros and forces the sum of windings to vanish. An access
path followed by a loop around a zero of $V$ gives one specified
winding. Correcting the permutation away from that label and taking
a commutator with a transposition to a fresh label gives a balanced
unit difference. This construction and the critical turns give every
disjoint combination used in the jet blocks. The selected loops also
work with the nonzero scalar poles removed and can realize the needed
changes with zero winding of $c(a)=a/\sinh a$.

High-sheet subtraction has a normally convergent remainder on the
stated shifted half-planes. Its terms reduce to periodic Dirichlet
series in the exponent. At each possible pole the relevant germ is
the constant Laurent coefficient in $s$ before evaluation at any
specific $a$. All loop differences involve finitely many sheets and
are entire in $s$, so the residue returns and the jump in the finite
part is the value of that difference. Scaling a finite part also
adds the term $c^{s_0}\log(c)R$, where $R$ is the residue. The
zero scalar winding is what lets the jump acquire just the common
factor $c^{s_0}$.

For a nonintegral exponent, balanced windings within each residue
class give independent two-sheet changes. At a nonzero integral
exponent, disjoint swaps with an omitted class give independent
changes in the retained coordinates. The Wronskian for each group
follows from constant linear independence of its changes, so those
changes span on a sufficiently small punctured disk. For even period
there is one matched total, with weights $(-1)^{pj}$ at exponent $p$.
The cyclic integrals for $p\ge2$, the uniformly convergent kernel
difference at $p=1$, and the parity recurrence for nonpositive
integers account for that total. In particular, the $p=1$ argument
uses a continuous kernel difference and restores the alternating
value at zero detuning. These steps verify the rank statements,
including reduction of odd periods by doubling and the constant
case at zero. The joint transport test, the covering and rank
calculations, and the real disk count under detuning are mathematical
proofs in the guide. Lean checks the scalar finite jet test and its
example.

## Overlapping erased records

The channel reduction uses an orthonormal family of occupied visible
labels indexed by both logical letter and sector, and a fixed unit
environment record per sector. I made this explicit for encodings
with commuting effects. Diagonalizing the effects produces
orthogonality within each sector. Orthogonality across sectors comes
from the visible ranges. Compressing a decoding isometry to the
correct logical output gives a contraction. Conversely, a family of
isometric blocks gives a decoder by placing each in its own logical
output. Missing visible columns carry zero amplitude and can be
added with private tags. The passage from the contracted columns
to the fidelity of the channel is a written proof.

For two letters, `optimal` requires a supplied frame, normalized real
amplitude rows with nonnegative within-row products and an overlap
whose square is at most one. The formula also includes the case with
zero cross block. The theorem bounds real contractions, which
include the realifications of the physical complex contractions
after the overlap is made real by rephasing. Starting the attaining
rotation with a complex orthonormal pair gives a complex decoder.
The written half-diamond calculation for this witness uses the
resulting coherence multiplier $r$. The ideal entangled projector
forces the lower bound for all decoders, and the sign-flip mixture
gives the matching upper bound.

For three letters, the rotation discrepancy is $16/125$ in squared
modulus for the stated rows and record overlap. The norm deficit
identity charges a contraction both for its deviation from the
transported block and for its missing column mass. Thus wrong-output
leakage cannot evade `three_bound`. The determinants divided by the
three trace norms are $77/1080$, $77/1080$ and $77/2160$, yielding
the uniform subtraction $154/455625$ below $109/135$. The general
full-rank version follows from the weighted squared norm of each
polar alignment difference after padding. At singular blocks the
guide supplies a control in which arbitrary unitary extensions can
give a spurious mismatch. [Two-letter theorem](../../TDCSG/Physics/RecordHolonomy.lean) ·
[Three-letter theorem](../../TDCSG/Physics/RecordHolonomyThree.lean)

Padding each complex contraction in its own summand preserves
cross terms and makes its diagonal term one. All purifications of the
same erased state are then available up to an ancilla unitary.
Pairing the mean with a unit test purification gives the root
fidelity variational formula, with independently chosen polar
alignments for fixed test state. For the example, averaging the test
state under the endpoint symmetry reduces the calculation to a
concave function of one diagonal coordinate. I checked the radical
bounds by squaring rational endpoints and the derivative estimate by
rational interval arithmetic. The resulting simultaneous optimum
lies between $0.8042475976389$ and $0.8042476053634$. Both the
reported interval for the optimum and the interval for its loss
below $109/135$ follow. The sharper optimization and interval are
written results.

## Verification and replay

The aggregate build passed 10,174 jobs on Lean 4.36.0. Its 20
unused-tactic warnings come from the existing eightfold and
twelvefold radius files. The test driver passed 4,654 engine checks.
PILean checked 16 animations, with zero errors and no label pairs
closer than three pixels. Five fresh examples elaborated through
`import TDCSG`. They exercise the nonzero germ at a marked zero, the
same-path second derivative, repeated rational interpolation blocks,
a singular two-letter optimum and the three-letter inequality on
complex Euclidean columns. Separate fresh files also checked the
continuation and physics umbrella imports. The five source files contain no proof
placeholders, `native_decide` or new axioms.

All 33 public roots passed `#check` and `#print axioms`. Both exports
contain every root with the expected declaration kind, and the
default Lean kernel replayed both from an empty environment. The
only axioms in either export and in the declaration audit were
`propext`, `Classical.choice` and `Quot.sound`.

| Batch | Roots | Export bytes | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Jet obstruction | 10 | 335,460,313 | 38,073 | 9,929 | 956 | 1,048 | 958 |
| Record holonomy | 23 | 59,658,064 | 8,998 | 3,775 | 511 | 582 | 513 |

Use the [declaration-kind replay procedure](referee-report-walls-star.md#reproducing-the-replay)
with the root inventory saved as `.lake/JetRecordRoots.lean`,
importing `TDCSG` and using this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.JetObstructionBasic, `TDCSG.Continuation.JetObstruction,
    `TDCSG.Continuation.JetObstructionExamples, `TDCSG.Physics.RecordHolonomy,
    `TDCSG.Physics.RecordHolonomyThree].contains m
```

Then run the two batches from the repository root.

```bash
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
d=$(mktemp -d .lake/jet-record-review.XXXXXXXX)
caffeinate -i lake env lean .lake/JetRecordRoots.lean > "$d/roots.log"
for batch in jet record; do
  case "$batch" in
    jet) module=TDCSG.Continuation; prefix=$module.JetObstruction ;;
    record) module=TDCSG.Physics; prefix=$module.RecordHolonomy ;;
  esac
  awk -v prefix="$prefix" '$1 == "ROOT" && index($2, prefix) == 1 {print $3, $4}' \
    "$d/roots.log" | LC_ALL=C sort -u > "$d/$batch.kinds"
  cut -d ' ' -f1 "$d/$batch.kinds" > "$d/$batch.names"
  {
    printf 'import TDCSG\n'
    sed 's/^/#check /' "$d/$batch.names"
    sed 's/^/#print axioms /' "$d/$batch.names"
  } > "$d/$batch.lean"
  caffeinate -i lake env lean "$d/$batch.lean" > "$d/$batch.axioms"
  xargs caffeinate -i lake env leanexport "$module" -- < "$d/$batch.names" > "$d/$batch.ndjson"
  caffeinate -i lake env leanchecker --from-export "$d/$batch.ndjson"
done
```

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open Filter Topology MvPolynomial
open TDCSG.Continuation.AnalyticPath TDCSG.Continuation.JetObstruction
open TDCSG.Physics.RecordHolonomy

-- Two marked values coincide, while the branch is nonzero on a punctured disk.
example : ∃ f : ℂ → ℂ, f 1 = 0 ∧ ∀ᶠ z in 𝓝[≠] (1 : ℂ), f z ≠ 0 := by
  obtain ⟨f, _, hzero, hs, _⟩ := squareRoot_collision
  refine ⟨f, hzero, ?_⟩
  have hnear : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ≠ 0 :=
    (eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, hnear, eventually_mem_nhdsWithin]
    with z hz hnonzero hne
  intro hf
  rw [hf, zero_pow (by decide : 2 ≠ 0)] at hz
  exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (show z ≠ 1 from hne))) hnonzero) hz.symm

-- The derivative return uses the very same path.
example {x : ℂ} {γ : Path x x} {f g : ℂ → ℂ} (h : Lift γ f g) :
    Lift γ (iteratedDeriv 2 f) (iteratedDeriv 2 g) :=
  h.iteratedDeriv 2

-- Repeated one-variable blocks suffice even over rational coefficients.
example (p : MvPolynomial (Fin 1) ℚ) (hp : p.totalDegree ≤ 2)
    (he : ∀ v : Fin 2 → Fin 1 → ℚ, (∀ i, v i = 0 ∨ v i = 1) → eval (∑ i, v i) p = 0) :
    p = 0 := by
  apply eq_zero_of_blocks p 0 (fun _ ↦ {1}) hp
  · intro i
    rw [Submodule.span_singleton_eq_top_iff]
    intro x
    exact ⟨x 0, funext fun j ↦ by have : j = 0 := Subsingleton.elim ..; simp [this]⟩
  · simpa using he

-- The three-letter loss holds for complex physical columns, viewed over the reals.
example (U V W : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))
    (hU : Contractive U) (hV : Contractive V) (hW : Contractive W) :
    threeFidelity U V W < 109 / 135 :=
  (three_bound hU hV hW).trans_lt (by norm_num)

-- Singular, disjoint rows still attain the two-letter optimum.
example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H × H} (hT : Frame T) :
    IsGreatest {f | ∃ U V : H × H, Contractive U ∧ Contractive V ∧
      f = fidelity 1 0 0 1 0 U V} (1 / 2) := by
  have h := optimal (x := 1) (y := 0) (z := 0) (w := 1) (c := 0) hT
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h
```

</details>

### Connections and next test

Detuned spectra supply loop choices for the obstruction only after
partitioning the frequency labels into disjoint supports. For erased
records, the constraint runs in the opposite direction. Every edge must
share a decoder block with the neighbouring edges. The next Lean test
for continuation is a vector-valued version with a fixed finite basis
and one shared loop per terminal. For recovery, the next discriminating
case is a three-sector triangle with singular blocks. Test equality
using polar maps on their supports before extending them to
unitaries. This would separate a forced incompatibility from a
choice of extension.
