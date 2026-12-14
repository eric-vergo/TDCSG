# Independent review of record recovery and first escape

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The worst-input recovery and first-escape results passed independent
review. The Lean results are available through the public physics,
smoothing and aggregate imports.
The channel reduction, sharp witness count, general product law and
escape asymptotics beyond the logarithmic law have written proofs.
[Record proof](physics-record-radius.md) · [Escape proof](smoothing-escape.md) ·
[Physics import](../../TDCSG/Physics.lean) · [Smoothing import](../../TDCSG/Smoothing.lean)

## Worst-input recovery

In the record proof's encoding, occupied visible labels are orthogonal.
Allow one trace-preserving decoder. For any decoder and
probabilities $p_i$, projecting the joint output of
$\sum_i\sqrt{p_i}|i,i\rangle$ onto its ideal value leaves
$\sum_i p_i v_i$. A positive squared-fidelity guarantee on these
inputs gives a real supporting direction by minimizing the norm in
the convex hull of the $v_i$. Its erased marginal is one trial
center. This tests arbitrary decoder isometries, including those that
mix visible letter blocks. The lower bound on half diamond error
follows by measuring the ideal reference projector on a minimizing
diagonal input.

The written construction achieves the bound with at most $m$
decoder ancilla dimensions on the occupied visible space for $m$
sectors. At width $m\ge2$, the matrix trace formula for the overlap
of two purifications attains its trace-norm maximum with one
unitary and zero with a cyclic permutation in the singular bases.
A unitary path and scalar phase give the same real overlap
$\sqrt g$ for every record. The $m=1$ case is perfect. A controlled
unitary on the visible sector realizes the selected purifications.
The residual Gram matrix defines a channel after dividing by
$1-g$ if $g<1$, and the decoded channel is a mixture with identity
weight $g$. Complete trace-norm contraction of channels gives the
matching diamond upper bound on every reference extension. Lean
checks the supporting direction, independent selection and complex
Gram identity. [Center and Gram lemmas](../../TDCSG/Physics/RecordRadius.lean)

An identity term in a discarded-environment Kraus representation
and a readable success branch have different access requirements.
A readable $p\,\mathrm{id}$ has the same success purification for
every input letter, since the output matrix units force their Gram
matrix to be constant $p$. Its erased marginal is dominated by
every $\rho_i$. Conversely a common suboperator and independent
failure tags construct a readable branch. The probability bound
$g\ge p_*+(1-p_*)/K$ follows by calculating the fidelity of this
decoder's identity and complete-dephasing mixture. The family
$p|0\rangle\langle0|+(1-p)|i\rangle\langle i|$ attains the bound
by averaging the pairwise overlaps. In particular, distinct pure
records have zero readable exact-success probability, including
the trine example with a nonzero deterministic fidelity guarantee.

The $d^2$ witness bound uses the real dimension $d^2-1$ of the
trace-one affine space. Compactness and a recurring minimal
inconsistent subfamily let the threshold decrease to the optimum.
The Weyl conjugates of a generic rank-one projector span the full
matrix space by character orthogonality. Removing any projector
permits a traceless perturbation of $I/d$ that increases all the
retained pairings, so the count is sharp with pure records.

For the Cartesian alphabet the positive-operator variational
formula for squared root fidelity supplies finite convex
combinations of witnesses below $(g+\eta)I$. The separating
functional is positive by testing the unbounded negative directions
of the open order interval. Tensoring the witnesses gives the
upper bound even against entangled centers. The proof covers
singular states by positive regularization. Repetition uses a
diagonal subset of the Cartesian alphabet. Its pair bounds follow
by aligning one maximizing pair for the lower bound and
averaging all aligned purifications for the upper bound. They
give the claimed asymptotic when the maximum pair is unique.

For orthogonal columns of the phase table, the uniform diagonal
reference input yields the upper bound for arbitrary correct-output
contractions. Inverting a heaviest phase gives the lower bound on
every input. The trine one-use weights are $(0,1/2,1/2)$, whereas
the two-use repetition weights are $(1/2,1/4,1/4)$.
For the full product the maximum remains $(1/2)^2$. For complex
$z$, the repeated Gram matrix retains the phase of $z^k$.
A rational turn angle would make $2\cos\theta=6/5$ a root of a
monic integer polynomial, whose rational roots are integers. The
irrational angle gives the stated dense range for $z=(3+4i)/10$.
The physical realization prepares a superposition in a strict
three-site orbit and uses a letter-controlled permutation. A
central sign changes only removable letter phases in this example.
[Phase test](../../TDCSG/Physics/RecordRadiusPhase.lean) ·
[Trine examples](../../TDCSG/Physics/RecordRadiusThree.lean)

The optimized fidelity already follows from environment duality
by taking the complementary channel of the encoded noise, which
measures the letter and prepares its erased state. The equality
of optimal half diamond error and minimum worst-input infidelity
also has a general finite-dimensional proof. The contributions here
are the direct bounded-ancilla construction in this model, the
comparison with readable success, the exact witness count and
the phase and repetition examples. The order-$1/2$ sandwiched
Rényi radius uses the negative log of the **squared** fidelity.
[Bény and Oreshkov, Theorem 1](https://arxiv.org/abs/0907.5391) ·
[Picozzi, Eq. (3)](https://arxiv.org/pdf/2611.07344#page=2) ·
[Müller-Lennert et al.](https://arxiv.org/pdf/1306.3142#page=9)

## Smoothing and the escape scale

The Lean law concerns a fixed sufficiently small union of balls
around the finite hard orbit. The radius of each ball is fixed
before the smoothing width tends to zero. Joint width-radius
convergence in `Tail` gives a tracking bound in one uniform
neighborhood of the finite set. When the hard point is at the
acting center, the smooth step preserves its distance exactly.
At the minimizing test a fixed prefix tracks the hard point,
and whole periods of one letter keep the smooth radius constant.
Rounding the repeat count gives a fixed nonzero limiting turn
that can be chosen to miss the finite set. This proves eventual
existence and makes the natural infimum a minimum. The proof
allows independent profiles, signs, radii and positive orders.
[General law](../../TDCSG/Smoothing/Escape.lean) ·
[Profile instances](../../TDCSG/Smoothing/EscapeProfiles.lean)

I checked the two published examples through the smoothing import.
The hard singleton has a cubic exterior test with weighted gap
$3/2$ and an exact central test under the other generator.
In the second example the hard half-turn of radius three reaches
$-1$ from $1$. The cubic negative full turn about one acts as
identity everywhere in the hard action. At $-1$ it has weighted
gap $6$, smaller than the half-turn gap $8$ at either site.
These examples exercise the central exception, different profile
families, a nonempty prefix and a period-one witness.

For the tied exterior pair, each letter is exactly one arc of
constant acting radius. Measuring cost in the initial angular
speed $\lambda$, the relative error in the two cost integrals is
exponentially small on the fixed larger ball. For the same-sign
case the first integral controls both $A$ and $\int B\,dA$.
Consequently the gap reduction of the second center is linear
in $A$ with error $O(A^2+\int B\,dA)=o(h)$, uniformly even
with arbitrary interleaving. Deleting the first-center arcs
changes the endpoint by $O(A)$. Minimizing the resulting lower
bound $A+(\theta_*-o(1))e^{-cA/h}$ gives both terms in
$\lambda L_h=(h/c)(\log(c\theta_*/h)+1+o(1))$. The rounded
two-block word attains them. A separate 280-digit decimal
evaluation reproduced all eight table entries and placed the
last step on the exiting side and the preceding step on the
inside. These are numerical checks of the chosen word.

For the accelerating sign assignment, linearized gap changes
give a lower bound on the early cost even if inverse letters
are available, using unsigned angular totals until
$A+B=h\log^2(1/h)$. The positive extra terms in the hyperbolic
cosine identity give $2h/c$ to leading order, attained by
alternating the smaller total up to the equal-angle threshold
and finishing with one letter. With the two slowing signs any
bounded-cost exit effectively uses only the first angle to exceed
$\sqrt h$, so its leading cost in the same normalization is
$\theta_*$. Reflection exchanges the two possible same-sign
assignments. If the initial rates are strictly different, shrink
the exit ball so the ordering holds there. On the faster time
scale the total accumulated slower angle is exponentially small.
The fast radial gap then changes by $o(h)$, giving the
single-axis leading constant. These finer estimates use the
explicit logistic or cubic profile factors.

For fixed Fourier bandwidth, the Fejér derivative has a removable
singularity at $x=0$, is nonnegative with isolated zeros, and
vanishes simply at each endpoint for even $N$. Endpoint
normalization gives tails of order one for odd $N$ and order
two for even $N$. For $N=1,2$ these are exactly the logistic
coordinate and its cubic smoothstep, respectively. The plain
two-odd-harmonic partial sum has a nonzero derivative of the opposite
sign at the endpoints after normalization. Its fixed-bandwidth
tail still permits the logarithmic argument with the appropriate
sign, while overshoot rules out the bounded monotone profile
interpretation.

For common-word readout, the tracking bound extends to finitely
many seeds by taking the least barrier. To turn this into a
sharp separation budget, the repeated-letter witness must also
move a second seed relative to the first at the desired
resolution. For a candidate minimizing test reachable by one fixed
word, the comparison to make is between the two arm lengths
and the two residual turn errors on that replayed prefix.

## Verification

Lean 4.36.0 checked the five source modules individually and built
`TDCSG` successfully. The aggregate build replayed the existing
eight unused-tactic warnings in `CriticalRadius/Eight.lean` and
twelve in `CriticalRadius/Twelve.lean`. `lake test` passed 4,654 checks
with zero failures. PILean checked 16 animations with zero errors
and with no labels closer than three pixels.
Fresh downstream checks used `TDCSG.Physics` for the trine
optima, the real diameter at powers three and four, and a complex
Gram entry. They used `TDCSG.Smoothing` for both hard-orbit
examples, discharging the finite orbit and least positive gap
hypotheses before applying the escape theorem. Both role TOML
files parsed.

| Defining module | Theorems | Definitions | Inductive type, constructor, recursor |
| --- | ---: | ---: | ---: |
| `RecordRadius` | 3 | 0 | 0 |
| `RecordRadiusPhase` | 3 | 1 | 0 |
| `RecordRadiusThree` | 13 | 2 | 0 |
| `Escape` | 5 | 6 | 0 |
| `EscapeProfiles` | 11 | 14 | 3 |

The audit covered all 61 public declarations including generated
declarations of `Escape.Disk`. Lean accepted their combined export
from an empty environment. The export contained 13,990 distinct
theorems and 4,995 distinct definitions. The audit and export both
gave only `propext`, `Classical.choice` and `Quot.sound`.

### Reproducing the checks

Use the [replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and the selector below. Request `#check`, `#print axioms` and
export for all five recorded kinds.

```lean
  let selected (m : Name) := [
    `TDCSG.Physics.RecordRadius, `TDCSG.Physics.RecordRadiusPhase,
    `TDCSG.Physics.RecordRadiusThree, `TDCSG.Smoothing.Escape,
    `TDCSG.Smoothing.EscapeProfiles].contains m
```

The following excerpt exercises the complex Gram example through
the physics import, along with the two exact trine optima.

```lean
import TDCSG.Physics

open TDCSG.Physics.RecordRadius
open scoped ComplexConjugate

#check trine_two (e := (1 : ℂ)) norm_one
#check trine_joint (e := (1 : ℂ)) norm_one

example :
    (∑ j, (triadWeight (((3 + 4 * Complex.I) / 10) ^ 2) j : ℂ) *
      (conj (triad j 0) * triad j 1)) = ((3 + 4 * Complex.I) / 10) ^ 2 := by
  simpa using triad_gram (((3 + 4 * Complex.I) / 10) ^ 2) 0 1
```

<details>
<summary>Downstream escape examples</summary>

```lean
import TDCSG.Smoothing

open TDCSG.Smoothing TDCSG.Smoothing.Escape
open Set

private noncomputable def singleDisks : Bool → Disk
  | false => ⟨1, by norm_num, 2, by decide, 2, false⟩
  | true => ⟨-1, by norm_num, 3, by decide, 1/2, true⟩

private theorem single_sites : sites (fun i ↦ (singleDisks i).hard) 0 = {0} := by
  rw [sites, forwardOrbit_eq_range]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    suffices h : forwardWord (singleDisks false).hard (singleDisks true).hard w 0 = 0 by simpa
    induction w with
    | nil => rfl
    | cons i w ih =>
      cases i
      · simpa [forwardWord, twist] using ih
      · rw [forwardWord, show twist 1 (singleDisks true).hard 0 = 0 by
          norm_num [twist, singleDisks, Disk.hard, phase]]
        exact ih
  · rintro rfl
    exact ⟨[], rfl⟩

private theorem single_min : Minimum singleDisks 0 (3 / 2) := by
  have hgap : (singleDisks true).gap ‖(0 : ℂ) - Escape.center true‖ = 3 / 2 := by
    norm_num [singleDisks, Disk.gap, Escape.center, norm_neg]
  refine ⟨by norm_num, ⟨0, ?_, true, by norm_num [Escape.center], hgap⟩, ?_⟩
  · simp [single_sites]
  · rintro d ⟨x, hx, i, hi, hd⟩
    rw [single_sites, mem_singleton_iff] at hx
    subst x
    cases i
    · exact (hi rfl).elim
    · rw [← hd, hgap]

example : Law (sites (fun i ↦ (singleDisks i).hard) 0) 0
    (fun h i ↦ (singleDisks i).smooth h) (3 / 2) :=
  profiles (by rw [single_sites]; exact finite_singleton 0) single_min

private noncomputable def prefixDisks : Bool → Disk
  | false => ⟨1, by norm_num, 2, by decide, 3, false⟩
  | true => ⟨-1, by norm_num, 1, by decide, 1, true⟩

private theorem phase_half : phase (1 / 2 : ℝ) = -1 := by
  unfold phase
  rw [Circle.coe_exp]
  have h : (↑(2 * Real.pi * (1 / 2)) : ℂ) = (Real.pi : ℂ) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_pi_mul_I

private theorem prefix_steps :
    twist 0 (prefixDisks false).hard 1 = -1 ∧
    twist 0 (prefixDisks false).hard (-1) = 1 ∧
    twist 1 (prefixDisks true).hard 1 = 1 ∧
    twist 1 (prefixDisks true).hard (-1) = -1 := by
  have h : ‖(-1 : ℂ) - 1‖ = 2 := by
    rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num, norm_neg]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [twist, prefixDisks, Disk.hard, phase_half]
  · norm_num [twist, prefixDisks, Disk.hard, phase_half]
  · simp [twist]
  · norm_num [twist, h, prefixDisks, Disk.hard, phase]

private theorem prefix_sites :
    sites (fun i ↦ (prefixDisks i).hard) 1 = {1, -1} := by
  rw [sites, forwardOrbit_eq_range]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    have h (q : ℂ) (hq : q = 1 ∨ q = -1) :
        forwardWord (prefixDisks false).hard (prefixDisks true).hard w q ∈
          ({1, -1} : Set ℂ) := by
      induction w generalizing q with
      | nil => simpa [forwardWord] using hq
      | cons i w ih =>
        cases i <;> rw [forwardWord] <;> apply ih <;>
          rcases hq with rfl | rfl <;> simp [prefix_steps.1, prefix_steps.2.1,
            prefix_steps.2.2.1, prefix_steps.2.2.2]
    exact h 1 (Or.inl rfl)
  · intro hz
    rcases (show z = 1 ∨ z = -1 by simpa using hz) with rfl | rfl
    · exact ⟨[], rfl⟩
    · exact ⟨[false], prefix_steps.1⟩

private theorem prefix_min : Minimum prefixDisks 1 6 := by
  have hgap : (prefixDisks true).gap ‖(-1 : ℂ) - Escape.center true‖ = 6 := by
    rw [show (-1 : ℂ) - Escape.center true = -(2 : ℂ) by norm_num [Escape.center], norm_neg]
    norm_num [prefixDisks, Disk.gap]
  have hgap1 : (prefixDisks false).gap ‖(1 : ℂ) - Escape.center false‖ = 8 := by
    norm_num [prefixDisks, Disk.gap, Escape.center]
  have hgap2 : (prefixDisks false).gap ‖(-1 : ℂ) - Escape.center false‖ = 8 := by
    norm_num [prefixDisks, Disk.gap, Escape.center]
  refine ⟨by norm_num, ⟨-1, ?_, true, by norm_num [Escape.center], hgap⟩, ?_⟩
  · simp [prefix_sites]
  · rintro d ⟨x, hx, i, hi, hd⟩
    rcases (show x = 1 ∨ x = -1 by simpa [prefix_sites] using hx) with rfl | rfl
    · cases i
      · rw [← hd, hgap1]
        norm_num
      · exact (hi rfl).elim
    · cases i
      · rw [← hd, hgap2]
        norm_num
      · rw [← hd, hgap]

example : Law (sites (fun i ↦ (prefixDisks i).hard) 1) 1
    (fun h i ↦ (prefixDisks i).smooth h) 6 :=
  profiles (by rw [prefix_sites]; exact (finite_singleton (-1)).insert 1) prefix_min
```

</details>
