# Referee report on simultaneous twists and mixed frame gaps

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [finite tuple results](smoothing-tuples.md) and
[mixed frame estimates](critical-mixed-frame-gap.md) pass independent
review. Lean proves generic simultaneous density and the strict
quantitative gap for every admissible order pair. The large-block and
all-distinct conclusions have written proofs. The smooth model uses
centers $0,1$ and turns in revolutions. The closed-disk model uses
$-1,1$ and clockwise turns. Its finite counts distinguish affine maps
even when several send the seed to the same point.

## From one arc to generic tuples

1. In [TupleArc](../../TDCSG/Smoothing/TupleArc.lean), the angular
   parametrization is injective on a nondegenerate interval shorter
   than one turn. Removing the active center and one circle about it
   deletes only finitely many points. The two remaining positive radii
   can be chosen distinct, so the continuous turn image contains a
   nontrivial interval $[a,b]$. For every $n>1/(b-a)$ the ceiling
   construction gives the requested phase in that interval, even for
   negative turns. The middle of the arc can be the active center.
   A concentric circle instead admits the exact inverse image for every
   exponent.
2. In [TuplePropagation](../../TDCSG/Smoothing/TuplePropagation.lean),
   the exponent is common because finitely many eventual conditions
   hold together. The input points can vary independently on the
   product of circles. Passing to a limit rotates their centers
   independently. The center set is closed as an intersection of
   translates. In a nonempty coordinate slice choose the center $1$
   when the point equals zero, and $0$ otherwise. This gives positive
   radius in either case. The one-point **propagation** theorem only
   needs injectivity there, so the auxiliary profile $r\mapsto r$
   works. Changing one coordinate at a time finishes the argument.
3. In [Tuples](../../TDCSG/Smoothing/Tuples.lean), missing a target is
   preserved by prepending a letter to all possible suffixes.
   A ball of misses would contain the product of circles at half its
   radius, forcing even the target itself to miss under the empty word.
   The countable basis and Baire argument therefore give precisely a
   dense countable intersection of open sets. The downstream examples
   test both open-set communication and the fixed pair $(0,1)$ for
   identity profiles. Genericity gives no guarantee for that pair.

## Written extensions

### Prescribed block lengths

In the two-radius coordinates each nonreal half-plane maps onto the
strict triangle region. It is convex, and a compact segment inside
has a positive distance from its boundary. A sufficiently fine
horizontal-vertical staircase therefore stays inside. Use at least
one pair of steps, allowing zero motion in either radius and choosing
either side independently. In the successive rectangles the interval
for the preserved radius is shared by both stages. Shrinking intervals
preserves every previous strict inclusion.

Along a crossing path the angular lift varies by at most half a turn
before twisting. The change contributed by the block between its
endpoints has magnitude $n|f(b)-f(a)|$, with $a,b$ the fixed ends of
the crossing interval. Thus the threshold does not depend on earlier
blocks or on the path. After orienting the image path, first and last
crossings single out a half-turn through the desired side. At the
rays the opposite radius brackets the entire next interval, uniformly
in the preserved radius. A second restriction crosses the next
rectangle while retaining earlier visits. Taking maxima across
coordinates and varying one block yields all sufficiently large total
lengths. The input may depend on the lengths.

### From an arbitrary distinct tuple

1. The inverse of each generator preserves the closed forward orbit
   by compact recurrence of the fixed vector of phases. This makes
   each word relatively open there. For an irrational coordinate,
   writing $D\alpha=b+A\beta$ gives the parameter torus by taking
   powers divisible by $D$. The Fourier average in the guide has
   constant term bounded below by $(2m+1)^{-s}$, whereas avoiding a
   fixed box gives an exponentially decreasing upper bound. Both
   bounds use the same fixed dimension $s$.
2. Under irrational access one can thus project a small lifted segment
   injectively to a nonreal arc. Enclose a compact subsegment in the
   interior of a compact neighborhood relative to the closed orbit.
   The projection of this neighborhood is compact. For each width,
   containment of the entire opposite arc is closed in the segment
   parameter. The exceptional rational-turn parameters are countable
   by injectivity and circle intersection. Baire gives an interval of
   common positive width. On it the opposite radius is strictly monotone,
   so the projected patch has interior. Inverse words preserve that
   interior. This verifies the exclusion of countably many coordinate
   fibers, even for seeds initially at a center.
3. For proportional rows, equal least periods force equal absolute
   integer speeds. Coincident extrema force alignment modulo $\pi$.
   In coordinates with opposite center $1$, either $y=\lambda x$
   or $y=\lambda\bar x$ for real nonzero $\lambda$. The two tests at
   the next center have imaginary parts with a second harmonic in
   one case and coefficient $\pm(1-\lambda)$ of $\Im x$ in the other.
   At $\lambda=1$ this would require collision or opposite speeds
   at equal radii, both impossible. Avoiding these proper zero sets at
   the first choice and then the nonidentical relations at the second
   gives pairwise independence. The analytic zero-set argument applies
   throughout because avoiding current radius one keeps the next
   radii positive on the whole torus.
4. Pairwise independence suffices for the final differences. A real
   shift can map one row to $1/2$ and another to zero, with no
   integrality requirement on the shift. The difference operators
   commute and kill the unwanted terms. Since the selected row is
   nonconstant at opposite extrema, the first half-turn difference
   survives, and each repetition multiplies it by $-2$. Singletons
   need only irrationality. Repeated coordinates are recovered by
   copying the corresponding distinct ones, which imposes precisely
   the original equalities in the closure.

### The logistic access determinant

For the small-turn profiles one-point density reaches a shell avoiding
zero, one and all rational turns of trace degree at most two about
the other center. Bounded integer coefficients give finitely many
such traces. A rational turn on the chosen shell therefore gives a
polygon with at least three vertices, hence a nonzero squared-radius
difference $d_j$ about the logistic center. For either polynomial
activation, rational turns there would make the exponentials of all
differences divided by the width algebraic. The recurrence with
trace $\lambda$ expresses each $\lambda^a d_j$ as an integral
combination of differences, including across the cyclic endpoint.
Taking reciprocals handles the sign of $d_j$.

Degree greater than two ensures $D=m^3$ distinct evaluation points.
The positive exponential series and the first $D$ Vandermonde rows
give a nonzero determinant. Each product of evaluation points has
nonnegative integer coefficients in $1,\lambda,\ldots,\lambda^4$
of total size below $9m^2$, even when $\lambda<0$. A single fixed
number field and a common integer denominator suffice. Its norm
gives the lower logarithmic bound $-O(Dm^2+D\log D)$. The rank of
the Taylor truncation is at most $L=\lfloor D/2\rfloor$.
Since $L/m^2$ grows linearly in $m$, the remainder per entry is at
most $\exp(-cD\log m)$. At least $D-L$ remainder columns are
necessary. The expansion factor $2^D D!$ and other entries cost
$O(D\log D+Dm^2)$ in the logarithm, too little to offset the
negative term of order $D^2\log m$. This rules out rational turns
throughout that polygon. The determinant does not supply a word
length bound from a given input.

## Closed disks at the first radius

The [frame path](../../TDCSG/CriticalRadius/ProjectionHeightPaths.lean)
uses active tests including equality. For $m,n\ge3$ and
$N=\operatorname{lcm}(m,n)$ equal to five or at least seven, the
attained first radius $F$ admits an infinite orbit. Evaluation of
reachable frames covers it. Finite branching then gives an
[injective ray](../../TDCSG/CriticalRadius/MixedFrameGapRay.lean).
An abstract ray need not start at the identity. Restarting at
$g$ sends each frame $f$ to $f\circ g^{-1}$ and the seed $p$ to
$g(p)$. This preserves all distances to the active centers and
distinctness of the $k+2$ frames. At least one of the $k+1$ tests
must reach the threshold $R_k$. The maximum distance could otherwise
serve as a strictly smaller common radius. At $k=0$ the threshold
really is zero, as the first turn at its own center changes the
affine map while fixing the point.

For a test $t_i$, slope $u_i$ and chosen center $c_i$, the translation
is $c_i-u_i t_i$. The multiplicity bound is thus $2N$ even with
half-turn powers. Also $u_{i+1}(t_{i+1}-t_i)=c_{i+1}-c_i$, giving
the bound $2L$ on every conjugate of a difference across $L$ steps.
Two consecutive inclusive windows $[s,s+L]$ and $[s+1,s+L+1]$ for
$L=(4N+1)(k+1)$ share exactly $4N+1$ disjoint blocks of $k+1$
indices. At least three selected tests are distinct.

In the [gap proof](../../TDCSG/CriticalRadius/MixedFrameGap.lean)
a strict failure of the squared estimate allows a slightly larger
annulus parameter than $F^2-R_k^2$. This supplies the strict inner
inequality in the [determinant estimate](../../TDCSG/CriticalRadius/AnnulusSize.lean)
even for tests exactly at $R_k$. Shared triples identify the circles.
Subtract the initial test before invoking
[finiteness on circles](../../TDCSG/CriticalRadius/OrbitSphere.lean),
since the bound applies to differences. Bounded multiplicity now
contradicts recurrence in every block. The ordinary gap estimate
uses $F+R_k\le 2B$, turning the squared bound's $24B^2$ into
$48B^3$. The gap is from the limit. Consecutive thresholds may
coincide. Algebraicity of the limit remains open in general.

For boundary observations, a useful next test is whether a record
of near-rim visits distinguishes different slopes with the same
endpoint. The smooth argument can prescribe observations of many
points at once. It gives no uniform margin for replacing those words
by hard-disk moves.

## Public verification

Lean 4.36.0 built the public library in 10,160 jobs. The 20 existing
unused-tactic warnings came from the eightfold and twelvefold radius
files. The test driver passed all 4,654 engine tests and PILean
checked 16 animations with zero errors and no label gaps below three
pixels. All five new Lean files also passed separately with the
[project options](../../lakefile.toml). No proof placeholders,
`native_decide` or new axioms occur in those sources.
The [open-ball example](smoothing-tuples.md#replay-and-scope)
passed with the direct tuple import. Seven additional examples
below passed through `import TDCSG`. They also passed as a public
section importing `TDCSG.Smoothing` and the three critical-radius
modules `MixedFrameGap`, `MixedFrameGapRay` and
`ProjectionHeightExamples`. The last supplies
`exists_threshold_one_lt` for the example at orders three and four.

| Module | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| TupleArc | 2 | 0 | 0 | 0 | 0 |
| TuplePropagation | 5 | 1 | 0 | 0 | 0 |
| Tuples | 2 | 0 | 0 | 0 | 0 |
| MixedFrameGapRay | 13 | 11 | 1 | 1 | 1 |
| MixedFrameGap | 3 | 0 | 0 | 0 | 0 |
| Export with dependencies | 44,639 | 11,335 | 1,007 | 1,110 | 1,009 |

All 40 public declarations passed `#check` and `#print axioms`.
The 405,503,446-byte export contained every selected declaration
with the expected kind. The printed and exported axiom sets both
consisted of `propext`, `Classical.choice` and `Quot.sound`.
Lean's default kernel accepted the export from an empty environment.

### Reproducing the checks

Prefix the Lake commands with
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2`.
Run `lake build TDCSG` and `lake test`. For individual sources use
`lake env lean -DmaxSynthPendingDepth=3 -DautoImplicit=false -DrelaxedAutoImplicit=false`
followed by the file path. Use the
[wall replay](referee-report-walls-orbit.md#reproducing-the-replay)
and [declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
with this selector and `TDCSG` as both import and export module.
Include `#check` before `#print axioms` for each selected name.

```lean
  let selected (m : Name) := [
    `TDCSG.Smoothing.TupleArc, `TDCSG.Smoothing.TuplePropagation,
    `TDCSG.Smoothing.Tuples, `TDCSG.CriticalRadius.MixedFrameGapRay,
    `TDCSG.CriticalRadius.MixedFrameGap].contains m
```

<details>
<summary>Downstream examples for lake env lean</summary>

```lean
import TDCSG

open TDCSG.Smoothing Filter Set Metric

example (u : Circle) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ w ∈ sphere (1 : ℂ) 1,
      dist w 0 < ε ∧ phase (n * ‖w - 0‖) = u :=
  eventually_phase_on_arc one_ne_zero zero_lt_one
    (by simp) he continuous_id Function.injective_id.injOn u

example (l : List Bool) : forwardWord id id l 0 = 0 ∧ forwardWord id id l 1 = 1 := by
  have h : phase 1 = 1 := phase_eq_one_iff.mpr ⟨1, by simp⟩
  induction l with
  | nil => simp [forwardWord]
  | cons b l ih => cases b <;> simpa [forwardWord, twist, h] using ih

example (x : Fin 3 → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ ball x ε, DenseRange (fun l i ↦
      forwardWord (logisticTurns id (-1) 3 1 2) id l (z i)) := by
  obtain ⟨z, hd, hz⟩ := (generic_denseRange_forwardWord (Fin 3)
    (continuous_logisticTurns continuous_id (by decide : 3 ≠ 0) (-1) 1 2) continuous_id
    (injOn_logisticTurns Function.injective_id.injOn (by norm_num) (by decide) (by norm_num))
    Function.injective_id.injOn).1.exists_mem_open isOpen_ball
      (⟨_, mem_ball_self hε⟩ : (ball x ε).Nonempty)
  exact ⟨z, hz, hd⟩

open TDCSG TDCSG.Supercritical TDCSG.CriticalRadius.ProjectionHeight

example {m n : ℕ} (h : Admissible m n) : threshold m n 0 = 0 := by
  refine le_antisymm ((isLeast_threshold h 0).2 ⟨leftCenter, ?_⟩)
    (nonneg_of_mem_radii (isLeast_threshold h 0).1)
  let q := Letter.factor m .a
  let f : ℂ × ℂ := (q * 1, leftCenter + q * (0 - leftCenter))
  have hf : f ≠ (1, 0) := by
    intro he
    apply Exterior.factor_ne_one (show 1 < m by have := h.left_le; omega) .a
    simpa [f, q] using congrArg Prod.fst he
  have hs : ({f, (1, 0)} : Set (ℂ × ℂ)) ⊆ frames m n (closedBall leftCenter 0) := by
    rintro g (rfl | hg)
    · exact ⟨1, .step .one (Or.inl ⟨rfl, rfl⟩) (by simp)⟩
    · rw [mem_singleton_iff.mp hg]
      exact ⟨0, .one⟩
  simpa [encard_pair hf] using encard_le_encard hs

example : ∃ k, 1 < threshold 3 4 k ∧ threshold 3 4 k < firstRadius 3 4 := by
  have h : Admissible 3 4 := by unfold Admissible; decide
  obtain ⟨k, hk⟩ := exists_threshold_one_lt h
  exact ⟨k, hk, threshold_lt_firstRadius h k⟩

example (k : ℕ) :
    (1 / (48 * upperBound 5 10 ^ 3 * (6 * (82 : ℝ) ^ 4))) / ((k : ℝ) + 1) ^ 4 ≤
      firstRadius 5 10 - threshold 5 10 k := by
  have h : Admissible 5 10 := by unfold Admissible; decide
  have hg := inv_pow_mul_le_threshold_gap_of_le h k
    ((firstRadius_le_superRadius h).trans (superRadius_le_upperBound h))
  norm_num [show Nat.lcm 5 10 = 10 by decide, show Nat.totient 10 = 4 by decide] at hg ⊢
  exact hg

example : ∃ p : ℂ, ∃ a : ActiveFrameRay 5 5 p (firstRadius 5 5),
    ∀ k s : ℕ, ∃ i ∈ Ico s (s + (k + 1)),
      dist p (a.test i) ∈ Icc (threshold 5 5 k) (firstRadius 5 5) := by
  have h : Admissible 5 5 := by unfold Admissible; decide
  obtain ⟨p, ⟨a⟩⟩ := exists_activeFrameRay_firstRadius h
  refine ⟨p, a, fun k s ↦ ?_⟩
  obtain ⟨i, hi, hl⟩ := a.exists_mem_block_threshold_le_dist (k := k) h s
  exact ⟨i, hi, hl, (dist_comm p (a.test i)).trans_le (mem_closedBall.mp (a.active i))⟩
```

</details>
