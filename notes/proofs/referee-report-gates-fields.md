# Independent review of two radial lists and simultaneous ranks over fields

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Both families passed public import and kernel checks. The four-bin
noise constant $125/18$ is sharp. The simultaneous lower bound five
for the eleven-valued diagonal with two errors is also sharp. Lean
proves the lower bound on ranks. The matching example below has a
written proof and an exact rational check.

## Two marked radial lists

1. I traced [the measurements](../../TDCSG/Physics/GateRecovery.lean)
   to the saturated matrix and decorated side paths. The first edge
   chooses a side, the second site supplies the weight, and the path
   back includes a side for the closing edge. Lean index zero means
   physical period one. The geometric correspondence still uses the
   [written coding](physics-tangent-spectrum.md#an-exact-subsystem-at-finite-width).
   The omitted predecessors after a gate of width $b$ only see bins
   $1,\ldots,M-b$. Thus the full list and that prefix of the profile
   determine both lists. The two dimension bounds give the claimed
   necessity for $1\le b\le M$. Attainment at the first possible
   period is a finite check beyond the proved special cases.
2. For injective real measurements, the bounded feasible section is
   compact. Maximizing each coordinate over it has dual constraints
   $O^\top a=e_i$ with objective $\|a\|_1$. The signs of the two
   opposing feasible profiles give the lower bound at zero data.
   Scaling by the error tolerance and translating both profiles
   preserves this argument for nonnegative weights. I obtained
   $(-1,1,1,-1)$ on the extremal profile of the
   [four-bin theorem](../../TDCSG/Physics/GateRecoveryFour.lean).
   The inverse row norms are $1,3,79/18,125/18$ at width two.
   Width one instead gives $269/40,303/20,689/40,181/5$.
3. In the [Green formula](physics-gate-recovery.md#a-green-function-for-the-two-marks),
   $Q\mathbf1=2e_M$ gives the stated sum of the columns of $H$.
   A row of $A$ takes twice the full sum, subtracts twice the tail
   past $j=M+1-i$ and subtracts row $j$ once. All these subtractions
   use the same half of the tridiagonal Green function since $j\ge x$.
   The geometric sums give $(u-u^{-1})l_i$. At $s=0$ the constant
   cancels on saturation. The linear terms occur one step below
   saturation and at the two end corners. For $M=1$ both corners
   contribute at the same entry. In the extrapolation, reciprocal
   eigenvalue pairs contribute one per pair to the logarithmic
   derivative, with a contribution $1/2$ at eigenvalue one.
   Alternating raw errors therefore attain $M/2$.
4. In the [late-period argument](physics-gate-recovery.md#what-adding-late-periods-can-achieve-at-fixed-grid-size),
   compactness gives a maximizing limit point of the nested feasible
   sets. Separating the growing powers forces every coefficient above
   one to vanish. The mode exactly at one on odd grids remains bounded.
   When the growing modes identify the profile, separation by the last
   $M$ periods has a fixed Vandermonde inverse. A vector killed by all
   faster modes gives the matching lower rate. For the positive floor,
   the gated cosine sum on the prefix is bounded by $\sqrt 2$ since
   $\theta_j\ge\pi/2$ there for stable modes. On the suffix it is the
   full eigenvector product. The squared normalization $M/2$ and at
   most $(M+1)/2$ stable modes give the claimed bound. This argument
   leaves the growing-mode rank for general even grids and narrower
   apertures open.

I repeated the [rank sweep](physics-gate-recovery.md#exact-finite-checks)
at all widths for $M=2,\ldots,18$. All 98 identifiable cases reached
the necessary period bound. Rational inversion at $s=1/2,1/3,2/3$
verified 3,417 allowed entries for those sizes. I also checked $M=1$,
the endpoint formula at every width, the trace of $(I+A^2)^{-1}$
and the single-anchor inverse norm through 18 bins. At two bins and
width one, the last-period inverse norm and its witness against all
earlier rows agreed through period 40.

For $M=2,\ldots,9$, I solved each coordinate program at
$P=\lceil M/2\rceil$ and $P=M$ for every full-rank pair. Each of
the 328 rational certificates passed all three checks
$\|Ov\|_\infty\le1$, $O^\top a=e_i$ and $\|a\|_1=v_i$.
The full table agrees after rounding. In order of increasing size
the best widths are $1,2,2,2,2,3,4,4$ at the shorter budget and
$1,2,2,2,2,1,1,4$ at the longer one. This gives a finite test of
how the choice of width depends on the observation budget.

## Arithmetic laminar cuts

1. [The weight](../../TDCSG/Tensor/LaminarFieldWeight.lean) uses
   ordered pairs of occurrences. A tie on shared addresses fixes every
   crossing label, since some pair straddles the cut for each such
   label. Counting assignments rather than addresses cancels the
   multiplicity of unused labels. Nonempty alphabets keep all division
   denominators positive. For a nonzero term of minimum active cut
   size, the acting region lies wholly on one side of every other
   active cut. Equal cuts and repetitions are allowed. Clearing a
   nonzero column removes a row-space direction, even if several
   assigned ranks fall together.
2. The [pivot rule](../../TDCSG/Tensor/LaminarFieldPivot.lean)
   first maximizes valuation size. The largest weight among ties
   ensures a unit multiplier reads from a row at least as heavy.
   Thus a shared unit can disappear only on a tie. Integrality is
   required of the current sum, allowing arbitrary cancellation
   inside it. At characteristic zero the image of $(n)$ in the
   integer subring is proper even for composite $n$. The resulting
   place kills all its multiples. Choosing a violating cut for each
   summand proves the simultaneous consequence. The tree price
   deduction uses nonnegative lengths and a positive retained
   fraction before taking logarithms.
3. The [two-error theorem](../../TDCSG/Tensor/LaminarFieldGrid.lean)
   charges the rank of the extra term on one compatible cut. The
   mesh estimate needs a lower bound on each nonzero entry. An entry
   $1/4$ alone would have rank one but $4\|E\|_F^2=1/4$ if the
   half-unit hypothesis were omitted. For the
   [sharp half-unit example](tensor-laminar-field.md#why-five-cannot-be-raised-to-six-written),
   exact elimination on the three singleton matrices gave ranks
   $(5,6,6)$ and $(5,5,5)$. The squared error is $1/2$ and the
   independent multiple of four is nonzero. This also disproves
   carrying the ordinary norm fraction over to both errors unchanged.
4. In the [sampling proof](tensor-laminar-field.md#growing-grid-precision-by-sampling-alphabets-written)
   earlier levels must be removed before rescaling. For example,
   doubling $3/4$ still leaves a denominator two. After correction,
   only the current level is a unit, since the large error is
   divisible by two. The recurrence for the cumulative count doubles
   its previous value and adds at most $B+R$ at each of $b+1$ levels.
   On an empty sample the count is zero and the unsplit product is
   still defined. An off-support address needs at least one extra
   symbol. The expectation estimate and choice of $s$ therefore give
   the claimed positive fraction. Its logarithmic cost per copy
   tends to zero at fixed label count with $b=o(k)$, vanishing norm
   error and subexponentially many terms.

For an exact sampling test, use addresses $(i,j,i',j')$ of alphabet
sizes $2,3,2,3$ and shared assignments $(i,j,i,j)$. In lexicographic
order on assignments put $4E=(1,2,0,-1,1,0)$, with additional
$4E_{0111}=-1$, $4E_{0210}=1$ and $G_{1001}=4$. Split $Y-E-G$
by the first symbol. With sites numbered from zero use cuts
$\{0\},\{0,1\},\{2\}$ and charge corrections at $\{0,1\}$.
I checked all nine assignments of cuts, all 32 alphabet masks and
rates $1,1/2,1/4,1/224$ with rational probabilities. The level
inequalities and expected bounds held, including the empty masks.

Three triangle wires of common dimension $d$ have $N=d^3$ and at most
$D_U=d^2$ on every site cut. Charging a correction loses a factor at
least $d$ in the count argument. This obstructs that proof step.
The general two-error price question remains open in this approach.
A useful next test is a bound on the cost of cancelling a whole
internal fibre. For the marked counts, the next test is to control
the inverse on the growing modes as the number of bins increases.
Rank alone does not control sensitivity to raw errors.

## Public builds and kernel replay

I ran the following commands from the project root.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 \
  lake build TDCSG TDCSG.Physics.GateRecoveryFour TDCSG.Tensor.LaminarFieldExamples
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test
```

The build passed with 20 existing unused-tactic warnings in
`CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.
The test suite passed 4,654 checks and 16 animation replays.
All nine sources also elaborated separately. Fresh clients of
`TDCSG.Physics`, `TDCSG.Tensor` and `TDCSG` verified the following.

- The all-ones width-two count at four bins is 22 and then 530.
  Width three cannot identify four rational weights in two periods.
  At zero error the optimal decoder is a left inverse of the
  four-bin reading.
- Over the binary field, split the shared diagonal into the all-ones
  tensor and the shared diagonal minus the all-ones tensor. Over the complex
  numbers take $E_{000}=1/2$, all other small errors zero, and
  terms $4$ and $Y-E-8$, giving constant divisible error four.
  Both nontrivial decompositions instantiate the simultaneous
  bounds. The crossing failure also remains accessible.

| Defining modules | Modules | Public theorems | Public definitions | Exported theorems |
| --- | ---: | ---: | ---: | ---: |
| `TDCSG.Physics.GateRecovery*` | 2 | 7 | 4 | 10,024 |
| `TDCSG.Tensor.LaminarField*` | 7 | 31 | 11 | 19,058 |

For reproduction use the [replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and [root kinds](referee-report-walls-star.md#reproducing-the-replay)
with `import TDCSG` and export module `TDCSG`. Run the two selectors
separately.

```lean
let gates (m : Name) := m.toString.startsWith "TDCSG.Physics.GateRecovery"
let fields (m : Name) := m.toString.startsWith "TDCSG.Tensor.LaminarField"
```

I checked `#print axioms` for all 53 roots, including generated
equations, and matched the exported name and kind of every root.
Each batch used exactly `propext`, `Classical.choice` and `Quot.sound`
in aggregate, both in the printout and in the 3.1.0 export.
Lean 4.36.0 accepted each stream independently from an empty default
kernel. This covers the selected declarations and dependencies.
The resolvent and asymptotic arguments, sampling extension and
counterexample remain written proofs.
