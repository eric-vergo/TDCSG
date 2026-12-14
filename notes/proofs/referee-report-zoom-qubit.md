# Independent review of zoom boundaries and qubit recovery

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Both [ZoomBoundary](../../TDCSG/Walls/ZoomBoundary.lean) and
[QubitRecovery](../../TDCSG/Physics/QubitRecovery.lean) are available
through `import TDCSG`. I verified the two Lean results and checked
the accompanying written arguments. The schedule, Penrose covers,
diamond distance and optimization over encodings remain written
proofs. Here are the checks that determine their scope.

## From integer counts to legal words

[Depth and covering proof](walls-zoom-boundary.md) ·
[Limiting decagon and density](walls-depth-decagon.md)

For a chronological word, I read its suffix backwards from slope
one. With $D=1-\zeta$, a move from $u$ to $u'$ adds $(u-u')c$ to
the translation. Its sign on the unoriented edge can always be
selected by $c=\pm1$. Modulo $2DO$ that sign disappears and the
increments sum to $1-u_{\rm final}\equiv u_{\rm final}-1$. Dividing
by $D$ now gives the edge parities of a path from node zero to the
prescribed final node, up to complementing all five edges. This
uses the class-preserving unit subsequence. It explains why changing
a common coefficient can change support without changing any degree
parity.

The projection kernel consists of constant vectors by the fifth
cyclotomic polynomial. Sorting and pairing the outer entries proves
the median minimum even with ties. Equality leaves no idle letters
or cancellations. For a nonzero endpoint with both incident counts
zero, the minimum cannot start at slope one. The all-radius Lean
bound applies even if the endpoint is unreachable. The seven-letter
witness at $r=15$ checks attainability in a specific case.

For the asymptotic formula I checked the inverse Fourier factor $2/5$,
the power $-2l$ in the internal mode and the conjugate physical mode.
Subtracting the median cancels the unknown constant. Ties in the
leading entries remain exact under conjugation. The signed expression
for the conjugate of the gauge, with signs held fixed, is essential
for deciding on which side of the integer the budget lies.

At adjacent vertices the triples overlap on two edges with matching
signs and share an interior node. At a single vertex the missing node
has degree zero. Parity forces a path missing an endpoint to miss
both, so the path misses zero and the three counts are even. Shifting
by one opposite the outer sign changes the cost by $-2+1+2=1$.
One lap consumes both new edges, and the remaining circuit lies on
the original path.

For a triple with leading lengths $(L,\tau L,L)$, $b$ full blocks
consume $(2\lfloor b\varphi\rfloor,2b,2\lfloor b\varphi\rfloor)$.
The floor difference is one or two, so each block has at most ten
letters. The outer deficits lie in $[4\varphi,6\varphi+2)$ and the
middle one in $[4,6)$. Reserving up to two copies per original edge,
the optional one-unit shift and the vanishing conjugate errors leave
positive residual counts. Their even degrees and connected support
give a circuit at the reserved node. The bound of 65 residual letters
is conservative. Even charging both paths, both groups of blocks,
an unfinished block, that circuit, the centre and the starting
point gives $16+8+20+130+2<200$. The test in the original coordinates
uses $p+uc$, so the bound certifies every inverse step and hence
every forward step. It proves sufficiency at 200. It leaves open
how far that radius can be reduced.

## Complete tilings and the narrow strip

The [window convention](walls-penrose-window.md) adds $u$ before
testing, so choosing $u=a^\star/d^\star$ centres the copy.
The two outer tip types have preimages $\mp\tau\zeta^{3l}$ of
residues three and two. At index one a contact would lie in $M$
while the translated vertices lie in $-D+M$. These classes are
disjoint. This realizes the density maximum over scales, independently
of the boundary rule. At zero translation and $d=2E\varphi$ the
conjugate scale is negative. A direction transverse to all edges and
near perpendicular to the pulled-back forbidden diameter excludes
both unwanted tips. One-sided tilings are legitimate because every
bounded crop with a tile-diameter margin has finitely many candidate
labels. Generic displacements along the chosen ray stabilize those
tests and transfer coverage and disjointness on the crop.

For the lower bound on the missed fraction I checked that the common
finite-index lattice refines **every** layer. Polygon boundaries have
zero density. The smaller decagon of radius $b$ has support at least
$b\cos(\pi/10)$ in the chosen normal direction. At most one vertex
per pentagon projects above $b\cos(\pi/5)$. Thus the fraction of
weight on other vertices in a strip of width $\epsilon$ is at most
$\epsilon/[b(\cos(\pi/10)-\cos(\pi/5))]$. Multiplying by diameter
$2b$ makes the cap area bound uniform even as $b$ tends to zero.
Taking $\epsilon$ a small constant divided by $m$ leaves positive
area of order $1/m$ uncovered in *all* classes.

For the converse, a unit multiple of $2E$ gives the desired scale
within a factor $\varphi$. The first layer reads one coset of $DM$,
of index five in $M$, so 25 translations suffice per small disk
across all five classes. The disjoint half-radius disks of a maximal
separated set occupy an enlarged layer of area $O(t)$ at depth $t$.
This gives $O(1/t)$ centres and the required geometric sum. At a
side interior a strict leading tip is an open angular condition on
$d^\star$. At a corner a small aligned homothetic copy touches only
that corner and the adjacent sides. Their other contacts are included
because an admitted corner forces negative conjugate. Countability
then completes the cover at $r\ge200$. This is an embedding theorem.
Selection of distinguished tiles from an unfiltered orbit is open.

## Finite recovery and extremal qubit curves

[Decoder and optimization](physics-qubit-recovery.md) ·
[Channel conventions](physics-phase-code.md) ·
[Period embedding](physics-period-lift.md)

I checked the order of the two inner-product arguments in
`entry_eq_sum` on a logical matrix unit. With the uniform unit
control lost, character orthogonality cancels cross-sector terms.
An arbitrary finite trace-preserving Kraus family has rows satisfying
`Decoder.complete` by taking the adjoints on the output basis.
In the block Gram eigenbasis each diagonal-amplitude vector across
Kraus outcomes is bounded by the corresponding singular value. The
triangle inequality is therefore a bound on every such decoder.
Normalizing only positive singular directions and using separate
discarded tags on the basis complement proves attainment on the
entire register, including rank-deficient blocks. Positive logical
dimension supplies an output for the complement.

The qubit determinant formula has constant term
$\sum_\psi\operatorname{Tr}E_\psi/4$, equal to $1/2$ for
orthonormal columns. For the zero columns the objective is zero.
The general finite-decoder comparison and attainment still apply.
For an isometry the polar channel is a mixture of identity and
traceless unitary conjugations because the Pauli cross terms cancel
in $\sum E_i=I$. Half the diamond norm of its difference from identity
is bounded by the total nonidentity weight. On a maximally entangled
input the projector onto the ideal pure state gives the matching
lower bound for any decoder.

I checked the following optimization steps.

* With fixed mean masses the old lines force unit Bloch vectors
  whenever their sectors remain one-dimensional. Their minimum
  resultant is $(2m-w)_+$. The complementary mass can close it
  exactly when $m\le1/2$. Concavity gives equal normalized lengths
  there, including the closed-polygon limit at $w=1$.
* In a lift every occupied new sector needs room for two. Retaining
  the larger singular direction on each old line minimizes the mean
  loss. The line lengths must sum to at least $s=(w-2e)_+$ after
  paying for missing sectors. Scaling to equality preserves closure.
  A balanced polygon gives scalar loss. For a dominant line the
  least residual length is $(s-2n)_+$, giving feasibility precisely
  at $e\ge(m-1/2)_+$. If the dominant length were below $s/2$,
  moving it to $s/2$ permits closure while increasing the bound
  from the line groups.
* Without missing sectors, testing the kernel of the retained
  dominant line forces $X\ge m-\delta=x$. The trace condition gives
  $X+Y\ge w-2\delta$. At $X=x$ proportional allocation of the
  remaining length gives $Y=nx/(1-m)$ unless the trace condition
  forces $Y=n-\delta$. In that latter case reducing $Y$ forces
  at least as much increase in $X$. Since $x/m\ge(n-\delta)/n$,
  concavity lowers the first two terms, and the free-sector deficit
  increases. Opposite leakage directions attain the bound. The
  all-dominant endpoint $m=1$ requires full leakage.
* With missing mass $A$, the combined dominant and missing vector
  has length at least $b=m+A-\delta$ by the same kernel test and
  at most $n+W$ by closure. This yields the stated second feasibility
  constraint in addition to $\delta\ge A$. I checked both clipping
  cases. If clipping breaks the trace constraint, $p=n-e$ is positive
  and below $b$. Moving the shortfall before clipping improves the
  line terms by $b/m\ge p/n$ or $b/n\ge p/m$, respectively. Neither
  deficit increases. The point $(b,\min(n,b))$ witnesses nonemptiness.
  Proportional splitting maximizes the separate pairs of square roots.
  If the resulting point fails the sum test, a segment to it from any
  feasible point with slack first meets the active line without loss.
  The two diagonal leakage entries in the construction are $\delta$
  and $A+b-x+n-y\le\delta$. Zero-mass groups can be deleted. At exact
  correction the endpoint agrees with $A+\max(w/2,m)$ from the
  period embedding.

At uniform weights the three-to-six mean and worst-input thresholds
are $1/4$ and $1/2$. At five to ten both are $3/8$. For the missing
example with masses $(9,3,4,4)/20$ and $\delta=3/10$, closure forces
$y=3/20$ and the active sum constraint gives $x=1/4$, producing
$2F-1=(\sqrt{14}+\sqrt3)/10$. A useful next comparison is with
nonorthogonal detector records. Their surviving cross terms prevent
the character cancellation used here.

## Independent checks and reproduction

An independent enumeration through eight letters gave 1,835
distinct endpoint labels. Begin at slope index zero with five zero
counts. For each direction $s=\pm1$ and centre $c=\pm1$, add $sc$
on the traversed edge and move by $s$ modulo five. Identify endpoints
by median subtraction. Every visit agreed on the final slope and
degree parities. Every first depth respected both lower bounds and
the displayed triple first appeared at seven.

As a numerical check I enumerated dominant intermediate budgets
and masses on the grid of multiples of $1/24$. Without missing
sectors the polygon optimum agreed with the closed form. With
missing sectors it bounded every feasible grid allocation of the
two lengths. I also tested both budget bounds on 48,319 planar
effect lists, including 11,792 dominant intermediate cases with
missing mass and 16,904 without. I used an independent sample,
separate from the proof note's experiment. To reproduce the sample
use Python's `random.Random(983)` and 50,000 trials. Draw five
squared uniform masses, set the last to zero on even trials starting
at zero, normalize, and sort the first three in decreasing order.
Use three old lines, a free sector and a missing sector in that order.
Draw all five uniform angles then five uniform radial fractions of
the respective masses. Set the largest sector's vector to the
negative sum of the others and skip if its length reaches its mass.
Retain the larger eigendirection on each line. Compute mean loss
from half the trace and maximum loss by adding the norm of the
total leakage Bloch vector. Compare the sum of the five square
roots of Gram determinants with both predicted maxima for $2F-1$.
For one-variable concave maxima I used interval trisection and a
comparison tolerance of $10^{-7}$. These finite checks are evidence
in addition to the written proofs.

Both commands passed.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test
```

The build completed 10,164 jobs with the 20 existing unused-tactic
warnings in the order-eight and order-twelve modules. All 4,654
engine checks passed. PILean checked 16 animations with zero engine
errors and zero label gaps below three pixels.

Twelve fresh examples using only `import TDCSG` tested the seven-turn
witness and the six-turn exclusion, an opposite-sign triple, median
idempotence, the missing-edge bound and the empty word. They also
checked the modulus-six decoder and its lower bound on the optimum,
an optimizer beating or tying every finite competitor, the qubit
one-half bound at three, attainment at ten and zero columns at six.

```lean
import TDCSG
open TDCSG.Five TDCSG.Five.Label
example : (1 - zeta) * proj ![0, 2, -2, 2, 0] ∈ depthImage 15 7 :=
  (missing_triple_seven le_rfl 7).mpr le_rfl

open TDCSG.Physics.PhaseCode TDCSG.Physics.QubitRecovery
example {q K : ℕ} [NeZero q] [NeZero K] (J : Fin K → Register q) :
    ∃ (B : Type) (_ : Fintype B) (D : Decoder q K B),
      ∀ (C : Type) [Fintype C] (D' : Decoder q K C), fidelity J D' ≤ fidelity J D := by
  obtain ⟨B, hB, D, hp⟩ := exists_fidelity_eq_polar J
  exact ⟨B, hB, D, fun _ _ D' ↦ (fidelity_le_polar J D').trans_eq hp.symm⟩
```

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.ZoomBoundary, `TDCSG.Physics.QubitRecovery].contains m
```

| Defining module | Theorems including generated declarations | Definitions |
| --- | ---: | ---: |
| ZoomBoundary | 7 | 1 |
| QubitRecovery | 13 | 4 |

All 25 public roots matched by name in `#print axioms` and by name
and kind in the leanexport 3.1.0 stream. Both audits found only
`propext`, `Classical.choice` and `Quot.sound`. The 399,827,476-byte
export included 43,960 theorems, 11,803 definitions, 1,136 inductives,
1,245 constructors and 1,138 recursors. Lean 4.36.0 accepted it with
`leanchecker --from-export` in the empty default kernel. Neither
module contains a proof placeholder, `native_decide` or a new axiom.
