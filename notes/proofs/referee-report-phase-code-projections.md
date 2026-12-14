# Referee report on phase codes and calibrated projection gaps

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The two packages pass independent mathematical review. The phase code gives
exact recovery of all logical matrix units after complete loss of the
unit control. The finite mixed-order radii are attained and algebraic and
converge monotonically to the first infinite-orbit radius. One calibrated
projection gives certified coordinate gaps for short disk tests and physical
endpoints. Both packages are available through `import TDCSG`.
[Phase code](physics-phase-code.md) · [Mixed thresholds](critical-projection-height.md)

## Phase code

- The branch convention is `rotate u a` evaluated at residue $x$ as $a(ux)$.
  The unit branch therefore sends a marker $y$ to $u^{-1}y$. The rows of
  `Decoder` form an isometry on the entire residue register, and
  `entry` traces over both the erased control and discarded decoder
  environment. The factor $1/\varphi(q)$ comes from the two amplitudes
  of the uniform control preparation. The inner product conjugates the amplitude
  for logical input $j$ and output $l$ in the entry for $|i\rangle\langle j|$.
  `Recovers.reference` preserves the $(k,r),(l,s)$ entry for arbitrary
  reference indices $r,s$, including $k\ne l$ and $r\ne s$. This is an
  entrywise theorem even when the reference index type is infinite.
  [Channel](../../TDCSG/Physics/PhaseCodeChannel.lean)
- Correct recovery forces each wrong-logical-output vector in the joint
  environment to vanish. Recovering the logical off-diagonal units forces
  the correct-output vectors for different inputs to coincide. Taking the
  Fourier averages then gives a scalar Gram matrix on each projected
  sector. Conversely, the positive-weight sector columns can be
  normalized, grouped by a common syndrome and extended to an isometry
  on the whole residue space. The construction handles zero weights and
  requires positive logical dimension for the capacity equivalences.
  The phase rank and normalized control eigenvalues are computed for the
  actual encoded vector. [Sector dimension](../../TDCSG/Physics/PhaseCodeSpace.lean) ·
  [Capacity](../../TDCSG/Physics/PhaseCodeCapacity.lean)
- The independent primitive coefficients are indexed by all positive
  divisors of $q/f$. At a prime power, conductor divisibility and the
  totient comparison guarantee a primitive character except at modulus
  two, where the character count stays equal to the count at modulus
  one. Conductor is preserved by a change of level; coprime local
  conductors multiply. At $q=2m$ with $m$ odd all characters descend
  to $m$ and one has conductor $m$, giving minimum sector dimension two.
  The resulting full-rank, exact-rank and unrestricted capacities also
  handle moduli one and two. The rank table uses positive rank and
  counts character sectors with multiplicity.
  [Minimum sector](../../TDCSG/Physics/PhaseCodeWidth.lean) ·
  [Capacity specializations](../../TDCSG/Physics/PhaseCodeFull.lean)
- At modulus six the unit branches give the two ordered pairs $(1,2)$
  and $(5,4)$. The decoder assigns one syndrome per pair, with two
  additional syndromes filling the unused residues $0,3$. The cross
  term between distinct units vanishes even for off-diagonal logical
  inputs. The cross term for a fixed unit is one at the corresponding
  logical output. Thus the decoder also works for each individual
  unknown unit. Modulus two has only one unit, and six is the smallest
  modulus for the full-rank qubit with two or more units.
  [Explicit decoder](../../TDCSG/Physics/PhaseCode.lean)

## Mixed thresholds and projection gaps

- A frame stores both its slope and translation. At radius zero a forward
  turn about the left center can give a second frame at that center while
  both frames evaluate to the same point. On any seed the orbit equals
  the evaluation image of the active forward frames: inactive letters fix
  the point, and the forward generators have finite order. A short support
  for $k+2$ distinct frames records at most $k+1$ pulled-back tests
  at prefix depths at most $k$. Replacing the prefix by a stored path
  preserves the test because the two affine maps agree as maps.
  [Active paths](../../TDCSG/CriticalRadius/ProjectionHeightPaths.lean)
- Every test center is a cyclotomic integer of conjugate bound $2k+1$.
  The norm and compactness give finitely many possible test centers.
  The resulting finite union of closed rays gives attainment, and
  a minimum enclosing disk has squared radius in the common field.
  Below the first infinite-orbit radius the group is finite and the
  number of frames at any seed is bounded by the group cardinality
  times the number of possible slopes. At the first radius an infinite
  orbit already supplies infinitely many frames. This gives a
  nondecreasing supremum formula without a claim of strict increase,
  convergence rate, or algebraicity of the limit.
  [Thresholds](../../TDCSG/CriticalRadius/ProjectionHeightThreshold.lean)
- Multiplying the two calibrated factors removes the auxiliary square root.
  For an external square root the factors are both nonzero on a nonzero
  field element. Apply the field norm to the product, retaining the two
  physical conjugates and bounding the other factor by the physical
  diameter. The exponent in the conjugate-difference bound is
  $2(\varphi(N)/2-1)$. For $N=5,10$, a primitive eighth root and a
  twentieth root would generate a field of degree sixteen inside one
  of degree eight if $\sqrt 2$ belonged to the rotation field. The same
  calibrated direction therefore works at all word depths in those
  cases. The strict half-gap test proves uniqueness conditional on a
  matching candidate. [Product and decoding bounds](../../TDCSG/CriticalRadius/ProjectionHeightBasic.lean)
- Signed words use the appropriate order and radius for each side,
  apply inverses with the same closed-disk test, and count inactive
  letters in the length. A moved point stays in the disk where the
  letter acts, giving the uniform physical bound $1+\max(r,s)$ for
  endpoints from zero. Both endpoints in the separation theorem use
  the same pair $(r,s)$. The tenfold scan uses exact ranks on intervals,
  including singletons, and detects marks with another sample member
  in their strict component. The spacing estimate is conditional on
  bounded physical word lengths from zero. It does not give a
  finite-query sampling scheme or robustness to rank errors.
  [Word and scan bounds](../../TDCSG/CriticalRadius/ProjectionHeight.lean) ·
  [Nondegenerate examples](../../TDCSG/CriticalRadius/ProjectionHeightExamples.lean)

A calibrated site label can distinguish finitely many physical outcomes
with an explicit error tolerance. For an erasure code the necessary
additional test is whether pairs of retained amplitudes have the same
Gram data at each discarded syndrome. An informative next comparison
would use a pair of frames with equal physical endpoint and different
slopes, then test whether measuring the slope distinguishes the
environment vectors for two logical inputs. Neither package supplies
a recovery theorem for partially erased spin references.

## Verification

`lake build TDCSG` passed with 20 existing unused-tactic warnings in the
order-eight and order-twelve files. `lake test` passed 4,654 self-tests
and checked 16 animations. I independently recompiled the eleven defining
modules and both public aggregates into a separate output tree. Eleven
downstream examples passed through that fresh top-level import, including
both reference coherences, coherent branch cross terms, the one-unit edge
cases, nonuniform weights, two mixed-order pairs, coincident frame
evaluations, an inverse on a rim, strict half-gap matching, and a scan
with two visible marks. The example in the phase-code note also passed
through its focused import. Both role TOMLs parse and the new documentation
links resolve.

Lean 4.36.0 accepted both exports in an empty environment.

| Batch | Public roots | Theorem roots | Exported theorem records |
| --- | ---: | ---: | ---: |
| Phase codes | 103 | 67 | 43,562 |
| Mixed thresholds and projections | 72 | 50 | 45,768 |

Every named root occurred in its export. Printed axioms and exported
axioms both gave exactly `propext`, `Classical.choice` and `Quot.sound`
across each batch. The fresh rebuild selected the same roots.

For empty-environment replay, use the [Lean export procedure](referee-report-physics-kernel.md#reproducing-the-replay)
and select these defining modules. Replay the two groups separately.

```lean
  let phase (m : Name) := [
    `TDCSG.Physics.PhaseCode, `TDCSG.Physics.PhaseCodeSpace,
    `TDCSG.Physics.PhaseCodeChannel, `TDCSG.Physics.PhaseCodeCapacity,
    `TDCSG.Physics.PhaseCodeWidth, `TDCSG.Physics.PhaseCodeFull].contains m
  let projection (m : Name) := [
    `TDCSG.CriticalRadius.ProjectionHeight, `TDCSG.CriticalRadius.ProjectionHeightBasic,
    `TDCSG.CriticalRadius.ProjectionHeightPaths, `TDCSG.CriticalRadius.ProjectionHeightThreshold,
    `TDCSG.CriticalRadius.ProjectionHeightExamples].contains m
```

Keep public theorem roots, including generated equations, and public
definitions, inductives, constructors and recursors. The export format
stores the latter inductive declarations together under `inductive`,
with the declaration names in `types`, `ctors` and `recs`. Validate
root coverage against these as well as `thm`, `def` and `opaque`.
