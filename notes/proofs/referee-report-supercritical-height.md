# Independent review of equal-order density and spin thresholds

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The eleven equal-order height modules and `TDCSG.Walls.HeightConsequences`
are available through `import TDCSG`. The review covers their two height
guides and the connection to the existing annulus and code theorems.
[Height proof](supercritical-height.md) ·
[Small-order certificates](supercritical-height-small.md)

## Closed and strict dynamics

The original generators turn clockwise on closed disks centred at
$-1,1$, including their rims. Orbit membership uses the group generated
by these permutations. For $r>0$, the existing `HasDense` asks for a
seed in the stated domain whose orbit closure contains the whole
closed union. `AllDense` requires an inhabited domain and that
closure condition for each seed. The seed domains in the new theorem
are the closed union, the open union and the closed intersection.
Their density target and disk tests are the same. An empty overlap
at $r<1$ makes both predicates false.
[Disk definitions](../../TDCSG/Basic.lean) ·
[Density definitions](../../TDCSG/Supercritical/Basic.lean) ·
[Domain transfer](../../TDCSG/Supercritical/Domains.lean)

For equal order $n\ge8$, the closed overlap has universal infinitude
at $1.98$ and at every larger radius. Thus $U_n\le1.98$ and
$T_n=\max(2,U_n)=2$. The annulus theorem gives density at equality.
The fivefold and sevenfold branches use their established contact
results. The common threshold for existence of a dense orbit and
density of every orbit, in each of the three domains, is attained
and has the following formula.

| Admissible equal order $n$ | $T_n$ |
| --- | --- |
| $5$ | $2\sqrt{4-\sqrt5}$ |
| $7$ | $\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}$ |
| $n\ge8$ | $2$ |

At $n\ge8$ and radius two, every noncentral open-union seed has a
strict orbit with closure the whole closed union. Both centres and
every point outside the open union have singleton strict orbits.
With closed tests both centres have dense orbits at the same
radius. The exact overlap radii at nine and eleven, active-core
density at the overlap endpoint at eight and twelve, and the exact
first radius $F_7$ and its algebraicity remain open.
[Equal-order theorem](../../TDCSG/Supercritical/Height.lean) ·
[Strict classification](../../TDCSG/Supercritical/AnnulusStrict.lean)

## Checks of the height argument

For the chart $x=c(1-y)$, rotating by $u^{-1}$ about $c$ gives a
point with offset $cu^{-1}(2u-y)$ about $-c$. Rotating it by $u$ about
$-c$ gives the point with coordinate $2u-y$ in that chart. Each
block is a power of an actual generator at its centre and each block
keeps its test distance fixed. The two tests are precisely the
closed norm bounds for the input and output coordinates. The
finite-orbit contradiction uses at most two coordinates per
physical site. At an overlap seed both coordinate norms are at
most $1.98$ and their sum is at least two. At least one coordinate
therefore lies in $[0.05,1.98]$, where the proof takes its maximum.
[Switch and finite-set argument](../../TDCSG/Supercritical/HeightBasic.lean)

For $n\ge13$, the cyclotomic embedding is extended as a rational
linear map on arbitrary complex coordinates by linear extension on
a submodule. Additivity on a given chart suffices, including for
nonalgebraic seeds. The projection changes by
$H(y)\mapsto2\operatorname{Re}(u^k)-H(y)$.
The sign lemmas allow either projection sign. For the exceptional
order fourteen, the coprime exponent is $3$. Near alignment the
four powers at offsets $\pm1,\pm2$ have the desired sign available.
Away from alignment the extra power is chosen on the side towards
the target. This keeps all four within the legal angular window.
The choice at order twenty and above uses the three powers near
an angular bias of $30^\circ$. The bounds preserve the annulus
with weak inequalities at both radial endpoints.
[Embedding](../../TDCSG/Supercritical/HeightEmbedding.lean) ·
[Sign lemmas](../../TDCSG/Supercritical/HeightSigns.lean) ·
[Angular bounds](../../TDCSG/Supercritical/HeightStep.lean)

At orders nine and eleven, the small-order height values on the
first independent powers extend via the cyclotomic relations and
rational linearity. An independent integer enumeration from the
weight vectors checked 20 strict-sign triples, 11 weak-sign
neighbour pairs, 18 weak-sign bracketing pairs and all nine
six-route menus at order nine. A weak-sign return preserves or
increases absolute height before the next triple gives a strict
increase. For the near-alignment order-nine route, both intermediate
and final coordinates are checked. After two switches the effective
weight is the first weight minus the second when expressing the
absolute height in the one-step convention.
[Weights](../../TDCSG/Supercritical/SmallHeightWeights.lean) ·
[Route geometry](../../TDCSG/Supercritical/SmallHeightNine.lean)

## Exact correction on one register

The spin proof uses counting measure, one complex amplitude per
site in the first moving-frame line, and the lifted unitary
$|x\rangle\mapsto s_G(x)|gx\rangle$. The code definition asks for
orthonormal logical columns supported in the closed union and scalar
compression of every relative lift on every pair of columns. There
is no erasure. A common-syndrome, common-signature ball constructs a
code below $T_n$ for each alphabet embedding into $\mathbb C$. Closed
orbit density at the threshold separates transported disk signatures,
including at the centres. Signature projections then exclude any two
orthonormal columns even with arbitrary square-summable supports.
The exact positive-radius range for a nontrivial alphabet embedding
into $\mathbb C$ is $0<r<T_n$.
[Spin equations](../../TDCSG/Walls/SpinKLBasic.lean) ·
[Signature projections](../../TDCSG/Walls/SpinKLSign.lean) ·
[Equal-order consequences](../../TDCSG/Walls/HeightConsequences.lean)

The phase-free permutation model acts by $|x\rangle\mapsto|gx\rangle$.
At $n\ge8$, the general infinite-suborbit criterion gives the
sufficient obstruction at $100(\lceil4(2+10)\rceil+1)=4900$,
including equality. A code exists at $0<r<2$ for any alphabet that
embeds into the plane. At ten the separate bound $40$ still applies.
The exact phase-free threshold for arbitrary superpositions near
two remains open. The conjugated $n$-cycle from attained density
gives finite-support constraints there. The projection argument for
arbitrary phase-free columns uses infinite stabilizer suborbits.
[Phase-free equations](../../TDCSG/Walls/PermutationKL.lean) ·
[General suborbits](../../TDCSG/Walls/PairGeneralInfinite.lean) ·
[Tenfold obstruction](../../TDCSG/Walls/PermutationKLDisk.lean)

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,742 jobs. It reported 20 existing unused-tactic warnings
in the order-eight and order-twelve critical-radius files.

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed all 4,654 orbit-engine checks. PILean checked 16 animations with
zero engine errors and zero label gaps below three pixels.

Twenty-nine fresh examples importing only `TDCSG` passed. They
covered all three threshold branches, closed-overlap infinitude at
$1.98$ for nine, eleven, fourteen and twenty, both density
predicates at two in each seed domain, the absence of density at
$1.98$ and the empty-overlap case. They also covered closed density
at a centre, a noncentral strict orbit at two, both centre singletons
and the singleton outside the open union, spin-code existence below
two, spin-code exclusion at the fivefold, sevenfold and radius-two
endpoints, and the phase-free bounds at $40$ and $4900$.

```lean
import TDCSG

open Set Metric TDCSG TDCSG.CriticalRadius TDCSG.Supercritical

example : AllInfinite 11 11 1.98 (overlap 1.98) :=
  (allInfinite_overlap_iff (admissible_of_seven_le (by decide) (by decide))).2
    Height.overlap_le_eleven

example : closure (orbit 11 11 2 2 leftCenter) = closedUnion 2 := by
  have hp : leftCenter ∈ closedUnion 2 := .inl (mem_closedBall_self (by norm_num))
  exact (denseOrbit_iff_closure_eq hp).mp
    (((density_iff_of_eight_le (n := 11) (by decide) (by norm_num)).2.mpr le_rfl).2 _ hp)

example : strictOrbit 11 2 leftCenter = {leftCenter} :=
  Annulus.smaller_two_singleton (.inr (.inl rfl))

example : ¬ PermutationKL.ExistsCode (Fin 2) 11 11 4900 :=
  PermutationKL.not_existsCode_of_eight_le (by decide) le_rfl
```

All 54 public roots were present in `#print axioms` and in the
export under their declared kinds. The only axioms are
`propext`, `Classical.choice` and `Quot.sound`. The reviewed
sources contain no placeholders, `native_decide` or axiom
declarations. With leanexport 3.1.0 the 402,371,094-byte stream
contains 41,482 theorems, 11,061 definitions, 1,021 inductive
types, 1,132 constructors and 1,023 recursors. Lean 4.36.0 accepted
the stream with `leanchecker --from-export` from the empty default
kernel.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| `Height` | 8 | 0 |
| `HeightAngles` | 3 | 0 |
| `HeightBasic` | 2 | 0 |
| `HeightEmbedding` | 2 | 0 |
| `HeightLarge` | 1 | 0 |
| `HeightSigns` | 4 | 0 |
| `HeightStep` | 1 | 0 |
| `SmallHeight` | 2 | 0 |
| `SmallHeightGeometry` | 9 | 2 |
| `SmallHeightNine` | 2 | 0 |
| `SmallHeightWeights` | 10 | 4 |
| `HeightConsequences` | 4 | 0 |

## Reproducing the replay

Use the [annulus replay procedure](referee-report-supercritical-annulus.md#reproducing-the-replay)
with the selector below. Use `THM` and `DEF` kinds in the inventory
as in that procedure. Verify the axioms across wrapped output lines.
Save the example block in a fresh scratch file such as
`.lake/EqualHeightExamples.lean` and run
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean .lake/EqualHeightExamples.lean`.

```lean
  let selected (m : Name) := [
    `TDCSG.Supercritical.Height, `TDCSG.Supercritical.HeightAngles,
    `TDCSG.Supercritical.HeightBasic, `TDCSG.Supercritical.HeightEmbedding,
    `TDCSG.Supercritical.HeightLarge, `TDCSG.Supercritical.HeightSigns,
    `TDCSG.Supercritical.HeightStep, `TDCSG.Supercritical.SmallHeight,
    `TDCSG.Supercritical.SmallHeightGeometry, `TDCSG.Supercritical.SmallHeightNine,
    `TDCSG.Supercritical.SmallHeightWeights, `TDCSG.Walls.HeightConsequences].contains m
```
