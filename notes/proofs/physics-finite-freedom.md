# How much does finite freedom cost?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At orders eight and eight and radius 128, one substitution of two
disk words can separate all 6,973,568,801 reduced words through
length 20 at one seed. All recorded endpoints lie in the radius-$1/10$
patch, with every spinor preserved in the moving frame. Intermediate
disk steps can leave the patch. **At least one substituted word needs
2,610 signed blocks.** No fixed substitution
works through every depth, even when we compare its action on entire
fibres at any fixed finite number of sites.

Existence follows from [simultaneous matching](physics-spin-wrap.md).
The cost and impossibility results are [Lean theorems](../../TDCSG/Physics/FiniteFreedom.lean).
A signed block is one arbitrary integer power of one disk generator.
Costs count blocks, including inactive ones, in multiplication order.
The rightmost block acts first.

## Plane, spin and matching

Fix positive radius $r$ and least common multiple $P=\operatorname{lcm}(m,n)\ge3$
in the [closed two-disk system](https://arxiv.org/abs/2302.12950)
at $-1,1$. Write $d=\varphi(P)$ and put
$$
 G(R,B)=\left(1+4R(4B+1)^{d/2-1}\right)^2
 \le (1+4R)^2(4B+1)^{d-2}.
$$
Here $\varphi$ is Euler's totient and $R\ge0$. As the word varies through at most
$B$ blocks, the following bounds hold for fixed input sites.

| Observation | Upper bound on distinct results |
|---|---:|
| Ordered planar endpoints on $t$ probes | $[P G(r+1,B)]^t$ |
| Full moving-frame input-output maps on $t$ probes | $[2P G(r+1,B)]^t$ |
| One endpoint of norm at most $q$, preserving all frame coordinates | $G(q,B)$ |

[block_frame](../../TDCSG/Physics/FiniteFreedomFrame.lean) writes the
action above each seed $x$ as $y=p^2x+b$, with $p^{2P}=1$.
In moving coordinates the spin action is diagonal with entries
$p,\bar p$. A block firing at $c$ multiplies the phase by its
signed half-phase $u$ and replaces $b$ by $c+u^2(b-c)$. A miss
changes neither. Hence $b$ is a cyclotomic integer with all conjugates
bounded by $2B$, independently of the seed and the integer exponents.

Group by slope before subtracting endpoints. Then a nonzero difference
has integral absolute norm at least one. Two embeddings give the
physical modulus, and the rest cost at most $4B$ each.
[block_gap](../../TDCSG/Physics/FiniteFreedomPacking.lean) gives
separation at least $1/L$, $L=(4B+1)^{d/2-1}$, also valid at zero
budget. Divide each coordinate interval into bins of width $1/(2L)$
by flooring from its left endpoint. A disk of radius $R$ needs at
most $(1+4RL)^2$ labels. The exterior of the radius-$(r+1)$ disk
is fixed. Each slope permits two phases, while preserving every
spinor forces $p=1$ by testing the first basis vector.
These are `endpoint_bound`, `fibre_bound` and `matching_bound`.

## Free balls

The [two-generator free ball](../../TDCSG/Physics/FiniteFreedomBall.lean)
of radius $k$ has $2\cdot3^k-1$ elements. Literal reversal and sign
change preserve block count. With at most $D$ blocks per generator,
each entry of the table must therefore be at least $2\cdot3^k-1$
for the corresponding separation task at $B=kD$. In particular
`distinguish_cost` gives
$$
 2\cdot3^k-1\le G(q,kD).
$$
For $d>2$ and fixed $q>0$ this forces
$D=\Omega(3^{k/(d-2)}/k)$. More generally at fixed positive $D$
and $d>2$ the signed bound requires $\Omega(k/\log k)$ probes.
These asymptotic forms follow by elementary rearrangement.
`eventual_collision` allows new sites and new substitutions at
each $k$ under fixed budgets. `no_free_fibres` and `no_free_orbit`
exclude free orbits. The colliding pair can depend on the probe
list. Existence of a free subgroup and the entropy of any particular
dynamical system remain separate questions. Compare
[Abért's criterion for absence of laws](https://arxiv.org/abs/math/0306364).

## Sharpness for separate words

**Written argument.** Suppose $m,n\ge3$, $P=5$ or $P\ge7$, $r>25$
and $q>0$. At the zero seed the exponent $d-2$ is attained even
inside the correction class of zero with trivial frame transport.

Let $\zeta=e^{-2\pi i/P}$ and let $M$ be the dense group of unrestricted
translations with trivial phase. [Conjugating by a Bézout word](../../TDCSG/Physics/SpinWrapDensity.lean)
gives $\zeta M=M$. Thus $A=(e^{2\pi i/m}-1)M$ is dense, stable under
$\zeta$ and contained in $M$. Choose $0\ne\delta\in A$ with
$4|\delta|<\min(q,1,r-25)$. Represent positions modulo
$\mathbb Z\delta+\mathbb Z\zeta\delta$ in the half-open parallelogram
with real coordinates in $[0,1)^2$. Its points have norm below $2|\delta|$.

For each $2\le j<d$, add $\delta\zeta^j$ and reduce back into
this parallelogram. There are only finitely many possible actual
increments. In each of the two coordinates the floor correction
has at most two choices. Each increment belongs to $A$ and has
norm below $4|\delta|$. Pick a word for it at zero by
[signed_closed](../../TDCSG/Walls/MixedSpelling.lean) at radius 25.
The whole translation and its phase are preserved. By `Active.shift`
the same word works throughout the parallelogram at radius $r$.
The maximum length over this fixed menu is finite.

Using each addition independently between zero and $N$ times costs
$O(N)$ blocks and yields $(N+1)^{d-2}$ distinct endpoints. Equality
would give a rational relation among $1,\zeta,\ldots,\zeta^{d-1}$,
excluded by the [cyclotomic degree](../../TDCSG/CriticalRadius/QuarticCosets.lean).
Here the choice of increment can depend on the current point.
A matching upper construction for **two common substituted words**
remains open. The following construction handles one local correction.

## A shared correction and its rim clearance

[SpinIsolation](../../TDCSG/Physics/SpinIsolation.lean) tests clearance
along the actual orbit, including blocks that miss their disks. The
clearance at a test is the absolute difference between the distance to
the selected centre and the radius. Reversing a word at its endpoint
preserves the lower bound on clearance. Strict clearance at each site
of a finite set gives a single positive lower bound for that set.

At orders eight and eight and radius 128, supply two access words
$u,u'$ and a translation word $p$ of displacement $d$, with the
placement and branch hypotheses of `isolate_eight`. One common word
then displaces the selected site by $(e^{2\pi i/8}-1)d$, fixes each
site with matching branch decisions at the two placements and preserves
the spinor in moving coordinates. Its length is
$$
 128+2(|u|+|u'|)+4|p|
$$
signed blocks. Four sweeps of 31 blocks and four conditional tests
account for 128. The middle translation must compensate for slope $-1$.
Without compensation a single correction on a miss branch drifts by
$-2d$ under the control's own branch hypotheses.

**Obstruction.** Two inputs closer than twice the common margin $e$
must make the same decision at every test. Each block then preserves
their distance. Hence if their displacements differ by more than twice
their initial separation, $e$ is at most half that separation. This
constrains the placement of nearby sites across a floor jump. Neither
the placement lengths nor a common margin over growing grids are supplied
by the local construction.

## Two uses of the bound

The [moving memory converse](physics-surplus-memory.md) uses arbitrarily
large pools of matched targets for each name. A cap of $B$ blocks
limits each such pool inside the patch to $G(q,B)$, even before
simultaneous matching. The optimal memory with that cap is open.
Likewise, [packing cyclic readings](holonomy-cyclic-sensor.md) counts
output slots. Realizing many distinct marked endpoints from one seed
also requires a spelling budget.

For admissible orders take an injective active frame ray at the
[first radius](critical-active-triples.md) $F$. If two occurrences of
a word of $k+1$ centres start $h>0$ steps apart at equal slopes, then
$$
 1\le 2\sqrt{F^2-T_k^2}\,(2h)^{d/2-1},
$$
where $T_k$ is the mixed frame threshold. At equal slopes and equal
first centres the pulled-back test difference has the norm of the
site difference. Frame injectivity makes it nonzero, and its conjugates
are bounded by $2h$. Combine the norm argument with `site_bound`.
The [Lean client](../../scripts/physics/FiniteFreedom.lean) checks this inequality.

## Replay

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG.Physics.FiniteFreedom TDCSG.CriticalRadius.ActiveTripleItinerary
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/FiniteFreedom.lean --check
```

The [client](../../scripts/physics/FiniteFreedom.lean) checks the 2,610-block
obstruction in Lean. It also rules out three signed probes at depth
100 with eight blocks per generator. At depth 1,000 the same integer
comparison needs at least 32 planar or 31 signed probes. These last
two figures are executable arithmetic. All are necessary bounds.
The axiom checks give only `propext`, `Classical.choice` and `Quot.sound`.
