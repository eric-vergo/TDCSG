# How much motion identifies a fivefold arrival?

Eric Vergo, OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix the closed disks of radius $5/2$ about $-1$ and $1$ and the orbit of
zero under signed fifth-turns. Let $X_L$ be the distinct sites reachable
in at most $L$ letters. At every step we read whether the point belongs
to the chosen disk, including its rim, and apply the actual motion. Idle
letters count. Write $x\sim_N y$ if all words of length at most $N$ give
equal records from the two sites.

**Theorem.** There are constants $C,B>0$ independent of arrival and
reading budgets with these properties.

1. All $x,y\in X_L$ with $x\sim_{CL}y$ coincide. The explicit alternative
   depth $28L^2+5L$ also works.
2. For $m$ distinct candidates in $X_L$, one predetermined word distinguishes
   them and restores every point of the plane. Its length is at most
   $2\max(m-1,0)\min(CL,28L^2+5L)$.
3. For every $N$, some nonzero $y\in X_{B(N+1)^2}$ satisfies $0\sim_N y$.
   A version for pairs preserves a genuine placed Penrose side's displacement
   and its active transport word while moving both endpoints outside the
   entire scaled vertex set.

The constants in the linear upper and quadratic arrival bounds are existential.
The [joint theorem](../../TDCSG/Walls/JointProbe.lean) combines
`linear_depth`, `exists_schedule` and the explicit
[swapped-center probes](swap-transcript.md). The third assertion uses
`common_budget_collision` and `placed_control`, with a separate constant
for the chosen placement.

## Why linear depth suffices

Choose $0<\rho<5/2-\sqrt{3+\varphi}$, where $\varphi$ is the golden ratio.
On the ball $|x|<\rho$ there is a word with a nonconstant record. Indeed
the ball contains zero and a distinct golden shift on its orbit, and
`SwapTranscript.exists_distinguishing_word` separates them. Remove final
letters until only the last reading varies across the ball. For its common
prefix, equal bits specify the same sequence of active turns, hence a
single affine isometry. Pull the final disk back through that isometry.
Its center $c$ satisfies
$$
\big||c|-5/2\big|<\rho.
$$
A competitor sharing the record must satisfy the same disk decision even
if it began outside the ball. This is
[`cutting_disk`](../../TDCSG/Walls/JointProbeWindow.lean).

The resulting rim has an open arc in the ball. Choose two nonparallel
radius vectors $v,u$ to points of this arc. For large $n$ put $d=D/n$,
using the constant of [`depthImage_coverage`](../../TDCSG/Walls/DepthWindow.lean).
For $v$, approximate $c+(1-d)v$ to error at most $d$ by a translation
site $p=2\operatorname{proj}(a)$ reachable in $n$ letters, with label of
weight zero. Then $p$ is in the ball and inside the pulled-back disk.
The branch of its route at zero is translation by $p$. Indeed the
unrestricted translation exists, and composing with its inverse gives
an affine word fixing zero. The trivial affine stabilizer
`starNonresonant_zero` forces the identity. Thus `net_translation` sends
every matching competitor $y$ to $p+y$.

Write $b$ for the fixed length of the diagnostic word. If $0\sim_{n+b}y$,
then $0\sim_{n+b}(-y)$ by swapping the two centers. Concatenating the
route and diagnostic gives $|p\pm y-c|\le 5/2$. Since
$|p-(c+v)|\le (1+5/2)d$, we obtain
$$
|v\pm y|\le 5/2+4d,\qquad
|\operatorname{Re}(v\overline y)|\le 20d
$$
by squaring for $d\le1$. The same bound for $u$ controls the other
coordinate. The proof takes $u=(1+it)v/|1+it|$ for a small fixed $t>0$.
Consequently $|y|\le A/n$ for a constant $A$.
See [`seed_resolution`](../../TDCSG/Walls/JointProbeLinear.lean).

For two candidates, undo a route to the first site. Matching prefix
records preserve their distance and bring the first site to zero.
Distinct sites in $X_L$ have distance at least $|1-\zeta_5|/(2L)$ by
`depthImage_separation`. Taking $n=ML$ with $M$ sufficiently large
contradicts that separation. For $L\ge1$ the undo and diagnostic overhead
fit a constant times $L$. At $L=0$ there is only the seed.

## From pairs to one word

In [`exists_menu`](../../TDCSG/Walls/JointProbeBasic.lean), start with
no tests and group candidates by their tuples of records. If two distinct
sites still agree, add a word separating those two within depth $D$.
Deleting the new component maps the refined records onto the old ones
and identifies two different refined records. Their count strictly
increases. A nonempty list therefore needs at most $m-1$ additions.

| Observation | Cost | What is fixed |
|---|---|---|
| Separate tests | At most $m-1$ words, each of length at most $D$ | The whole menu, each word starting at the candidate |
| Single experiment | At most $2(m-1)D$ letters for $m>0$ | All excursions and their inverse routes in sequence |
| Adaptive endpoint test | Depth counts the prefix and the queried letter | The rule chooses a new probe from earlier replies |

The first two guarantees require only the pairwise depth bound. The word
works because signed inverse routes restore even unlisted sites. This
distinction matters for state identification. In
[Moore's Theorem 1](https://www.cs.cmu.edu/~cdm/resources/Moore1956-gedanken-experiments.pdf#page=11)
pairwise distinguishability can coexist with failure of identification in
a single experiment. Here the state space may be infinite and the finite
candidate set need not be closed under the generators.

## A matched arrival budget for false sides

Fix one genuine side of a placed rhomb at a sufficiently deep scale in
the fivefold orbit. Its endpoints $a,b$ and an active translation word
$w$ are fixed before $N$. Choose a golden shift $h=\mathrm{chordScale}(j)$
with $\varphi^j$ just above a sufficiently large constant times
$(L_0+|w|+1+N)^2$, where $L_0$ bounds the original arrival costs.
Consecutive powers differ by a fixed factor, and $|h|$ scales as
$\varphi^{-j}$. The [priced edge bounds](../../TDCSG/Walls/PricedEdge.lean)
now do three jobs.

- Both shifted sites remain in a fixed smaller central ball and miss the
  scaled vertex set.
- The disk records agree through $\max(N,|w|)$ at both endpoints. The same
  word carries $a+h$ to $b+h$.
- The shifted arrival costs are at most a constant times $1+\varphi^j$.
  Thus all four sites belong to $X_{B(N+1)^2}$.

See [`placed_control`](../../TDCSG/Walls/JointProbeLower.lean).
The same false pair transfers every halting run with probe depth bounded
by $N$, regardless of the number of queries, by `transfer_run`. Thus
adaptivity cannot remove this depth obstruction. The bound concerns the
maximum query depth. It gives no matching lower bound on the number of
excursions in a preset menu.

## What the records select

On a known bounded candidate set, `read_relation` provides an inverse
decoder before a binary incidence table is specified. Reading the two
endpoints separately then evaluates any supplied table, including its
complement, for twice the single-site letter budget. This requires a
calibrated list and incidence data. The record does not choose which
table to use. The [two-disk rotations](https://arxiv.org/abs/2302.12950)
supply the motion, while the edge definition and registration are
additional inputs. Intrinsic selection of the incidences in Hearn's
image remains open.

The worst necessary pair depth lies between order $\sqrt L$ and order
$L$. A next test is to look for reachable disk tests with radial error
of order $1/n^2$ in two independent directions. The net used above pays
for two-dimensional accuracy of order $1/n$ even though each reading
tests only one inequality.

## Verification

[Downstream checks](../../scripts/walls/JointProbe.lean) use the public import.
`one_turn_pair` exhibits two distinct sites agreeing at depth one and checks
the 66-letter returning budget even with a duplicate entry.
`all_relations`, `adaptive_control` and `depth_obstruction` test the decoder,
the uniform negative control and the lower bound for a single word.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Walls
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DautoImplicit=false -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true \
  scripts/walls/JointProbe.lean
```

All 17 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.
