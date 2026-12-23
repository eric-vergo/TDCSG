# Shared words for the fivefold annulus edges

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At the [312-target threshold](walls-target-tree.md) the shortest signed
walks along individual prescribed edges take **45 to 63 turns**. Sharing
a word can cost much more. For three parallel edges, every pair can share
an active word in at most 46 turns, but all three together need **183**.
Allowing different sites to skip different turns reduces this to **52**.

These minima and the tables below are exact finite searches in the
[Lean executable](../../scripts/walls/TargetEdges.lean). The two positive
replays `TargetEdges.active_witness` and `TargetEdges.piecewise_witness`
are kernel proofs on the cyclotomic addresses. They check the lengths and
endpoints of explicit words. The physical theorems
`TargetEdges.piecewise_physical` and `TargetEdges.active_physical`
lift them to the actual disk action. They give upper bounds throughout
$R\le r<5/2$. Minimality at $R$ and the search algorithms have
written arguments and executable checks.

## Which edges and which words?

Use the closed order-five disks about $\pm1$ at $R=\sqrt{14753-9114\varphi}$.
Write $\zeta=e^{2\pi i/5}$, $D=1-\zeta$ and $x=(13-8\varphi)q$.
The physical point is $Dx$. A request takes $q$ to $q+2\zeta^k$,
$0\le k<5$, with both addresses in `annulusTargets`. These five
orientations count each unordered edge once. In the [shift-one
window](walls-golden-transfer.md#the-finite-apparatus) chart $y=(q+1)/2$
the step is a unit vector. For each pair, `twoSides` tries the eight
transverse shifts $\pm 2\zeta^j$, $j\ne k$, testing both translated
endpoints with `target` even outside the annulus. Exactly one passes on
each side. Thus all 543 steps are sides of detected four-corner rhombs.
This is an induced vertex crop. The search does not count every tile
meeting the annulus or claim the entire orbit is a tiling.
See [Hearn et al., pp. 30 and 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf)
for the disk action and [Mazáč, Fig. 5](https://journals.iucr.org/a/issues/2023/05/00/nv5007/)
for the four Penrose windows.

Read `a,b` clockwise and `A,B` counterclockwise, left to right.
An active word requires **every** turn to pass its closed test on **every**
start it serves. At centre $c=\pm1$, the test is $|Dx-c|\le R$, and
the successors are $\zeta^{-1}(x-c)$ and $\zeta x+c$ respectively.
The piecewise action fixes a site on a failed test. For a single start
one can delete all idle turns. With several starts those deletions
can differ.

The unrestricted affine action of an active word serving even one
request is a translation. Indeed
both endpoint addresses $x$ reduce to $1$ modulo two. Each inverse
turn then acts as $F(x)=\zeta x+1$ and each clockwise turn as $F^{-1}$.
Since $F^5=1$ as a map and $F(1)\ne1$, the net exponent is zero modulo
five. The translation in $x$ must be $(13-8\varphi)2\zeta^k$, so a
single active word cannot serve different directions.

## Covering and packing

A column lists starts served by one word. The **cover** is the least
number of columns reaching every feasible start. The **packing** is the
most starts no two of which share a column. Entries give feasible starts,
cover and packing at each cumulative budget. The last column fixes the
requests to the 187 already feasible at 45 and allows either 46 or 47
turns. Both budgets give the same counts there.

| $k$ | Pairs | 45 | 46 | 47 | Fixed at 46 and 47 |
|---:|---:|---:|---:|---:|---:|
| 0 | 111 | 65, 8, 8 | 93, 14, 13 | 107, 18, 18 | 65, 8, 8 |
| 1 | 107 | 22, 5, 5 | 39, 9, 9 | 71, 16, 16 | 22, 5, 5 |
| 2 | 109 | 14, 3, 3 | 14, 3, 3 | 86, 18, 18 | 14, 3, 3 |
| 3 | 109 | 23, 5, 5 | 38, 9, 8 | 71, 19, 19 | 23, 5, 4 |
| 4 | 107 | 63, 7, 7 | 91, 14, 14 | 100, 16, 16 | 63, 7, 7 |
| **Total** | **543** | **187, 28, 28** | **275, 49, 47** | **435, 87, 87** | **187, 28, 27** |

**Why the gap?** Work with maximal columns and the minimal nonempty
rows of their incidence matrix. For $k=3$ take
$$
A=(7,10,2,-6),\quad B=(7,8,-2,-8),\quad C=(3,2,-6,-8).
$$
On the fixed requests at 46, number the six columns from zero in order
$BC$, three unrelated columns, $AB$, $AC$. The rows of $A,B,C$ have
bit masks **48, 17, 33**, or $\{4,5\},\{0,4\},\{0,5\}$. All other
minimal rows are singletons $\{1\},\{2\},\{3\}$. The three pair
rows need two words but contribute only one to a packing. At 46 on
all feasible requests this triangle sits beside seven singletons.
At 47 the full cover and packing agree despite the persistent triangle
on the fixed requests. Equality alone does not imply that pairwise
compatibility suffices.

At $k=0$ and 46, index the full maximal columns from zero by increasing
integer mask with starts in lexicographic order from the least significant
bit. Nine singleton rows are disjoint from two groups of five rows.
The first group in `gapRows` is covered by columns 19 and 26 and its
first two rows are disjoint. The second group is
$$
\{16,17\},\quad \{13,14,17\},\quad \{3,5,6\},\quad
\{6,9,10,13\},\quad \{9,10,13,14,16\}.
$$
Rows 1, 2 and 5 intersect pairwise with empty triple intersection.
Rows 3 and 4 intersect, so the packing is at most two, attained by
rows 1 and 3. Row 3 misses the triangle entirely, forcing three
columns, and $6,16,17$ suffice.

## How to reproduce the searches

1. **Individual paths.** `depths` propagates two sets of bits per site
   for starts and destinations within distance $d$, taking unions over
   the site and its neighbours. Signed moves are reversible. Intersect
   starts at $d$ with destinations at $d-1$ for the bound $2d-1$,
   or both at $d$ for $2d$, by cutting a path at its middle. The first
   intersections give 187, 88, 160, 60, 29, 13 and 2 at lengths 45
   through 51, then one each at 52, 55, 58 and 63. The search places no
   annulus restriction on intermediate sites.
2. **Shared words.** `dictionaries` stores a prefix as
   $x\mapsto\zeta^j(x+b)$. Put $u=\zeta^{-j}c$. The next closed test
   pulls back to centre $u-Db$ in the physical plane. The clockwise
   update is $(j-1,b-u)$ and the inverse update is
   $(j+1,b+\zeta^{-1}u)$. Each step changes one signed coefficient in
   the five powers of $\zeta$. The only relation is their sum, so the
   least absolute coefficient sum for the residual translation is
   obtained by subtracting the median of the five coefficients.
   Prune when this lower bound or the circular distance to exponent
   zero exceeds the remaining budget. At fixed depth and state keep
   only maximal masks because a common suffix intersects each mask
   with the same further tests. Collect terminal masks cumulatively,
   intersect again for fixed requests and remove dominated columns.
   Direct `targetTrace` replay checks **all** full maximal masks, and
   their union must match the individual search at every budget.
3. **Optimization.** Superset rows are redundant for covering. In a
   packing they can be replaced by contained nonempty rows while
   preserving disjointness. Branch on each column of the first row
   for covering. For packing, include the row and remove all rows
   intersecting it, or exclude it. A disjoint row can always be included.
   Both recursions remove at least the first row at each step.
4. **Three starts.** Bidirectional breadth-first search on tuples of raw
   sites gives active lengths $45,45,46$ for $AB,AC,BC$, then 183 for
   $ABC$. For piecewise words, first compute individual reverse distances
   from each destination through depth 52. Discard a tuple if any
   distance exceeds the remaining budget. A missing distance exceeds
   52, and a repeated tuple cannot improve its first arrival. The
   search fails at 51 and succeeds at 52. In `idleWord`, positions
   30 and 38 idle at $A,B$, while 28, 29, 31 and 39 idle at $C$,
   counting from one. All eight skipped tests have squared distance
   at least $25/4>R^2$. Since every individual cost is at least
   45, a successful 45-turn word cannot idle. The table only addresses
   active words at higher budgets.

The [cyclotomic model](../../TDCSG/CriticalRadius/Five/Cyclotomic.lean)
compares signs in $\mathbb Z[\varphi]$ by separating signs before
squaring. The [target replay](../../TDCSG/Walls/TargetTreeReplay.lean)
gives the disk tests and signed moves. Run from the repository root.
Use `--data` for the words, column masks, covers and packings.

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build TDCSG.Walls.TargetTree TDCSG.Walls.ActiveTrapReplay
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/walls/TargetEdges.lean --check
```
