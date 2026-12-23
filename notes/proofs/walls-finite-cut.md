# What finite barriers can certify

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**A finite barrier can lose information in two ways.** The best lower
bound can fall short of the price of a path. Even when it gives the
right supremum, no finite set may attain it. Both effects occur for
fivefold disks if we specify the source. Allowing either source repairs
the first failure in the [pin example](walls-pin-germ.md). The second
failure survives at the first critical radius.

## The price and the two bounds

Use [Hearn et al.'s two disks](https://arxiv.org/abs/2302.12950) with
centres $-1,1$ and common nonzero order $n$. Let $d(x,y)$ be the
[endpoint price](../../TDCSG/Continuation/RadiusEndpoint.lean), the
infimum over all words taking $x$ to $y$ of the largest distance to
the turning centre just before a letter. An empty word costs zero.
Unrelated points have price $+\infty$. Write $O_r(x)$ for the closed
orbit, $O_{<r}(x)$ for the union of all smaller closed orbits and
$T(x)$ for the first radius with infinite closed orbit from $x$.

A barrier at $r$ is a finite set containing $x$, excluding $y$ and
closed under each of the four signed letters wherever its cost is
strictly below $r$. Write $B_x$ for the supremum of certified radii,
and $B$ for the supremum when either endpoint may be fenced. Use zero
for the empty supremum. When some radius has an infinite group,

$$
B_x=\min\{d(x,y),T(x)\},\qquad
B=\min\{d(x,y),\max(T(x),T(y))\}.
$$

[FiniteCutBasic](../../TDCSG/Walls/FiniteCutBasic.lean) proves
`fence_iff`. At $r>0$ every barrier contains $O_{<r}(x)$, which is
itself a barrier if finite and missing $y$. Strictly below $T(x)$
even $O_r(x)$ is finite. Strictly above it the strict orbit contains
the infinite orbit at $T(x)$. These are the two inequalities in
[FiniteCutValue](../../TDCSG/Walls/FiniteCutValue.lean) `iSup_fence`
and `iSup_either`. If every group is finite, `iSup_fence_of_empty`
gives $B_x=d(x,y)$.

The graph comparison is [Lyons, Peres and Schramm, Lemma 3.2](https://rdlyons.pages.iu.edu/pdf/AOP0151.pdf#page=7).
Their free and wired path comparisons use arbitrary cuts and cuts
with a finite side for injective edge labels. The Lean proofs here
allow the repeated costs of disk turns and use no spanning forest
theorem.

## Three checks at a positive price

1. **Value.** By `gap_iff`, $B<d(x,y)$ exactly when there are $r<s$
   with both closed orbits infinite at $r$ and still separate at $s$.
   Separation at a single radius is insufficient.
2. **Barrier.** At $r=d(x,y)$ a sharp barrier exists exactly when
   at least one strict orbit is finite. Its smallest possible size
   from a given root is the size of that strict orbit. In
   [FiniteCutBudget](../../TDCSG/Walls/FiniteCutBudget.lean),
   `either_within_iff_forall_lt` proves that the same budget works at
   $r$ if it works at every smaller positive radius. The root may
   change with the radius. Each finite patch of a strict orbit fits
   at a single smaller radius, so an infinite strict orbit eventually
   exceeds every budget.
3. **Word.** By `mem_orbit_iff_attained`, a word realizes the price
   exactly when $y\in O_r(x)$. By `infinite_both_of_missed`, if it
   fails, both closed orbits at $r$ are infinite. A finite component
   has positive clearance to its next exit.

The [fivefold examples](../../TDCSG/Walls/FiniteCut.lean) test these
distinctions. At $R=\sqrt{3+\varphi}$, `critical_split` uses two
disjoint infinite strict orbits in one closed orbit. A word attains
$R$. Finite barriers work at every positive price below $R$ and
fail at $R$ from both sides. In `pin_budget`, for $\|h\|\le 1/1000$
the moving pair $\zeta^4 h,y+h$ has price $\|v+h\|$ in the
[pin coordinates](walls-pin-germ.md). The first side gives at most
$R+\|h\|$, strictly below the price. The second side needs exactly
40 sites at equality.

## Sharp uniform budgets

`Certified n r N` requires an optimal word and a matching barrier
with at most $N$ sites for every pair of price $r$. The budget counts
sites. The word length is unrestricted.

| Common order | Endpoint price | Least budget |
| --- | --- | --- |
| Any admissible $n$ | Above the closed-union threshold | 1 |
| 5 | $S=2\sqrt{4-\sqrt5}$ | 8 |
| 10 | $\sqrt{34-14\sqrt5}<r<2$ | 10 |
| 10 | $r\ge2$ | 1 |

[FiniteCutUpper](../../TDCSG/Walls/FiniteCutUpper.lean)
`certified_of_superRadius_lt` uses strict transport between interior
endpoints. At the price itself this forces an exterior or rim endpoint,
whose strict orbit is a singleton. At $S$ the eight necklace sites
are the extra exceptions. The one-letter left exit in `necklace_exit`
requires all eight because the target has infinite strict orbit.
This proves `certified_five_iff`.

[FiniteCutTen](../../TDCSG/Walls/FiniteCutTen.lean) proves
`certified_ten_iff`. Above the overlap threshold, two infinite strict
orbits would reach the overlap at a common smaller radius still above
threshold. The [tenfold frame theorem](../../TDCSG/Supercritical/GoldenFrame.lean)
would then join the pair more cheaply. A finite strict orbit lies on
one rotation polygon. At $r<2$ the contact $1-r$ sweeps that whole
polygon about $-1$ and can first turn about $1$ at equality. Its
infinite closed orbit contains a target with infinite strict orbit,
forcing the full budget. The lower bound `order_le_of_certified`
works at all admissible orders from the overlap threshold up to two,
excluding two. At two the only finite strict orbits at order ten
are singletons, including both centres.

At the tenfold overlap threshold itself `word_ten` still gives an
optimal word. The [axial pair](walls-cut-descent-ten.md) forces
at least 52 sites. A uniform upper bound at that endpoint remains
open.

## A test for two infinite components

Write `Exact n` for equality $B=d$ on every pair joined by an
unrestricted word. [FiniteCutRational](../../TDCSG/Walls/FiniteCutRational.lean)
and [FiniteCutZero](../../TDCSG/Walls/FiniteCutZero.lean) give two
equivalent tests.

* For any order admitting an infinite orbit, `exact_iff_rational`
  only needs pairs $z,g(z)$ with a word $g$, $z\in\mathbb Q+i\mathbb Q$
  and $n(z+1)/2$ not an algebraic integer. A collision of distinct
  [affine frames](../../TDCSG/CriticalRadius/FrameCollision.lean)
  would violate that last condition. Thus the endpoint price equals
  the continuation radius of the whole motion at such a seed.
  A strict excess of this radius over both thresholds persists on a
  ball by continuity. One interval of separation works throughout the
  ball off the possible collisions. A small rational shift supplies
  an eligible seed. The test is countable and does not imply a
  terminating decision procedure.
* At order five `exact_five_iff` says that every infinite $O_r(x)$
  must satisfy $0\in\overline{O_{<s}(x)}$ for **every** $s>r$.
  For sufficiency, move both endpoints within $\delta$ of zero where
  $3\delta<s-R$. The conjugated motion takes zero within $2\delta$
  of zero. The [single-seed result](../../TDCSG/Physics/SingleSeed.lean)
  realizes that motion with margin for replay at the displaced seed.
  For necessity, large-radius density supplies unrestricted targets
  arbitrarily near zero. Their thresholds are at most $R$ plus their
  norm. Exactness forces the nearby targets into the strict orbit
  at $s$.

The [fivefold crossing theorem](walls-cut-descent.md) proves the
condition. At any $r>R$ the original infinite orbit approaches
zero. At $r=R$ apply this result between $R$ and $s$ to get the
required strict approximation. For every $t>R$ the certificate
sizes are uniformly bounded over all finite prices at least $t$.
At $R$ the supremum is still exact, even for a pair where neither
direction has a finite certificate at that price.

## Replay

Import [TDCSG.Walls.FiniteCut](../../TDCSG/Walls/FiniteCut.lean).
All named results above are Lean theorems in `TDCSG.Walls.FiniteCut`.
The [downstream checks](../../scripts/walls/FiniteCut.lean) include both
sides of the tenfold jump, the 39-site obstruction, the critical
budget divergence and the equivalence of the fivefold tests.

```sh
lake build TDCSG.Walls.FiniteCut
lake env lean scripts/walls/FiniteCut.lean
```
