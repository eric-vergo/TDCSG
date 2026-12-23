# How many shortest routes realize all spin lifts?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Ten routes are necessary on nine sites.** For a square and a hexagon
sharing zero, exchanging two disjoint pairs on the square costs eleven
signed blocks. Every one of the 256 spin lifts attains that minimum.
Individual turns have a separate positional minimum of twelve.

**The number of routes is unbounded.** For every even $m\ge2$ the
construction below uses $4m+1$ sites and has exact block minimum
$6m-1$ and exact route minimum $\binom{2m+1}{m}$.

The [Lean library](../../TDCSG/Physics/RouteSpectrum.lean) proves the
nine-site result end to end, the general coverage criteria and several
lemmas used in the unbounded construction. Both bounds for arbitrary
$m$ have **written proofs** below. The general regular polygon placement,
reflection argument and word construction still require formal assembly.

## What counts as a route

A block is an arbitrary signed power of one disk. Two words follow
the same route when they differ only by full revolutions in the same
blocks. Count a route once, regardless of how many spin lifts it
supplies. Compare signs at the inputs, on entire spin fibres. On a
strict hinge the two active cycles share exactly one site, called the
joint. [The lift classification](physics-hinge-frames.md) gives every
mask if an order is odd, and precisely the even masks otherwise.
[Minimum](../../TDCSG/Physics/RouteSpectrumMasks.lean) minimizes over all
families of shortest signed words covering those masks.

## Affine tests and odd cycles

Write $V$ for the eligible binary masks. For an affine family
$\ell_j(x)=b_j$ on $V$, a finite menu $A$ covers $V$ iff some $T\subseteq A$
satisfies

$$\sum_{j\in T}\ell_j=0,\qquad \sum_{j\in T}(b_j+1)=1.$$

An uncovered input solves every complementary equation. If their
right side lies outside the linear map's image, a functional vanishing
on that image detects the right side. Its support is the desired $T$.
Consequently the minimum is the smallest certificate size. This includes
the case of two parallel tests with different offsets.
See [cover_iff and cover_all_iff](../../TDCSG/Physics/RouteSpectrumBasic.lean).

For a disk word, pull each closed disk test back through the suffix
acting first. A compatible coloring $c$ sums to zero on every resulting
active set. If the route representative differs from the common
reference by mask $t_j$, the route requires

$$\langle c,x\rangle=\langle c,t_j\rangle
\quad\text{for every compatible }c.$$

[accepts_iff and covers_iff](../../TDCSG/Physics/RouteSpectrumMasks.lean)
prove this on the physical fibres and give an exact test at any
codimension. For **every** selection of one compatible coloring per
route, the selected equations must have a covering certificate.
Indeed, an uncovered input witnesses one failed equation per route.
The linear functionals are restricted to $V$, so total parity is
already accounted for. Minimizing the size of the menu satisfying
this test gives the route count.

When each test is equality of two distinct bits, the minimum equals
the shortest odd cycle length in the graph of tested pairs. A bipartite
graph leaves a proper two-coloring uncovered. The two even orders
case needs no spare bit. There are an odd number of sites, so a
global complement changes parity without changing any equality.
See [odd_girth_iff](../../TDCSG/Physics/RouteSpectrumGraph.lean) and
[equality_price and cycle_iff](../../TDCSG/Physics/RouteSpectrumEquality.lean).
All edges of an odd cycle are necessary. This explains the
[three-route example](physics-lift-span.md). The large physical
examples below use several equalities per route.

## A square and a hexagon

Take radius $3/2$ and cycles $A=(0\ 1\ 2\ 3)$ and
$B=(0\ 4\ 5\ 6\ 7\ 8)$. The target is $(0\ 1)(2\ 3)$.
[Hinge.register and eval_position](../../TDCSG/Physics/RouteSpectrumHinge.lean)
verify the complex sites and disk action at signed powers. For
$1\le h<k\le5$, use the following word in multiplication order,
acting from the right.

$$B^k A^{-2} B^{h-k} A B^{-h} A^2 B^k A^{-1} B^{h-k} A^{-2} B^{-h}.$$

All ten words agree on the spin fibres. The signs on the three
nonjoint hexagon inputs outside $\{h+3,k+3\}$ must agree. This
condition and total even parity suffice. Each family therefore
contains 64 masks. Among five bits, three always agree. Conversely,
flipping just the selected pair forces that particular complementary
triple. The same lower bound holds even allowing every other shortest
word, since each leaves some fixed triple tied throughout its edits.

* [test_split](../../TDCSG/Physics/RouteSpectrumSearch.lean) joins
  normalized prefixes of up to five blocks and suffixes of up to six.
  The key only has to agree for equal positional rows. The kernel
  checks the required condition on every matching pair.
* [eleven and triple](../../TDCSG/Physics/RouteSpectrumPaths.lean)
  transfer to arbitrary signed words by minimality and reduction of
  exponents. [route_eq and tied_of_shortest](../../TDCSG/Physics/RouteSpectrumFamilies.lean)
  check the physical spin actions. [route_iff, exclusive, optimal and ten](../../TDCSG/Physics/RouteSpectrumTen.lean)
  give the sharp count.
* [twelve and spelling_optimal](../../TDCSG/Physics/RouteSpectrumTurns.lean)
  count individual turns $A^{\pm1},B^{\pm1}$. Each is odd as a permutation,
  so eleven cannot suffice. The product
  $BA^2B^{-1}ABA^{-1}B^{-1}A^{-1}BA^{-1}B^{-1}$ uses twelve turns.
  No claim about all spin lifts at twelve turns is needed.

## Unbounded family — written lower bound

Put $N=2m$, $M=2m+2$ for even $m\ge2$. On the two unit circles
centered at $-1,1$ put sites

$$A_i=-1+e^{-2\pi\mathrm i i/N},\qquad
B_j=1-e^{-2\pi\mathrm i j/M}.$$

The labels are residues and $A_0=B_0=0$. The circles have no other
intersection. All sites are at distance one from their own center.
For a nonjoint site at angle $\theta$ relative to the joint its squared
distance to the other center is $5-4\cos\theta$. Choose the common
radius strictly between $1$ and $\sqrt{5-4\cos(2\pi/M)}$. This gives
a strict register of actual disks at every size, with the prescribed
positive cycles. Fix every nonjoint right input and send left label
$i$ to $1-i$ modulo $N$. This reflection has $m$ disjoint swaps.

Suppose a word takes at most $6m-1$ blocks. Merge neighboring powers
of one center and drop full turns for the positional lower bound.
There are now at most $3m$ right blocks. Write $\alpha,\beta$ for
total left and right exponents. Mark the input label at the joint
**after** every right block. A right input never marked stays on the
right and sees displacement $\beta$. In the left frame moving by the
accumulated left exponent, only the slot at the joint changes at a
right block. Its new label is marked, so an unmarked label ending on
the left must occupy its original moving slot. These are
[card_arrivals, unmarked_action and unmarked_slot](../../TDCSG/Physics/RouteSpectrumSlots.lean).

If $\beta\ne0\pmod M$, all $2m+1$ nonjoint right inputs are marked.
At most two left inputs solve $i+\alpha=1-i\pmod N$, so at least
$2m-2$ left inputs are also marked. This gives $4m-1>3m$ marks,
impossible. Thus $\beta=0\pmod M$. Both cycles have even length,
and the target permutation is even. Consequently $\alpha$ is even.
In the rotating left frame the residual map $i\mapsto1-\alpha-i$
has no fixed points and is again $m$ disjoint swaps.

Each swap costs at least three right blocks. Each slot must change,
and the first change to either slot of a pair cannot put the correct
label there, since that label is still in its partner slot.
[three_per_swap](../../TDCSG/Physics/RouteSpectrumSlots.lean) proves
this on arbitrary hinge words by scoring each pair once for leaving
its initial state and once per correct final occupant. Each right
block can increase the sum by at most one. Therefore $3m$ right
blocks are necessary, separated by at least $3m-1$ left blocks.

At equality every left input is marked, leaving at most $m$ distinct
marked nonjoint right inputs. Every other right input sees the same
power $B^\beta$, hence the same full-turn sign. Edits preserve every
intermediate position and thus preserve this set of tied inputs.
The reference in the construction below acts identically on all
nonjoint right fibres. Relative to it, a mask with exactly $m$ of
these $2m+1$ right signs flipped and no other flips is eligible
because $m$ is even. The tied set has at least $m+1$ members and
must avoid every flipped site. Its complement on the right must
therefore be exactly the selected $m$ sites. Each route can realize
at most one such witness.

## Unbounded family — written construction

Choose any $m$ nonjoint right inputs, grouped into pairs $h,k$.
List the even left residues once each, beginning at $0$ and ending
at $2$. Group them into successive pairs $a,b$. Write $x'=3-x$
using integer representatives. This pairs the even slots with all
the odd ones. For each group use the six columns below in
**chronological** order. The last two rows name input labels,
with $H=B_h$ and $K=B_k$.

| | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| Left slot at joint | $a$ | $b$ | $a'$ | $b'$ | $a$ | $b$ |
| Right exponent | $-h$ | $h-k$ | $k$ | $-h$ | $h-k$ | $k$ |
| Label leaving left slot | $a$ | $b$ | $a'$ | $b'$ | $H$ | $K$ |
| Label entering left slot | $H$ | $K$ | $a$ | $b$ | $a'$ | $b'$ |

Between any consecutive columns, including across groups, rotate
the left disk by the previous slot minus the next. These exponents
are nonzero modulo $N$. The first slot is already at zero. To verify
the table, in the frame moving with the right disk the joint runs
through slots $0,h,k,0,h,k,0$. Each right block deposits the departing
label in the old right slot and takes the new slot's occupant. The
intervening left block changes only the occupant at the current joint
on that right circle. This gives the two exchanges $(a\ a')(b\ b')$
in the left frame, restores the right inputs and returns the right
frame to zero. The final left shift is $-2$, so the actual left
output is $3-i-2=1-i$. There are $3m$ right and $3m-1$ left blocks.

**Spin reference.** During any excursion into the other disk, a
label returns through the same moving slot of that disk. The signed
exponents there sum to zero as integers, since the slot representatives
in the table telescope exactly. Inactive powers do nothing. Thus the
excursion acts identically on the full fibre. In particular $H,K$
return from the same left slots $a,b$ and undergo zero net right
rotation. All untouched right labels also see right sum zero.
For left labels the remaining left powers depend only on the fixed
left list. Hence all choices of right inputs have the same reference
lift, fixing every nonjoint right fibre.

**Independent sign choices.** Consecutive blocks from different
centers have pulled-back active sets covering the register and
meeting at exactly the input passing through the joint. Editing
both by full revolutions flips every input except that one. Every
left label has such an internal passage. The initial joint label
returns at column three, and every other departing left label reaches
the joint after a left block. Each selected right label passes through
at column one or two. Let $D$ be the remaining $m+1$ right labels.
For any even mask avoiding $D$, multiply the double edits for its
members. For an even mask containing $D$, do so for its complement,
which has odd size. Both constructions give the requested mask.
This is [switches_suffice](../../TDCSG/Physics/RouteSpectrum.lean),
using the physical [full-turn span](physics-lift-span.md).

A majority of the $2m+1$ right signs has size at least $m+1$, so
one of these routes fits every even mask. This attains the lower
bound. [majority, uniform_unique and binomial_minimum](../../TDCSG/Physics/RouteSpectrumMajority.lean)
formalize this counting argument conditional on the local route
properties. The binomial count is unbounded by `majority_unbounded`.

## Checks

The [script](../../scripts/physics/RouteSpectrum.lean) tests a missing
pentagon edge, the even hexagon, parallel affine tests, the two-square
triangle and the physical nine-site certificates. Its separate
executable check verifies all 10, 126 and 1,716 selected subsets
at $m=2,4,6$, respectively, including positions, signed exponent
totals, joint passages and block counts. These computations test
the construction. They do not exhaust shortest words at 17 or 25 sites.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.RouteSpectrum
lake env lean scripts/physics/RouteSpectrum.lean
```

The next test is to assemble the general placement and six-step
construction in Lean, then count how many of the lifts survive at
the distinct minimum for individual turns.
