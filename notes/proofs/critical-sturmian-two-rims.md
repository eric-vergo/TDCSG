# Two consecutive contacts at a placement minimum

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Lean result.** The [two-contact bound](critical-sturmian-strict.md)
is sharp. Take any spellings of the global translations $ah$ and
$(a-1)h$ with $h\ne0$ and irrational $0<a<1$. For any real $B$ there
are new spellings of the same maps with [least placement radius](critical-sturmian-placement.md)
$R>B$. At a minimizing base, starting at phase $1-a$ forces a rim
test in exactly the selected words of indices zero and one. This
counts words, even if several letters within a word touch the rim.
The minimum is algebraic and works for every phase.

## Why one excursion cost suffices

Use the lower mechanical coding of [Akiyama, §1](https://arxiv.org/pdf/2103.13619).
In execution order let $T$ be the true word followed by the inverse
false word. It translates by $-h$. Follow $k$ copies of $T$, then
retrace the whole path. Append this loop to the true word and prepend
it to the false word.

Write $A(c)$ for the old four-endpoint cost at base $c$, and $D_k(c)$
for the cost of just the outward path from $c$. The reversal costs
exactly the same. [Seam.selectedCost_pair](../../TDCSG/CriticalRadius/SturmianTwoRims.lean)
gives the exact new cost
$$
\max\{A(c),D_k(c)\}.
$$
Indeed, from $c+h$ the first step uses the true word at $c+h$ and
retraces the false word from $c+ah$ to $c$. Both tests are covered
by $A(c)$. The remaining steps form a prefix of the excursion from
$c$. Convexity of the feasible set for a fixed word extends the
bound to the entire segment from $c$ to $c+h$. This covers the other
loop starts at offsets $ah$ and $(1-a)h$. At the wrap both loops
start at $c$ itself, giving the reverse inequality.

For $k+1$ copies, the first letter of $T$ is tested at both $c$ and
$c-kh$. Thus $2D_{k+1}(c)\ge k\lVert h\rVert$ by `Seam.path_lower`.
Choose $k$ with $k\lVert h\rVert>2\max\{B,A(0)\}$. At a minimizing
base $c$, if $D_{k+1}(c)<R$ then continuity would make $c$ a local
minimum of $A$. By `convexOn_selectedCost` it would be global,
contradicting $A(0)<R$. So the loops reach $R$. The first two phases
are $1-a$ and zero, and `Tracks.contacts` excludes any further
contacts. See `Seam.two_rims` and `unbounded_two_rims`.

## Signed blocks

[unbounded_mixed_two_rims](../../TDCSG/CriticalRadius/SturmianTwoRimsMixed.lean)
works for any two nonzero orders. Expand each signed block at the
common order, retaining the test even at exponent zero. Expansion
commutes with inversion at the level of global maps and all closed
tests, and reverses concatenation because signed blocks act rightmost
first. The loop with its reversal contributes zero to each literal
exponent sum. Thus the two original totals for each word are preserved.

The [checks](../../scripts/critical-radius/SturmianTwoRims.lean) use the golden slope.
At five the same words at the minimum also admit a strict track at
phase $a$. At orders three and five both totals stay zero, and no
smaller radius works uniformly from index two onwards.

```sh
lake build TDCSG.CriticalRadius.SturmianTwoRimsMixed TDCSG.Supercritical.Thresholds
lake env lean scripts/critical-radius/SturmianTwoRims.lean
lake env lean scripts/critical-radius/PlacementSeed.lean
```

## A second radius for the very same point

[PlacementSeedChecks.same_seed](../../scripts/critical-radius/PlacementSeed.lean)
gives a fivefold example above any prescribed bound. Even though
the two chosen words require radius $R$ at every phase, the initial
point $z_0$ on the two-contact track already has an infinite orbit
at a smaller radius. The outward excursion starts with a disk test
that holds at both $c$ and $c+h$. As $z_0=c+(1-a)h$ lies strictly
between them, it lies strictly inside that disk. Choose $R$ above
the radius where the entire union has infinite orbits. Shrink the
disks while keeping $z_0$ and staying above that threshold.

At orders two and five, `PlacementSeedChecks.nonzero_turns` keeps
both signed left totals equal to two. A full left turn fixes the
plane but contributes to the total. Thus a search constrained by
signed totals must remember more than the successive affine maps.

**Open.** The excursion explicitly backtracks. Can two contacts occur
for shortest spellings of prescribed translations? The construction
does not determine the infimum over spellings, first visits or the
first infinite-orbit radius.
