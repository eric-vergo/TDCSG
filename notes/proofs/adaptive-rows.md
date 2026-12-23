# Nine adaptive reads from 196 installed sites

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At radius four, 392 disjoint disks of seeds can be identified by **nine
occupation bits** on any path. The tree needs **196 distinct internal
sites** across its branches. Reading a list fixed in advance requires
all 196 bits. Both optima hold for the same packets and can be attained
on the same installed sites.

## What the observer knows

In the [two-disk action](https://arxiv.org/abs/2302.12950), fix order five
and a common radius $r$ at least the fivefold necklace radius. Use it for
motion and observation. For $n\ge2$, packet $i$ is the closed complex disk

$$
\left|z+\frac{i}{n+1}\right|\le \delta,\qquad
\delta=\frac{1}{32(r+1)(n+1)^2},\qquad 0\le i<n.
$$

Every seed $z$ in these disks has infinite orbit. The observer sees
chart zero in common coordinates. A query asks whether a chosen internal
point belongs to `sample z 0 r`. The goal is the packet index. Only the
previous bits can affect the next query. There are no input-specific
translations or additional labels.

Fix the packets first. Then disclose a common erased set $E$ containing
no relatively dense subset, equivalently having arbitrarily large holes.
The observer can now install surviving sites. Every finite menu could
itself be erased if this order were reversed.

[`budget_iff`](../../TDCSG/Walls/AdaptiveRow.lean) proves that $m$ installed
sites and path length $d$ suffice exactly when
$$
n\le 2m\qquad\text{and}\qquad n\le2^d.
$$
`Tree.Uses` checks the list at every node in both subtrees. Padding by
repeated queries is allowed. `exact_costs` gives the two individual optima
and infinitude. At $n=392$ and $r=4$, $\delta=1/24711840$.

## Realizing a block with one site

Write $s=1/(2(n+1))$. The offsets at packet centers are $x_i=2is$.
For indices $l\le i<u$ clip the endpoints to $[0,n]$ and put
$a=(2l-1)s$, $b=(2u-1)s$. Aim the physical projection $2P$ of a
weight-zero label at
$$
p=1+(a+b)/2+\mathrm{i}\sqrt{r^2-((b-a)/2)^2}.
$$
The squared distance from $p-x_i$ to the right disk center, minus
$r^2$, is $(x_i-a)(x_i-b)$. This is at most $-s^2$ inside the block
and at least $s^2$ outside. The corresponding product for the other
center is $(a+2-x_i)(b+2-x_i)$, at least $s^2$.
These inequalities allow displacement by $2\delta$ in distance.
One $\delta$ covers the seed and the other covers the physical
projection. The internal sites of labels meeting that open projection
tolerance have bounded gaps, so one survives.
[`interval_test`](../../TDCSG/Walls/AdaptiveRowGeometry.lean)

## Using one list for both searches

Take $m=\lceil n/2\rceil$. Site $j$, for $0\le j<m$, reads the block
$j+1\le i<j+m+1$. Query $m-1$ first to learn whether $i\ge m$.
In the lower half, write $k=i$. Site $j$ answers yes for $j<k$.
In the upper half, write $k=i-m$. The same site answers yes for $k\le j$.
Binary search on $k$ therefore uses the same sites in opposite ways.
For $n=6$ the consecutive records are `000`, `100`, `110`, `111`,
`011` and `001`.

The depth bound follows by counting leaves. To bound the whole menu,
order the packet centers and close the list into a cycle. A fixed site
cannot alternate on four ordered offsets of span less than two, even at
rim contacts. This is the [short-line lemma](../../TDCSG/Walls/AdaptiveReadoutBasic.lean).
Each directed change occurs at most once around the cycle, including the
edge from last to first. Every one of the $n$ edges needs a change.
`card_le_of_separated` charges each edge to its site and direction.
`Budget.fixed` simulates any adaptive tree from the full installed list.

[Cicalese and Quitzau, Theorem 1](https://noah.nrw/ubbihs/download/pdf/5122892)
count boundaries for nonadaptive interval group testing. With zero errors
and at most one positive among $n-1$ objects, the empty case gives $n$
possibilities and the same fixed count. Here the upper bound needs actual
surviving sites on seed disks, and the lower bound allows arbitrary internal
addresses. The Lean proofs are independent of that theorem.

## Scope and replay

[Downstream checks](../../scripts/walls/AdaptiveRow.lean) cover the 392 packets,
powers of two at the necklace radius, an odd family, a singleton and full
erasure. Run `lake build TDCSG.Walls` and `lake env lean scripts/walls/AdaptiveRow.lean`.
The reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [diffuse code](two-disk-patterns.md) uses multiple radius sectors.
Its ten-site collision gives a comparison at the same number of letters.
No adaptive decoder for that code follows here. The present test identifies
registered seed packets. Classification up to reindexing is a separate
question. For the specified half-length blocks, the [internal radius](linear-crop.md)
grows linearly with the number of sites. Seek the least possible
radius across all installations with both optimal counts.
