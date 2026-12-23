# Protecting every prefix of a fivefold placement

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $R=\sqrt{3+\varphi}$ with $\varphi=(1+\sqrt5)/2$. Give both
closed disks radius $r>R$ and order five, with centers $-1,1$ as in
[Hearn et al.](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf).
Fix a central crop $B=B(0,\rho)$ with $\rho>0$. Every infinite orbit
$O$ and every nowhere dense forbidden set $D$ admit the following
placements.

1. At each width $m>0$ one anchor $a\in (O\cap B)\setminus D$
   supplies a bank of $4m$ distinct sites in $B$. Each site has a
   signed word from $a$ whose **every prefix** misses $\overline D$.
   This includes both ends. Intermediate positions may leave $B$.
   Grouping the links and choosing the initial bits can wait until
   after the placement. Each choice has its exact stable menu of
   affine cuts. At $m=2k$, $k\ge2$, the bank supports logical dimension
   $k$ with recovery after any one disclosed register erasure.
   [The width and site counts are minimal.](capacity-synthesis.md)
2. For $k\ge2$ a placement with the same prefix protection and width
   $2k$ exists at every affine clearance
   $0<\epsilon<\min(\rho,r-R)\sin(\pi/(4k))$.
   If $\rho\le r-R$ this is the exact positive range even allowing
   arbitrary width. The clearance statement concerns the cuts used
   by the encoder. It may use different sites from the bank in item 1.

[Lean proofs](../../TDCSG/Walls/PrefixSafe.lean) in `TDCSG.ThinWall`
give `bank_words`, `bank_any`, `clearance_words`, `clearance` and
`clearance_iff`. [Safety and components](../../TDCSG/Walls/ThinWallBasic.lean)
use the physical disk permutations. A word reaching the anchor from
the original orbit seed need not be safe. Even the seed may be deleted.

## One finite set of words

Choose $R<s<r$. For any finite tuple in the zero orbit at $s$,
`protect` transfers every property holding on a neighborhood of
the tuple. The [active word characterization](../../TDCSG/Continuation/Attainment.lean)
supplies a word for each site with all its letter tests satisfied
at radius $s$. Each [word cost](../../TDCSG/Continuation/Cost.lean)
is the maximum distance to the required center before a letter, or
zero for the empty word. It is 1-Lipschitz in the starting point.
Choose $s<t<r$. On a sufficiently small ball $A\subseteq B$ about
zero all costs are at most $t$. Each prefix acts there by its
unrestricted affine isometry. Shrink $A$ so the tuple retains the
property. The words, $A$ and the activation margin $r-t$ are now
fixed independently of $D$ and $O$.

For each prefix isometry $g$ remove $g^{-1}(\overline D)$ from
$A\cap B(0,r-R)$, including the identity test. Each removed set is
closed and nowhere dense. The finite union leaves a nonempty open
set $U$. By the [central closure theorem](../../TDCSG/Walls/OrbitMeterBase.lean),
$\overline B(0,r-R)\subseteq\overline O$ for every infinite orbit.
Thus the **same** $U$ meets them all. This is the conclusion
`Protected`. Choose $a\in U\cap O$ as in `Protected.anchor`.
Every sufficiently small displacement of $a$ stays in $U$ and works
for the same words. Orbit membership under arbitrary displacement
is a separate requirement.

The [central crop result](../../TDCSG/Tensor/CensoredSweepOrbit.lean)
with empty censor gives a bank at $s$ because zero has infinite
orbit already at $R$. For each grouping and initial mask the
[`MovableTable` witnesses](../../TDCSG/Tensor/MovableCutSweep.lean)
hold on an open neighborhood of the relabelled sites. Pull these
neighborhoods back by relabelling and intersect the finitely many
results with the open crop condition. This supplies the property
for `protect`.

For clearance put $\alpha=\pi/(4k)$. Choose
$\epsilon/\sin\alpha<d<\min(\rho,r-R)$, then $R+d<s<r$.
The zero orbit at $s$ cropped to $B$ has the closed disk of radius
$d$ in its closure. Apply [the dense disk construction](clearance-lower.md)
with $\epsilon<\epsilon'<d\sin\alpha$. Continuity of the finitely
many projections preserves clearance $\epsilon$ and distinctness
on a neighborhood. The same encoder and cuts work there. The
[recovery condition](../../TDCSG/Tiling/DistanceRecovery.lean)
concerns erased register coordinates in the sense of
[Knill and Laflamme, Theorem 3.2](https://arxiv.org/pdf/quant-ph/9604034).
The disk words place sites. Coherent preparation and recovery remain
external. The strict upper bound follows by confinement to the closed
crop, using `FitsWith.lt`.

## When one anchor suffices

The anchor in `bank_any` may depend on width. The
[thin wall construction](../../TDCSG/Walls/ThinWall.lean) can leave
every surviving component of a chosen orbit finite, in which case
their sizes must be unbounded.

For **finite** $D$ a stronger [one-anchor result](line-safe.md)
follows in Lean for all closed sets of zero length. Here is a
separate written argument using only finiteness.
The signed orbit graph is connected and has degree at most four.
After deleting finitely many vertices only finitely many components
remain. If a vertex was removed, take a path from it to a point
in a surviving component. The next step after the last deleted
vertex lies in that component. There are only finitely many such
neighbors. Zero is an accumulation point of
$O$ by central closure. Finitely many deleted points cannot account
for this, so some component $C$ accumulates at zero.

Every turn strictly active at a limit of distinct points of $C$
carries that limit to another accumulation point of $C$. Indeed the
turn is eventually active on the approximants and their images are
distinct. Only finitely many can hit $D$. Hence the closed set of
accumulation points contains the zero orbit at every $R<s<r$.
Central closure at $s$ and passage to the limit give the full closed
disk of radius $r-R$. Choose one anchor in $C\cap B$. Its component
meets every open piece of the central disk, enough for all widths
and every clearance below the stated bound using this single anchor.
This argument gives no common word length or uniform activation
margin across widths.

## Checks and further tests

The [public checks](../../scripts/walls/PrefixSafe.lean) take $r=R+1$,
$\rho=1$ and $D=\{0\}$ in the zero orbit. They verify minimum width,
a qubit at clearance $\sin(\pi/8)/2$ and impossibility at
$\sin(\pi/8)$ for every width. At radius four an inverse left turn
followed by a forward left turn misses a singleton at both ends
and hits it midway.
All seven public results above and the four checks use only
`propext`, `Classical.choice` and `Quot.sound`.

For larger crops the guaranteed central disk gives a sufficient
bound. Test whether the rest of the orbit closure improves it.
A separate question asks which infinite censors, for instance
finitely many straight lines, still allow one anchor at all widths.
