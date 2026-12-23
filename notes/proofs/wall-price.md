# Quadratic length suffices for a shared fivefold wall

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## A wall for all radii

Use the two closed disks centered at $-1,1$, with both orders five.
Write $O_s(x)$ for the ordinary orbit at radius $s$ and $C_r^D(a)$ for
the endpoints of words starting at $a$ at radius $r$ whose every prefix
avoids $D$. This includes the empty prefix, so $C_r^D(a)$ is empty if
$a\in D$. The radius stays fixed throughout a word. See
[Safe and component](../../TDCSG/Walls/ThinWallBasic.lean).

**Theorem.** For any countable set of seeds $S$ and finite protected set
$F$ there is a closed nowhere dense $D\subseteq\mathbb C$ disjoint from
$F$ satisfying both
$$
 x\in S,\quad a\in\bigcup_s O_s(x)
 \quad\Longrightarrow\quad
 \left|\bigcup_r C_r^D(a)\right|<\infty
$$
and, for every $R\ge 0$,
$$
 \mathcal H^1(D\cap\overline B(0,R+1))\le 1800(R+1)^2 .
$$
The endpoint bound can depend on the anchor. The coefficient in the
length bound is absolute. The orbit and path radii in the first display
range independently over the reals.

This is [exists_common_wall](../../TDCSG/Walls/WallPrice.lean) in
the namespace `TDCSG.ThinWall.WallPrice`. The essential step beyond the
[closed countable union of lines](thin-wall.md) is to keep just the
first hits of a shrinking sequence of open barriers.

## From open bands to finite deletions

Set $\varphi=(1+\sqrt5)/2$, $\zeta=\exp(2\pi i/5)$ and
$\pi_j(z)=2\Re(\zeta^jz)$. For $0\le j,d\le4$ and
$s\in\{1,-1,\varphi-1,1-\varphi\}$ use the circle readings
$$
 f_{j,s,d}(z)=s\pi_j(z)-d\varphi\pmod1 .
$$
Choose $c\in\mathbb R/\mathbb Z$ outside all readings on $F$. Some ball
of radius $\delta>0$ about $c$ still misses them. For
$0<\epsilon\le\delta$ forbid the points with at least one reading at
distance less than $\epsilon$ from $c$.

This open barrier gives a finite set of safe endpoints over all radii
from any chosen anchor. Indeed, in each projected coordinate the
[rotating lift](../../TDCSG/Walls/ThinWallLift.lean) records
$t+u+v\varphi$ with $u,v$ integral and jumps of at most four in each
coefficient. Multiplication of the displacement by $\varphi-1$ gives
$(v-u)+u\varphi$. Thus the four multipliers test the four signed
coefficients $v,-v,u,-u$. For each multiplier $s$, irrationality gives
arbitrarily large $N$ with $st+N\varphi$ within $\epsilon$ of $c$ modulo
one. The five values of $d$ then exclude the consecutive levels
$N,\ldots,N+4$ of the selected signed coefficient. Taking these levels
above the initial values confines each coordinate to a finite box.
The lift uses two independent projections and five possible frames.

For an anchor $a$, keep $a$ itself if forbidden. Also keep every
forbidden neighbor of a safe endpoint, allowing all radii. This is
finite since a letter either stays put or acts by its fixed global
rotation. Any path that enters the open barrier has a first forbidden
prefix and hence encounters one of the retained points. Consequently
any larger deletion set still gives only finitely many endpoints at
$a$. See `finite_first_hits` and `near_lines` in
[WallPriceBands](../../TDCSG/Walls/WallPriceBands.lean).

## Closure and length

The union of all $O_s(x)$ for $x\in S$ is countable because deleting
idle letters leaves a word in a fixed finite alphabet of global
rotations. Enumerate these anchors, adding zero so the enumeration
also works for empty $S$. For anchor $a_n$ take the finite deletions
$P_n$ above at width $\min(\delta,1/(n+1))$. Use the wall
$$
 D=\bigcup_{j,s,d}f_{j,s,d}^{-1}(c)\ \cup\ \bigcup_n P_n .
$$
Off the lines, all 100 continuous readings stay uniformly away from
$c$ in a neighborhood of the given point. Only finitely many $P_n$ can
meet that neighborhood. Hence $D$ is closed. It is meagre as a countable
union of lines and points, so it has empty interior by the Baire theorem.
See `exists_wall_at_anchors` in [WallPrice](../../TDCSG/Walls/WallPrice.lean).

Put $L=R+1\ge1$. Within the closed ball of radius $L$ each line family
has equations $s\pi_j(z)=b+n$ where $0\le b<1$ represents $c+d\varphi$
and $n$ is an integer. Since $|s|\le1$, we have $|n|\le2L+1\le3L$.
Using the integer interval from $-\lceil3L\rceil$ to $\lceil3L\rceil$
gives at most $9L$ choices. Each chord lies in an isometric image of
$[-L,L]$ and has length at most $2L$. Subadditivity gives
$100\cdot9L\cdot2L$, and the countably many extra sites have zero
length. See `length_le` in [WallPriceLength](../../TDCSG/Walls/WallPriceLength.lean).

For fixed $R\ge0$, [exists_compact_wall](../../TDCSG/Walls/WallPriceCompact.lean)
gives a compact wall of total length at most $1800(R+1)^2$ by intersecting
$D$ with that ball. The union of endpoints over **all** path radii
$r\le R$ remains finite at each anchor, including anchors originally
reached above $R$. When $a$ belongs to either disk, every prefix stays
in the disk union and sees exactly the same wall. Outside both disks a
word can contribute only $a$.

## Checks and limits

The [public probes](../../scripts/walls/WallPrice.lean) use only `import TDCSG`.
At $R=4$, `compact_four` protects both centers and zero and gives total
length at most $45000$ for any sequence of seeds. In `varying_anchor`
the protected origin has a finite cutoff on bank width over all radii,
yet each radius above onset admits every width from suitable fresh
anchors in that orbit. In `missed_orbit` every nowhere dense wall leaves
some infinite orbit intact above onset. Thus the family must be chosen
before the wall for this guarantee.

The coefficient $1800$ is an upper bound. A next test is to replace
the full line families by the closure of the selected first hits and
determine how much of each chord must remain.
