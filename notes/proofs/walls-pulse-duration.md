# How long must one watch a noisy disk flag?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Abstract.** At each tick read the right disk and turn clockwise about the
left centre. Suppose the unknown left order belongs to $[3,K]$, $K\ge6$,
and the clean binary record is nonconstant. We determine the sharp duration
for order recovery with $t$ arbitrary bit substitutions at any fixed
overlapping radius other than two. At two, on strict circles, the duration
is asymptotic to $\max(2K\sqrt t,8t)$ as $t\to\infty$, uniformly for $K\ge8$.
We also give exact integer formulas for fixed $t$ and sufficiently large $K$,
and for $t\ge K^2$. An adjacent pair of orders controls the first regime.
The small orders four and eight control the last.

[Lean entry point](../../TDCSG/Walls/PulseDuration.lean) ·
[Exhaustive calculation](../../scripts/walls/PulseDuration.lean) ·
[Arithmetic readout](physics-pulse.md) · [Physical aperture](walls-marked-mean.md)

## 1. Measurement and prior bounds

Take the centres at $-1,1$ and common radius $R>1$. Use a noncentral
start strictly in the left disk and avoid both rims. A clean word is a
cyclic interval of ones, repeated with period $n$. Its rise fixes a
unique residue, so its least period is $n$. The right order is irrelevant.
At $R\ne2$ one can place a singleton or, above two, its complement.
At $R=2$ the inside widths are exactly
$$
 \lfloor n/3\rfloor\le w\le\lceil n/2\rceil .
$$
Indeed a left circle of radius $\rho\in(0,2)$ cuts an open arc of
$n\arccos(\rho/4)/\pi\in(n/3,n/2)$ site spacings. Centring it on a
run of $w$ sites works whenever its length differs from $w$ by less
than one. Shifting the seed realizes every phase. See the aperture
proof linked above. This model permits varying $\rho$ with the
hypothesis and does not require uniform clearance as $K$ grows.

Let $d_K(L)$ be the minimum Hamming distance between length-$L$
observations from **different** allowed periods. Write $H=2t$.
Recovery is possible exactly when $d_K(L)>H$. Indeed two words at
distance at most $H$ share a received word within $t$ of each, by
splitting the discrepancies. Conversely, search the finite set of
periods, widths and phases for a candidate within $t$ of the input.
All fitting candidates have the same period when the inequality holds.
That period suffices to generate the multiplication table in the
one-flag construction. The time reference for its delays is external.

[Fine and Wilf](https://doi.org/10.1090/S0002-9939-1965-0174934-9)
give the classical clean agreement threshold $n+m-\gcd(n,m)$.
[Amir, Boneh, Itzhaki and Kondratovsky, Theorem 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol173-esa2020/LIPIcs.ESA.2020.5/LIPIcs.ESA.2020.5.pdf#page=5)
give uniqueness with $2t+1$ full copies for general primitive words
and positive $t$. Hence $(2t+1)K$ is available without the interval
assumption. Here we examine the odd cutoff, the width restriction and
the difference between identifying a period and reconstructing a word.

## 2. Unrestricted widths (Lean)

**Theorem 1.** With any nonempty proper cyclic interval, the minimum
length is
$$
 L_*=\begin{cases}
 2K-2 & t=0,\\
 (2t+1)\,2\lfloor K/2\rfloor & t\ge1 .
 \end{cases}
$$
The very same minimum holds at each fixed $R>1$ other than two.

**Proof.** Compare periods $n<m$. Use both directed edge indicators on
the $L-1$ internal transitions. Their total Hamming distance is at most
twice the raw distance. Each edge counts a unit signed change, so an
opposite transition costs two, and a changed bit contributes to at most
two transitions. If $un\le L$, at least $2u-1$ short edges are visible
since just the terminal transition can be lost. If $L\le bm$, each
long edge type occurs at most $b$ times. Thus
$(q+b)n\le L\le bm$ guarantees at least $q$ raw discrepancies.

If $n\nmid m$, send each coincidence of one edge type to the next
long edge of that type. Its image is never a coincidence. There may
be one overflow, giving $2C\le B+1$ for $C$ coincidences among $B$
long edges. If $L-1\ge2m$ and $n\nmid 2m$, send that last coincidence
back one long period instead. It cannot collide with any other image,
giving $2C\le B$. Summing over both types, a raw distance of $q$
is guaranteed by $(q+1)n\le L$ with overflow, or $qn\le L$ without.

For clean data use $q=1$ and allow overflow. In the dividing case
use $b=2$ on $2m-2$ bits, since $3n\le2m-2$. For positive errors
put $q=2t+1\ge3$ and $D=2\lfloor K/2\rfloor$. If $n\mid m$,
$2n\le\min(m,D)$, so use $b=q$ on $q\min(m,D)$ bits.
Otherwise $n\le D$ and $qD-1\ge2m$. The only remaining overflow
case has $n\mid 2m$, whence $3n\le2m\le2(D+1)$. For $D\ge8$
this implies $4n\le3D$, also true at $D=6$ by integrality.
Thus $(q+1)n\le qD$.

For necessity, at periods $K-1,K$ mark just tick $K-2$ modulo
each period. The first $2K-3$ bits match. For positive errors mark
tick $D/2-1$ in periods $D/2,D$. The sole discrepancy class is
$D-1\bmod D$, occurring $2t$ times on $qD-1$ bits. Complementing
both records preserves the distances. The placements in §1 realize
these examples. $\square$

**Whole word.** For $t\ge1$ and unrestricted widths, the exact
length for the complete phased record is $(2t+1)K$. Once the
period is known, majority in each residue works. At period $K$
two nested widths differing by one give the converse, placing the
extra site last. At two, widths $\lfloor K/3\rfloor$ and
$\lfloor K/3\rfloor+1$ still give this obstruction, so the very
same whole-word formula holds. With a known width and period, two
successive phases differ at two sites per cycle, yielding order
$tK$ again. With $t=0$ the period threshold itself already supplies
a complete period for $K\ge6$ (at two use the identical one-pulse
interval of common width $\lfloor K/2\rfloor$ starting at tick one
in periods $K-1,K$ for the first $K$ ticks).

## 3. Radius two, a shift estimate (Lean and written)

From here on write $D_K(L)$ for the restricted minimum distance
and $T_K(t)$ for the least $L$ such that $D_K(L)>2t$.
For short word $x$, long word $y$ of width $w$, and $p=jn<L$,
$$
 d(x,y)\ \ge\ \left\lfloor\frac{L-p}{m}\right\rfloor
 \min(\|p\|_m,w,m-w),
 \qquad \|p\|_m=\min(p\bmod m,(-p)\bmod m).
 \tag{1}
$$
Here and below $d$ uses the observed prefix. The short word
agrees with its shift. In each complete long period the shifted
long word loses and gains exactly the minimum shown, by intersecting
the cyclic interval with its translate. Each bit discrepancy can
account for at most two shifted ones. Lean proves the lower bound
directly by exhibiting disjoint intervals of lost and gained sites.

For an explicit bound, let $2bK\le L$ with $b\ge1$ and take
$d_0=\min(b,\lceil m/5\rceil)$. Both runs are at least $d_0$ and
$3d_0\le m$ for $m\ge4$. Use the first multiple of $\min(n,m-n)$
reaching $d_0$. Its multiplier $j\le d_0$ has
$\|jn\|_m\ge d_0$. Thus $d(x,y)\ge\lfloor bK/m\rfloor d_0$,
giving $10D_K(L)\ge b\min(b,K)$.
For an upper example, align equal widths at orders $K-1,K$
near the middle of the observation. The two ends of interval
number $i$ each drift by $|i|$ ticks. Summing gives
$D_K(L)=O((1+L/K)^2)$, and trivially $D_K(L)\le L$.
Together with clean ambiguity on $K$ ticks this proves
$T_K(t)=\Theta(K\sqrt{t+1}+t)$ for $K\ge6$.

## 4. Exact integer endpoints for fixed error (written)

**Theorem 2.** Put $S(j)=\lfloor j^2/4\rfloor$, choose the largest
$q$ with $2S(q)\le H$, and put $N=K-1$, $G(N)=\lceil2N/3\rceil$,
$B=S(q)+S(q+1)$. For $K\ge 24(H+1)^2$ the longest ambiguous length is
$$
 T_K(t)-1=
 \begin{cases}
 qN+G(N)+H-2S(q)-[q\ {\rm odd},\ 3\mid K] & H<B,\\
 (q+1)N+H-B & H\ge B .
 \end{cases}
 \tag{2}
$$
The size condition is convenient and loose. The bracket costs one
tick precisely when both conditions hold.

**Proof.** The right sides exceed $3K/2$ in this range.
First consider an ambiguous pair on at least $3K/2$ ticks. We may
assume $m>12(H+1)$, since otherwise Theorem 1 with cutoff at least
six already separates the two records. If $n\le5(H+1)$, take the
first multiple $p$ of $n$ reaching $H+1$. Then $p\le6(H+1)$,
$L-p\ge m$, and (1) gives at least $H+1$ discrepancies.
Hence every run of either word has length greater than $H$.

Trim initial and final mismatches to obtain a core whose first and
last bits agree across records. Index an edge by its first new bit.
Between two consecutive agreeing ticks enclosing $\ell>0$ mismatches,
each word has at most one edge, since the first and last possible
edges differ by $\ell\le H$. Exactly one word changes on entry into
disagreement, the other changes on exit. This pairs edges of like
type in order, at cost the absolute displacement. Adjacent agreeing
ticks contribute either no edge or a pair of cost zero. In particular
the **exact** mismatch count on the core is the sum of these costs.

For $j$ pairs of one type the signed displacements form an arithmetic
progression of step $m-n$. Minimization at a median gives cost at
least $(m-n)S(j)$. The numbers of rises and falls differ by at most
one. If both counts are $j$, the core spans at most $jn+G(n)$
ticks. Indeed the last short edge at or before the initial tick and
the first beyond the terminal tick are at most this far apart.
For counts $j+1,j$ in either order the bound is $(j+1)n$.
Thus in the first branch the maximal counts are $q,q$, and in the
second they are $q+1,q$ up to exchange. Smaller counts lose at least
$\min(G(N),N-G(N))$ from the respective maximal span, more than
the entire endpoint budget. Each trimmed tick costs one.

Only the bracket remains. In the first branch, attaining the full
span $qN+G(N)$ requires $n=N$, $m=K$ and a maximal zero run in
the short word. Its width is $\lfloor N/3\rfloor$. When $3\mid K$
the long width is at least one larger. The $q$ interior rises each
precede a paired fall in the same cycle. Fall displacements therefore
exceed rise displacements by the difference in widths. For odd $q$
the minimizing median is unique, so the two costs cannot both equal
$S(q)$. Losing one tick of span or one unit of budget is unavoidable.

Here are simultaneous attaining placements. Let $n=N$, $m=K$,
$c=\lfloor q/2\rfloor$. Use short width $u$, long width $v$.
Place short rises at $(i+1)N-u$ for $i\in\mathbb Z$, long rises
$i-c$ ticks later. The falls at $(i+1)N$ thus have displacement
$i-c+v-u$. Start the core at the short fall at tick zero.

* For $H<B$ take $v=\lfloor K/3\rfloor$ and
  $u=\lfloor N/3\rfloor+[q\ {\rm odd},\ 3\mid K]$.
  End just before the short rise with $i=q$. The $q$ displacements
  of each type have minimal sum of absolute values, since $v-u=1$
  is used only for even $q$, when either median works.
* Otherwise take $u=v=\lfloor K/3\rfloor$. End just before the
  short fall with $i=q$. There are $q+1$ rises and $q$ falls,
  and $c$ is a median for both.

The indicated runs are admissible and the mismatch intervals are
disjoint, since all edge shifts in these cycles are at most $q+1$
and the runs exceed $2(q+1)$ under the size condition. The long
fall paired with tick zero occurs no later than zero. At the right
end the next long edge lags by $q-c=\lceil q/2\rceil$. Append
the unused budget as mismatching ticks. This fits since
$S(q+1)-S(q)=\lceil q/2\rceil$ and $H<2S(q+1)$.
Rephase both records to include this interval. $\square$

The associated distance plateaux also hold for **every** fixed integer
$j\ge1$ and $0<u<1$, away from $u=2/3$. Eventually
$$
 D_K(\lfloor(j+u)K\rfloor)=
 \begin{cases}2S(j)&u<2/3,\\ S(j)+S(j+1)&u>2/3.\end{cases}
$$
Indeed (2) works verbatim for any fixed integer mismatch budget $H$,
including odd ones, with ambiguity meaning distance at most $H$.
For $j=1,u<2/3$ use the zero-budget example and monotonicity.
Thus the plateaux concern raw distance even when the distance is odd.

## 5. Growing budgets, including the change of scale (written)

**Theorem 3.** As $t\to\infty$ for arbitrary $K\ge8$,
$$
 T_K(t)\sim\max(2K\sqrt t,8t).
$$
In fact $T_K(t)=8t+7$ for $K\ge8$, $t\ge K^2$.

**The small pair and the long regime.** Give orders four and eight
the same width two with common start. They differ on exactly two
consecutive residues modulo eight, allowing $8t+6$ bits with $2t$
mismatches. Conversely for these periods (1), applied over full
common cycles with cyclic shifts, gives at least two mismatches per
eight bits. Thus $8t+7$ bits suffice for that pair.

For $m=6,7$ or $m\ge9$, aim the shift in (1) at
$\lfloor m/3\rfloor$ by the first crossing as in §3. This value is
at least $3m/11$, and $p\le mn/3$. Consequently
$d\ge(3/11)(L-K^2)$ for $L\ge K^2$, enough for $d\ge L/4$
at $L\ge12K^2$. More precisely $p+m\le K^2/2$, so $L\ge6K^2$
suffices. For remaining $m=4,5,8$, except the pair already treated,
the rate over a common cycle is at least $1/3$. For coprime orders
the rate is $\alpha+\beta-2\alpha\beta$ in terms of the two duty
fractions, by independent residues. One fraction lies in $[1/4,2/3]$,
the other in $[1/5,2/3]$, and checking the four corners suffices.
At $6,8$, condition on parity. The order-six fraction within each
parity is $1/3$ or $2/3$, and the remaining residues are independent.
Losing one common cycle of at most $56$ ticks still gives $L/4$ for
$L\ge6K^2$. Taking $L=8t+7$ proves the exact long regime.

**Subquadratic lengths.** Put $Q=L/K$. For $Q\to\infty$, $Q=o(K)$,
$$
 D_K(L)\sim Q^2/2 .
 \tag{3}
$$
The adjacent pair of §3 costs at most
$2\sum_{|i|\le Q/2+O(1)} |i|=Q^2/2+O(Q+1)$,
since $L/(K-1)=Q+o(1)$. Use the same integer width
$\lfloor K/3\rfloor$ and align a central interval.
For a minimizing pair $d=o(L)$. Taking the first crossing of
$\lfloor m/3\rfloor$ in (1) forces $m\to\infty$ and $n>m/2$,
since otherwise the shift costs only $O(m)$ ticks.
Put $a=m-n$, $J=\lfloor L/(2n)\rfloor$. For every $1\le j\le J$,
(1) gives $\|ja\|_m=o(m)$ uniformly. Thus $Ja=o(m)$, since
$a=o(m)$ and a first crossing of any fixed small fraction of $m$
would contradict the uniform estimate.

Pair the $b=\lfloor L/n\rfloor$ full short blocks from the ends
inward. The short pieces coincide. For pair $i$, starting at
$i=0$, the long pieces differ by a shift $(b-1-2i)a=o(m)$.
A complete long period would cost twice that shift, and restricting
to $n$ ticks loses at most $a$. By the triangle inequality,
$$
 d\ge 2a\lfloor b^2/4\rfloor-a\lfloor b/2\rfloor
 \ge (1/2-o(1))Q^2 .
$$

**Comparable lengths.** Suppose $L/K^2\to\lambda\in(0,\infty)$
and $K\to\infty$. Then
$$
 \frac{D_K(L)}{L}\longrightarrow\min(\lambda/2,1/4).
 \tag{4}
$$
Pass to subsequences. Bounded long orders give rate at least
$1/4$ in the limit by the common-cycle bounds. For $m\to\infty$
take the first crossing as above. If $n\le m/2$, this uses $O(m)$
ticks. Otherwise it uses $O(m+m^2/(m-n))$. Whenever this is
$o(L)$, (1) gives rate at least $1/3-o(1)$. Thus only
$m/K\to c>0$ and a fixed positive integer $a=m-n$ need be considered.

In a full short block, divide time by $n$. The short word is an
interval on a unit circle, of length its duty fraction. The long
phase advances by $n/m=1-a/m$ instead of one turn. Replacing this
advance by one full turn changes only $O(a+1)$ bits per block,
those within $a/m$ of the two endpoints, including rounding.
The start phase changes by $-a/m$ per block. Take subsequential
limits of the duty fractions $u,v\in[1/3,1/2]$ and of the initial
relative centre phase. The last partial block costs $O(m)=o(L)$.
Thus the limiting rate is the average of the symmetric difference
of two circular intervals as their relative centre traverses an
interval of length $A=a\lambda/c^2$ turns. Indeed the mesh is
$a/m\to0$, the number of blocks is $\lfloor L/n\rfloor$, and
changing either width by $o(1)$ costs $o(1)$ in normalized length.

At relative centre $\theta$, the symmetric difference has length
$$
 \min(u+v,\max(|u-v|,2\|\theta\|))
 \ \ge\ f(\theta)=\min(2/3,2\|\theta\|),
$$
where $\|\cdot\|$ denotes distance to an integer. Equality holds
at common width $1/3$. A full turn costs $4/9$ and a residual
interval of length $r<1$ costs least when centred at zero,
by symmetry and monotonicity away from zero. Its integral is
$g(r)=r^2/2$ for $r\le2/3$, and $2r/3-2/9$ above.
Writing $A=k+r$, the minimum average is
$(4k/9+g(r))/A$. For $k=0$ this is at least
$\min(A/2,1/4)$ by direct calculation. For $k\ge1$ use
$g(r)\ge r/4-1/32$. Since $A\ge\lambda$, this proves the lower
bound in (4). The pair four and eight attains the second rate.
For $\lambda\le1/2$, adjacent orders $K-1,K$ at common width
$\lfloor K/3\rfloor$ attain the first rate, with relative centres
aligned at the middle of the observation. Arbitrary phases allow
this alignment to within one site. This proves (4).

Finally invert at distance $2t$. If $t/K^2\to0$, apply (3)
on either side of $2K\sqrt t$ by fixed relative offsets. If
$t/K^2\to\tau\in(0,\infty)$, the strictly increasing function
$\lambda\min(\lambda/2,1/4)$ reaches $2\tau$ at
$\max(2\sqrt\tau,8\tau)$. Use (4) on either side. For unbounded
ratios tending to infinity or fixed $K$, use the exact long regime.
Subsequences exhaust the alternatives. $\square$

## 6. Finite computation, limits and tests

For an exact finite procedure at **any** cutoff and budget,
enumerate periods, widths and relative start phases modulo
$\gcd(n,m)$. Common time shifts recover the remaining phases by
the Chinese remainder theorem. Sort the mismatch ticks over a
common cycle of length $P=\operatorname{lcm}(n,m)$, then extend
by $p_{j+s}=p_j+P$, where $s>0$ is their count. The answer is
$$
 T_K(t)=\max_{\rm pairs}\ \max_{0\le j<s}(p_{j+2t+1}-p_j).
$$
Indeed the worst observation begins immediately after a mismatch.
Using the average rate alone would miss the last six ambiguous
ticks of the small pair.

The [Lean script](../../scripts/walls/PulseDuration.lean) independently
packs every phase as an integer and locates successive differing
bits. Run `lake env lean --run scripts/walls/PulseDuration.lean`.
Here are the exact critical lengths at radius two.

| $K$ | $t=0$ | $1$ | $2$ | $3$ | $4$ |
|---:|---:|---:|---:|---:|---:|
| 6 | 9 | 15 | 19 | 23 | 29 |
| 7 | 11 | 17 | 23 | 25 | 29 |
| 8 | 13 | 20 | 27 | 31 | 39 |
| 9 | 14 | 23 | 30 | 33 | 39 |
| 10 | 16 | 25 | 34 | 37 | 43 |
| 11 | 18 | 28 | 38 | 41 | 48 |
| 12 | 19 | 31 | 41 | 45 | 53 |
| 13 | 21 | 33 | 45 | 49 | 57 |
| 14 | 23 | 36 | 49 | 53 | 62 |

**Conjecture.** For all $K\ge8$ take the maximum of $8t+7$ and one
plus the right side of (2), dropping the size condition. An independent
common-cycle enumeration found agreement for $8\le K\le35$ and
$0\le t\le14$. At $K=8,t=3$ the second branch of (2) by itself
predicts $29$, below the actual $31$. The core pairing proof requires
that a disagreement cannot hide an entire intervening run. Test that
failure near $K\approx4\sqrt t$ by bounding the cost of a skipped
edge pair and the maximal simultaneous gain at the two endpoints.

**Timing faults.** A single incorrectly indexed reading with later
ticks restored counts as at most one substitution. A hidden deletion
can shift all subsequent indices. For orders $K-1,K$ take common
width $\lfloor K/3\rfloor$ and start at the rise. Delete the last
zero of each long cycle. Tick $i$ now reads the physical tick
$i+\lfloor i/(K-1)\rfloor$ and agrees forever with the short clock.
The script checks ten cycles each at orders 6 through 49. In particular
with at most $e$ hidden deletions and no bit errors, $(e+1)(K-1)$
received ticks can still be ambiguous. Conversely, two explanations
with $e$ deletions each cut the received word into at most $2e+1$
pieces consecutive for both. At $(2e+1)(2K-2)$ ticks some piece
has the clean identification length. This gives order $(e+1)K$.
With unrestricted periodic losses, no finite duration works.
An unknown fixed initial phase alone causes none of these difficulties.

**Formal scope.** Build `lake build TDCSG.Walls.PulseDuration`.
[Basic](../../TDCSG/Walls/PulseDurationBasic.lean) formalizes the
two error balls and the edge variation bound.
[Edges](../../TDCSG/Walls/PulseDurationEdges.lean) proves the
separation cases and `identifies_iff` in the entry point gives both
directions of Theorem 1 for abstract pulses.
[Disk](../../TDCSG/Walls/PulseDurationDisk.lean) proves that all
cyclic intervals have the required transitions and that calibrated
placements give pulses at all natural ticks.
[Shift](../../TDCSG/Walls/PulseDurationShift.lean) proves (1),
the explicit bound `wide_bound` and a linear lower bound at the
one-quarter rate when $m\ne5$, under width hypotheses.
The full aperture classification, realization of the sharp examples,
whole-record comparison, Theorems 2 and 3, finite gap formula and
deletion analysis are written proofs. The search is a check of finite
instances. No asymptotic conclusion depends on it.
