# Long runs of directions in large-order folded walks

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Written proof outside Lean.

Put $\theta=2\pi/n$, $q=e^{i\theta}$, and $g=|2-q|$. Use the folded graph
in physical units, where $Z\mapsto 2q^l-Z$ when both vertices have norm
at most $r$.

**Theorem.** Fix $C_0\ge0$. For sufficiently large $n$, every injective
ray at $r\le g+C_0\theta^6$ contains, arbitrarily far along the ray,
at least $n/4-O(1)$ consecutive outer moves of the same relative label
$k\in\{-1,1\}$. Only outer moves are counted in the run. Middle moves
may intervene. The constant depends only on $C_0$. In particular the
ray uses at least $n/4-O(1)$ distinct absolute root directions. The
radius hypothesis holds at $r_c(n)$ by the long lens return bound.
[Folded coordinates](angular-localization.md) · [Long lens returns](long-lens-returns.md)

## Reversals and pairs of outer moves

By angular localization every vertex of the ray has a unique nearest
root direction $q^J$ for small $\theta$. Write $Z=q^J(1+w)$ and
$\sigma=(-1)^t$ at step index $t$, and put $W=\sigma w$. The possible
relative labels are $k=l-J\in\{-1,0,1\}$ modulo $n$. The next chart
index is $J+2k$. Indeed, angular localization gives
$\operatorname{Im} w=O(\theta^{4/3})$, and the update of the imaginary
coordinate in that chart leaves it of order $O(\theta^{4/3})$. The new
chart is therefore again the nearest root direction. For
$b=2(1-\cos\theta)$, the updates are
$$
\begin{array}{ll}
W'=W, & k=0,\\[2pt]
W'=q^{-2k}W+\sigma' bq^{-k}, & k=\pm1.
\end{array} \tag{1}
$$
A middle move reverses $\sigma$. Two consecutive middle moves backtrack,
as do two outer moves with opposite relative labels and no intervening
middle move. Thus a reversal of outer labels always has one intervening
middle move.

Consider a reversal from relative label $s$ to $-s$ and let $J$ be the
chart just before the first outer move. The three absolute labels are
$J+s,J+2s,J+s$. Let $W$ be the signed coordinate just after the first
outer move. Applying the two outer formulas and the middle negation
shows that the two endpoints, in chart $J$, are
$1+bq^s\pm q^{2s}W$, in either order. Both norms are at most $r$, while
$|1+bq^s|=g$. Adding the squared tests and then comparing them yields
$$
|W|=O(\theta^3),\qquad
\left|\operatorname{Re}\big((1+bq^{-s})q^{2s}W\big)\right|=O(\theta^6).
$$
The second real part equals
$(1+b)\operatorname{Re}(q^{2s}W)+O(b\theta|W|)$, since
$q^s-q^{2s}=O(\theta)$. Hence the reversal state satisfies
$$
|W|=O(\theta^3),\qquad \operatorname{Re}(q^{2s}W)=O(\theta^6). \tag{2}
$$
These estimates are uniform along the ray. The $W$ value is unchanged
through the middle move by (1).

Consider a maximal run of one relative outer label $k$ between two
reversals. Let its length be $\ell$ and start counting from the signed
coordinate $W_0$ at the entering reversal. It satisfies
$|W_0|=O(\theta^3)$ and $\operatorname{Re}(q^{-2k}W_0)=O(\theta^6)$
by (2) with $s=-k$. Fix a large constant $K$ to be chosen. We will
prove that every run with
$$
\ell<\frac{\pi-K\theta}{2\theta} \tag{3}
$$
consists of one or two pairs of outer moves.

For a pair of successive outer moves, let $W_j$ be the signed state
at its start and let $\sigma_j$ be the sign just after the first move.
Define
$$
U_j=q^{-2k}W_j,\qquad V_j=q^{2k}W_j,\qquad B=b\sin\theta.
$$
The intermediate state is $U_j+\sigma_j bq^{-k}$. If the second move
ends with sign $-\sigma_j$, (1) gives the exact pair update
$$
V_{j+1}=U_j-2ik\sigma_j B,\qquad
U_{j+1}=q^{-4k}(U_j-2ik\sigma_j B). \tag{4}
$$
We show that this sign choice is forced throughout the run and that
the run ends after a whole pair.

After $j$ completed pairs satisfying (4), its solution is
$$
U_j=q^{-4kj}U_0-2ikB\sum_{m=1}^j\sigma_{j-m}q^{-4km}. \tag{5}
$$
For all $2j\le\ell$ under (3), this gives $|U_j|=O(\theta^2)$,
with a constant independent of $K$. Put $\Delta=\pi-4j\theta$.
For $a\in\{-1,0,1\}$, (5) and the estimate on $\operatorname{Re}U_0$
give
$$
\begin{aligned}
\left|\operatorname{Re}(q^{-2ak}U_j)\right|
&\le O(\theta^6)+O(\theta^3)|\sin((4j+2a)\theta)|
    +2B\sum_{m=1}^j\sin((4m+2a)\theta). \tag{6}
\end{aligned}
$$
For $K>4$ the sines in the sum are nonnegative, since $\Delta\ge K\theta$.
The sum telescopes after multiplication by $2\sin(2\theta)$, giving
$$
2B\sum_{m=1}^j\sin((4m+2a)\theta)
=\frac{b}{2\cos\theta}
\big(\cos((2+2a)\theta)-\cos((4j+2+2a)\theta)\big).
$$
The term in parentheses is $1+\cos\Delta+O(\theta\Delta+\theta^2)$.
Also $|\sin((4j+2a)\theta)|\le\Delta+2\theta$. Using
$(1+\cos\Delta)/2\le1-\Delta^2/\pi^2$ for $0\le\Delta\le\pi$,
the right side of (6) is at most
$$
b(1-\Delta^2/\pi^2)+O(\theta^3\Delta+\theta^4).
$$
Since $b\sim\theta^2$ and $\Delta\ge K\theta$, we can enlarge $K$ and
obtain, for an absolute $c>0$,
$$
\left|\operatorname{Re}(q^{-2ak}U_j)\right|\le b(1-c\Delta^2)
\qquad(a=-1,0,1). \tag{7}
$$
All constants in the preceding error bounds are independent of $K$.

If the next outer move after the intermediate state also ended with
sign $\sigma_j$, its raw coordinate $w$ would be
$\sigma_j q^{-2k}U_j+b(q^{-3k}+q^{-k})$. By (7) with $a=1$, its
real part would be at least $b(1+c\Delta^2-O(\theta^2))$. This is
greater than $r-1$ for large $K$ because $r-1\le b+O(\theta^4)$.
The disk test therefore fails. Each complete pair obeys (4), and induction justifies
(5)–(7) throughout the run.

If the run ended after the first move of an incomplete pair, its
terminal signed coordinate would be $W_*=U_j+\sigma_j bq^{-k}$.
By (7) with $a=-1$,
$$
\sigma_j\operatorname{Re}(q^{2k}W_*)
\ge b(c\Delta^2-O(\theta^2)).
$$
For large $K$ this is bounded below by a positive constant times
$K^2\theta^4$. At the exiting reversal (2) requires instead
$\operatorname{Re}(q^{2k}W_*)=O(\theta^6)$. The run therefore has
even length $\ell=2L$ and ends at $W_L$.

## Short runs have at most two pairs

Write $Y_j=\operatorname{Re}U_j$. The real part of (4) and its inverse
give the exact recurrence
$$
Y_{j+1}-2\cos(4\theta)Y_j+Y_{j-1}
=-2\sigma_j B\sin(4\theta). \tag{8}
$$
The intermediate disk test in pair $j$ is
$|1+bq^{-k}+\sigma_j U_j|\le r$. Subtracting $g^2$ after squaring
and dropping the nonnegative term $|U_j|^2$ shows that
$(1+b\cos\theta)\sigma_j Y_j\le O(\theta^6)+b\sin\theta|U_j|$.
By (5) there is a constant $C$ independent of $K$ with
$$
\sigma_jY_j\le C\theta^5. \tag{9}
$$
The endpoints of the list $Y_0,\ldots,Y_{L-1}$ are $O(\theta^6)$.
This is (2) at entry for $Y_0$. At exit (2) gives
$\operatorname{Re}V_L=O(\theta^6)$, and that equals $Y_{L-1}$ by (4).

If $L\ge3$, use the positive weights
$$
f_j=\cos\big(4\theta(j-(L-1)/2)\big),\qquad 0\le j<L.
$$
They solve the homogeneous recurrence in (8). The bound
$4L\theta<\pi-K\theta$ gives $f_j\ge\sin(K\theta/2)\ge K\theta/\pi$
for small $\theta$. If all $Y_j$ vanished, (8) would fail at any
interior index. Otherwise consider a maximum of $|Y_j|/f_j$ and
suppose it occurs at an interior index $j$. Write $s=\operatorname{sign}Y_j$.
By the homogeneous recurrence for the weights, the sum of the two
neighboring absolute values is at most $2\cos(4\theta)|Y_j|$.
Multiplying (8) by $s$ therefore puts its left side between
$-4\cos(4\theta)|Y_j|$ and zero. The right side is nonzero, so
$s=\sigma_j$. Now (9) bounds $|Y_j|$ by $C\theta^5$, while the right
side of (8) has magnitude $2B\sin(4\theta)\sim8\theta^4$. This is a
contradiction. The maximum is therefore attained at an endpoint,
where $|Y_j|=O(\theta^6)$. The lower bound on $f_j$ makes every
$Y_j=O(\theta^5/K)$. Substitution into (8) rules out an interior
index, proving $L\le2$.

In a run of two pairs, (4) gives $\operatorname{Re}V_1=Y_0=O(\theta^6)$
and $U_1=q^{-4k}V_1$. Since $\operatorname{Re}U_1=Y_1=O(\theta^6)$,
solving for the imaginary part using $\sin(4\theta)\sim4\theta$ gives
$$
V_1=O(\theta^5). \tag{10}
$$

## Confinement if every run is short

If some tail has no run of the claimed length, it must have infinitely
many reversals, since otherwise it eventually has one constant relative
outer label. Start at a reversal in this tail. Every run now satisfies
(3) and has one or two pairs.

View (4) as a translation from $U_j$ to $V_{j+1}$ by $\pm2iB$.
At a reversal $k\mapsto-k$, the next entering coordinate $U$ is the
preceding terminal coordinate $V$. Within a two-pair run the change
from the first pair's terminal $V_1$ to the second pair's initial
coordinate is the rotation $U_1=q^{-4k}V_1$. By (10), these rotations
occur only at coordinates of norm $O(\theta^5)$, and their images
have the same bound.

Between two successive rotations the net translation belongs to
$2iB\mathbb Z$. Both endpoints of that translation have norm
$O(\theta^5)$, while $2B\sim2\theta^3$. Thus the net translation
is zero. Every rotation input is consequently a root-of-unity multiple
of the first rotation input. If there are no rotations, just use
the initial coordinate. All coordinates $U,V$ therefore lie in finitely
many translates of $2iB\mathbb Z$, including the part before the
first rotation and a possible part after the last. Their bounded
norms imply there are only finitely many of them for the fixed $n$.
Formula (1) and the finitely many signs, labels and chart indices then
give finitely many original vertices $Z$, contradicting the injective
ray. The bound (3) must fail in every tail. Since
$\pi/(2\theta)=n/4$, this proves the theorem.

## Consequences for directions, lines, and cosets

If a run starts in chart $J$, its absolute outer labels are
$J+k,J+3k,J+5k,\ldots$. Its chart indices advance by $2k$ as well.
Both sequences have period $n/\gcd(n,2)$, so the first $n/4-O(1)$
outer moves visit that many distinct root directions and charts.
In the switch equations, a move with unchanged disk label also leaves
the pulled-back centre fixed because the rotation factor is nonzero.
Erase such stationary moves. An infinite-range switch walk then
projects to an infinite-range folded walk, because a folded coordinate
has at most two preimages as a switch state. The graph of the edges
used in this folded walk is connected, locally finite and infinite,
so it has an injective ray using only those edges. The two endpoints
of a folded edge have sum $2q^l$, so traversing the edge in either
direction preserves its observed label. The direction bound
therefore applies to the original walk's labels.

**Line covers.** Every line meets the annulus $2-r\le|Z|\le r$ in
at most two intervals of length $O(\theta)$. To see this, write
$|Z|^2=s^2+t^2$ along a line at distance $s$ from zero. On each sign
of $t$, the difference of squares of the extremal $t$ values is
$O(\theta^2)$, so their difference is $O(\theta)$. Their angular
variation is also $O(\theta)$ since their norms are bounded away
from zero. Angular localization therefore allows a line to cover
folded positions in only $O(1)$ distinct root charts. Covering the
folded positions of an infinite walk requires $\Omega(n)$ lines.
If its pulled-back centres $a_i$ are covered by $m$ lines, the folded
positions $Z_i=-c_i(p-a_i)$ are covered by at most $2m$ lines, giving
the same lower bound for the centres.

**Coset covers.** Suppose the pulled-back centres of the switch walk
belong to $m$ translates of an additive subgroup $H$ with a proper
integer height. Its height kernel has rational rank at most two.
Indeed, choose a real basis for its span from the kernel itself and
reduce by the integer span of those basis vectors. The representatives
lie in a bounded parallelepiped, where properness gives only finitely
many kernel points. The image of the height has rank at most one, so
$H$ has rational rank at most three. Fixing one coset representative
shows that all differences of centres lie in the rational span of
$H$ and at most $m-1$ representative differences. In particular the
observed vectors $\pm2q^l$ from switch edges have rank at most $m+2$.

For a constant relative label run of length $\ell$, the observed
directions have rank at least
$\min(\ell,\varphi(n/\gcd(n,2)))$. This follows from the powers of the
primitive $(n/\gcd(n,2))$-th root $q^{2k}$, independent up to the
degree of its cyclotomic polynomial. Hence
$$
m\ge \min(\ell,\varphi(n/\gcd(n,2)))-2.
$$
With the long run and $\varphi(n/\gcd(n,2))\ge\varphi(n)/2$, the
number of cosets is $\Omega(\varphi(n))$. The constant subtraction
is absorbed since $\varphi(n)\ge\sqrt{n/2}$ by the prime-power
formula. Lean proves the coset rank bound given the progression
of observed directions.
[Switch walks](../../TDCSG/CriticalRadius/SwitchWalk.lean) ·
[Proper integer heights](strip-persistence.md) ·
[Lean direction rank bound](../../TDCSG/CriticalRadius/DirectionRank.lean)
