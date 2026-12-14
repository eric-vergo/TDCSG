# The finite radius-two pulse crossover

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A single disk flag at physical radius two identifies its unknown order from consecutive ticks despite arbitrary substitutions. The exact duration near the crossover is the larger of two integer expressions. Adjacent orders determine one expression. Orders four and eight determine the other. Column counts and disjoint block comparisons account for a disagreement that covers a whole run.

[Lean certificate](../../TDCSG/Walls/EdgeCrossover.lean) ·
[Cycle search](../../scripts/EdgeCrossover.lean) ·
[Prior duration theorem and placement](walls-pulse-duration.md) ·
[Prior referee check](referee-report-duration-stride.md)

## Exact duration near the crossover

The flag at order $n$ is the indicator of $(i+a)\bmod n < w$ with
$3\le n\le K$, $\lfloor n/3\rfloor\le w\le\lceil n/2\rceil$ and arbitrary phase $a$.
These widths are realized on noncentral strict circles by the aperture calculation.
For $t$ allowed substitutions, set $H=2t$ and let $T_K(t)$ be the least
prefix length at which all pairs of distinct orders are at Hamming distance greater than $H$.

Put $S(q)=\lfloor q^2/4\rfloor$ and let $q$ be maximal with $2S(q)\le H$.
Write $B=S(q)+S(q+1)$, $N=m-1$, and $G(N)=\lceil 2N/3\rceil$. Define
$$
 A_m(H)=
 \begin{cases}
 qN+G(N)+H-2S(q)-[q\text{ odd},\ 3\mid m] & H<B,\\
 (q+1)N+H-B & H\ge B .
 \end{cases}
$$
The one-tick correction comes from the change in minimum width.

**Theorem.** If $K\ge3000$ and $500H\ge59K^2$, then
$$
 T_K(t)=\max\{A_K(H)+1,\ 8t+7\}.
 \tag{1}
$$
The same equality holds for all $t$ if $K\ge77{,}760{,}000$.
Both cutoff constants are sufficient. The first range includes both sides of
$K=4\sqrt t$ and has no upper bound on $t$.

The controlling pair can change more than once as the budget increases at fixed $K$.
At $K=3000$, the two integer cutoffs give the following comparisons.

| $t$ | $A_K(2t)+1$ | $8t+7$ |
| ---: | ---: | ---: |
| $562{,}373$ | $4{,}498{,}997$ | $4{,}498{,}991$ |
| $562{,}375$ | $4{,}499{,}001$ | $4{,}499{,}007$ |
| $562{,}500$ | $4{,}500{,}501$ | $4{,}500{,}007$ |
| $562{,}583$ | $4{,}500{,}667$ | $4{,}500{,}671$ |

The proofs below are written arguments. Lean verifies the separate finite certificate and
the exact four/eight distance for all lengths and phases. The certificate can evaluate
the cases outside the written cutoff ranges. Agreement of the two closed expressions
with the exact duration at all remaining cutoffs $K\ge8$ is still a conjecture.

Counting majorities in a residue class is a standard closest-periodic-string construction.
General primitive-word recovery in Hamming distance uses a different class of competitors.
The present calculation uses the two runs and their aperture on every clean word.
[Approximate periodicity](https://doi.org/10.1016/j.ic.2015.02.004) ·
[Analysis of the Period Recovery Error Bound](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2020.5)

## Adjacent orders

Fix $n=m-1$. Write the observation length as $jm+r$, $0\le r<m$.
In column $i$ (the residue $i$ modulo $m$) the long word is constant,
and the short word gives $j+[i<r]$ consecutive short phases because $m\equiv1\pmod n$.
Its minority count is a lower bound for the distance in that column, valid for any phase.
Write $f_j(s)$ for the minority count on the $j$ short ticks starting at phase $s$.

Let $s_0$ be the short phase in the first column and $s$ the smaller of the short run lengths.
When $j\le2s$, $f_j$ is the sum over internal edges of the smaller of their two
margins in the column. For a single edge this is the minority count directly.
For two edges the middle run has length at least $s$, and the disjoint outer
margins sum to the minority count. Three internal edges would need a window longer
than $2s$. Summing the margins over every starting phase counts $S(j)$ per edge,
so $\sum_{i\bmod n}f_j(i)=2S(j)$. If $j+1\le2s$, the increment
$f_{j+1}(i)-f_j(i)$ indicates that the added tick lies at distance
$0,\ldots,\lceil j/2\rceil-1$ after a short edge, counting its first new bit
as distance zero. Each edge contributes an increment while the old right
margin is smaller than the left margin.
An added tick can lie in at most one such strip.

Let $m\ge600$ and $q\le0.511m$. Then $G(n)>q$ and
$h=\lceil q/2\rceil<s$ for every admissible short width. In particular all the
preceding identities apply to $q$ and $q+1$. The following bounds show that
$A_m(H)+1$ suffices under this condition.

**First branch.** Consider $L=qn+G(n)+e$, with $0\le e\le h$.
There are $q$ full long blocks and $r=G(n)+e-q$ extra columns.
The lower bound from the full blocks is $2S(q)+f_q(s_0)$ since the first
short phase occurs twice. The augmented columns contribute the number of
ticks in the increment strips over the interval
$[s_0+q,s_0+q+r)$ of the periodically continued short word.
Let $z$ be the distance since the preceding edge at $s_0+q$, and let $g\le G(n)$
be its gap to the next edge. If $z<h$, the duplicate column contributes at least $z$
and the first strip contributes $\min(r,h-z)$. This gives at least $e$ since
$r>e$. If $z\ge h$, the duplicate contributes at least $(q-z)_+$ and the
next strip contributes at least $\min(h,(z+r-g)_+)$. This gives at least $e$
by $z+r-g\ge z-q+e$. Thus the distance is at least $2S(q)+e$.

When $q$ is odd, $3\mid m$, and $e<h$, the lower bound cannot be attained.
Equality in the first case $z<h$ is impossible. Equality in the second forces
$z\le q$, $g=G(n)$, and $z+r-g=e-(q-z)<h$. The preceding edge therefore
begins the longest zero run, forcing the short width to be $\lfloor n/3\rfloor$.
The central tick in the duplicate column lies in that run because $z\ge h$.
Both central ticks of each augmented column lie in that run. The first pair starts
at $s_0+q-h$, and the last pair ends strictly before the next rise since $z+r-g<h$.
Every column has a strict majority. An odd column always does.
An even column with at most one edge has a strict majority whenever both central
bits agree. An even column with two edges has a strict majority because the
middle run has length greater than $h$. The common majority word is the central
short row with its first bit repeated at the last column. For the augmented
columns its row index $h-1$ is the earlier of the two central rows.
This duplicates a zero and leaves too few ones for the long aperture,
since $\lfloor m/3\rfloor=\lfloor n/3\rfloor+1$. Consequently the distance
exceeds $2S(q)+e$.

If $H<B$, set $e=H-2S(q)+1$ in the case without the correction,
and $e=H-2S(q)$ in the corrected case. The bounds apply because
$B-2S(q)=h$.

**Second branch.** Take $L=(q+1)n+e$, $1\le e\le h$. Begin with
$q+1$ full long blocks and omit the last tick from $q+1-e$ columns.
Their omitted ticks sample the increment strips on
$[U-q+e,U]$ where $U=s_0+q$. The complete columns give
$2S(q+1)+f_{q+1}(s_0)$. For an edge $z$ ticks before $U$,
its contribution to the possible saving after subtracting its duplicate
column cost is
$$
 \big|[0,h-1]\cap[z-q+e,z]\cap\mathbb Z\big|
   -\max(0,\min(z+1,q-z)).
$$
It is at most $\max(0,\min(h-e,h-q+z,h-e+q-z))$.
For $z<0$ both expressions vanish. For $0\le z\le q-h$ the overlap is at
most each of $z+1$ and $q-z$, so the difference is nonpositive.
For $q-h<z\le q$, the duplicate term is $q-z$, and the overlap is bounded by
$h$, $q+1-e$, and $h+q-e-z$. These give the increasing slope and plateau
after subtracting $q-z$. For $z>q$ only the overlap remains,
giving the decreasing slope and the same plateau bound.
The positive support has length $2h-e<2h$ and the edges are separated by at
least $h$. If two contribute, the increasing slope bounds the first and
the decreasing slope bounds the second, whose sum is at most $h-e$.
Thus the distance is at least $2S(q+1)-(h-e)=B+e$.
Take $e=H-B+1$ since $H<2S(q+1)=B+h$.

**Attaining the adjacent endpoint.** For $n=K-1$ write $u,v$ for the short
and long widths, $c=\lfloor q/2\rfloor$, and place the short rise and fall of
cycle $i$ at $(i+1)n-u$ and $(i+1)n$. Place their long partners $i-c$ and
$i-c+v-u$ ticks later. Start at the short fall at zero. In the first branch
choose $v=\lfloor K/3\rfloor$ and
$u=\lfloor n/3\rfloor+[q\text{ odd},\ 3\mid K]$, and stop before the
next short rise with $i=q$. The $q$ rises and $q$ falls each have
median cost $S(q)$. The only case with $v-u=1$ has even $q$, so its
two medians can differ by one. In the second branch choose
$u=v=\lfloor K/3\rfloor$ and stop before the short fall with $i=q$.
The $q+1$ rises and $q$ falls have total cost $B$. In either case the
initial long fall is at or before zero, and the next edge at the right
endpoint lags by $h$. The paired intervals are disjoint. Their signed
drifts are nondecreasing along the edge sequence because $0\le v-u\le1$,
and their magnitudes in the observed range and at the bounding edges are
at most $h+1$ and strictly smaller than either run. The remaining budget is
less than $h$, so appending that many ticks ending inside the terminal
disagreement realizes the endpoint $A_K(H)$. This construction requires
$q\le0.511K$ and $K\ge600$.

**Larger adjacent lengths.** For all $m\ge600$ and $L\ge0.52m^2$ the
distance is at least $L/4$. First suppose $j=\lfloor L/m\rfloor\le n$.
If $j\le2s$, the distance is at least $2S(j)\ge(j^2-1)/2$, which is at
least $(j+1)m/4$ since $j\ge m/2+2$. If $j\ge2s$, the smaller symbol
occurs at most $s\le j/2$ times per column, so summing its occurrences
over a full set of short phases gives $js\ge(j+1)m/4$.
Here $s\ge m/3-4/3\ge m/4+1$.
For $L\ge mn$, split off complete common periods of length $mn$.
Each has excess over one quarter at least $n(s-m/4)$.
The worst deficit on the remaining prefix is at most
$m^2/32+m/4+1/2$, by maximizing
$(j+1)m/4-(j^2-1)/2$ for $j\le2s$ and using the $js$ bound otherwise.
One full period covers this deficit since $m\ge600$.

## Nonadjacent orders

Use $a=m-n\ge2$. A short-period shift $p=jn$ with
$d\le\min(\|p\|_m,w,m-w)$ gives distance at least
$d\lfloor(L-p)/m\rfloor$ when $p\le L$, as in the prior shift theorem.
Both runs of the long pulse have length at least $d=\lfloor m/3\rfloor$.
To reach cyclic distance at least $d$, take the first multiple of
$\min(n,a)$ reaching $d$. If the step is at least $d$, use the first
step, which is at most $m/2$. Otherwise the crossing lands below $2d$
and its cyclic distance is at least $d$. For $a\ge3$ this gives
$p\le m^2/9+m$ since $n\ge3$. For $a=2$ it gives $p\le m^2/6+m$.

For $a=2$ there is also a disjoint pairing. Among $b$ full long blocks,
pair the first $\lfloor b/2\rfloor$ with the same number of final blocks,
with index separation $j=\lceil b/2\rceil$.
The long pieces of a pair coincide, while the short phases differ by
$jm\equiv 2j\pmod n$. Each pair, restricted to its first $n$ ticks,
forces at least $2\min(\|2j\|_n,s)$ discrepancies by the triangle
inequality and the interval shift count. Summing gives the lower bound
$$
 2\lfloor b/2\rfloor\min(\|2\lceil b/2\rceil\|_n,s).
 \tag{2}
$$
This comparison includes skipped runs and arbitrary phase wrap.

**From $0.472m^2$ onwards.** Suppose $m\ge600$.
For $a\ge3$ the shift lower bound is at least
$$
 \left(\frac13-\frac{2}{3m}\right)L-\frac{m^2}{27}-\frac{2m}{3}.
$$
This is greater than $L/4$ at $L=0.472m^2$ and increases faster.
For $a=2$ the same calculation with $m^2/18$ in place of $m^2/27$ works
from $L=0.71m^2$. Between these two lengths set $b=\lfloor L/m\rfloor$.
The cyclic distance in (2) and the run length are at least $0.29m-3$:
the shift lies in $[b,b+1]$, its complement is at least $m-3-b$,
and $s\ge m/3-4/3$. Equation (2) gives at least
$(L-2m)(0.29-3/m)>L/4$.

**Below $0.472m^2$.** Suppose $m\ge600$, $q\ge60$ and
$L\ge\max(A_m(H)+1,4H+7)$.
Then $L\ge q(m-1)$ and $q^2\le2H+1<L/2$ gives $q<0.486m$.
In particular $H<(q+1)^2/2$. For $a=2$, use the prefix of length $q(m-1)$
and $b=q-1$ in (2). The bound is at least
$(q-2)\min(q-1,m/3-4/3)>(q+1)^2/2$.
For the second term one can use $m>2q$ and $q\ge60$.

For $a\ge3$ use the first crossing described above if its multiplier is
at most $j_0=\lfloor q/2\rfloor$. If the crossing would be later, use
$j_0$ itself. In the latter case the cyclic distance is at least $3j_0$,
and the shift forces at least $3\lfloor q/2\rfloor(\lceil q/2\rceil-1)>
(q+1)^2/2$. In the crossing case with $q\le0.3m$, the bound is at least
$(m/3-2/3)(q/2-1)\ge(10q/9-2/3)(q/2-1)>(q+1)^2/2$.
For $q\ge0.3m$, the crossing multiplier is at most $m/9+1$.
The bound is at least $(m/3-2/3)(q-m/9-2)$.
Subtract $(q+1)^2/2$ and write $x=q/m$. The quadratic coefficient of
$m^2$ is $x/3-1/27-x^2/2$, greater than $0.0068$ at both ends of
$[0.3,0.486]$ and throughout by concavity. The remaining terms cost
less than $1.5m$ for $m\ge600$, so the distance exceeds $H$.

## Combining the bounds

The four/eight distance at length $L$, minimized over phases and widths,
is $2\lfloor L/8\rfloor+(L\bmod 8-6)_+$. For a lower bound, over an
eight-tick cycle the length-eight pulse differs from its shift by four on
at least four ticks. A four-periodic word is fixed by that shift, so the distance
is at least two in every eight ticks and at least one in every seven.
The width-two example with the two mismatches in the last two positions
of every cycle attains the bound. Thus the pair needs exactly $8t+7$ ticks.
For example, at $K=8,t=3$ the adjacent expression gives $29$ ticks and the
four/eight pair forces $31$.

Put $L=\max(A_K(H)+1,4H+7)$. The expression $A_m(H)$ is nondecreasing
in $m$ since the phase correction can change by at most one per unit
increase and $q\ge1$. Therefore $L\ge A_m(H)+1$. For an adjacent
pair with $m\ge600$, if $L<0.52m^2$, then $q^2\le2H+1<L/2$ gives
$q<0.511m$. Apply the small adjacent-length result and monotonicity of
distance. For larger adjacent lengths use the quarter bound.
In the crossover range $500H\ge59K^2$, all nonadjacent pairs with
$m\ge600$ lie in the $L\ge0.472m^2$ range. The remaining pairs with
$m<600$, except four/eight, fall under the earlier large-length density
bound since $L\ge6\max(m,8)^2$. [Large-length density estimates](walls-pulse-duration.md#5-growing-budgets-including-the-change-of-scale-written)

For sharpness, when $H<0.13K^2$ we have $q<0.511K$ and can use the
adjacent construction. Otherwise $A_K(H)\le(q+1)K<4H+6$.
For the last inequality set $X=\sqrt{2H}\ge0.509K$ and use $q+1\le X+2$,
so $4H-(q+1)K\ge X(2X-K)-2K>0$ for $K\ge3000$.
The four/eight witness then suffices.

For $K\ge77{,}760{,}000$ and $q\ge60$, the nonadjacent comparison
below $0.472m^2$ applies, and the same small-$m$ density bound follows from
$L\ge K-1$. For $q<60$, $H<2S(60)=1800$ and
$K\ge24(H+1)^2$. The previous fixed-error theorem gives the exact
adjacent formula and the four/eight lower bound still holds.
[Fixed-error theorem](walls-pulse-duration.md#4-exact-integer-endpoints-for-fixed-error-written)

## Finite certificates and replay with bad ticks

For clean candidates $x,y$ with common period $P=\operatorname{lcm}(n,m)$,
the exact distance is $\lfloor L/P\rfloor d_P(x,y)+d_{L\bmod P}(x,y)$.
The executable `certificate K t L` enumerates only widths and phases allowed
by the aperture and accepts exactly when every distinct-order distance exceeds
$2t$. The [Lean equivalence](../../TDCSG/Walls/EdgeCrossover.lean) uses the
two substitution balls and is valid for any nonnegative $K,t,L$.
It also verifies the four/eight distance with finite one-cycle arithmetic
and a general period decomposition.

If the minimum cross-order distance $D$ is positive and there is a pair of
distinct orders, a prefix supports exactly $\lfloor(D-1)/2\rfloor$
bad ticks per candidate. With $D=0$ even a clean prefix is ambiguous.

For a smoothing application take $p_i$ to be a hard replay point and $s_i$ its
smooth counterpart at the **same** tick. Let $\varepsilon_i$ bound their distance
and put $c_i=|\operatorname{dist}(p_i,c)-R|$ for an observation disk centred at
$c$ of radius $R=2$. A bit is certified whenever $c_i>\varepsilon_i$ and
its reading had no additional substitution. The union of the remaining
substitution and clearance indices is a valid finite bad set. It can be counted
using the periodic clearance list and individual error bounds, with no assumptions on
the pattern of bad ticks. With clearance count $b$ and at most $e$ raw
substitutions, $t=b+e$ is sufficient before accounting for overlap.

For example, suppose the displacement is bounded by $i\eta$ whenever
$i\eta<\rho$, with $\eta>0$ and tracking radius $\rho$.
Let $c_r$ be the clearance at residue $r$ of the hard order $n$.
For $0\le r<\min(n,L)$ the first uncertified cycle index in that residue is
$$
 j_r=\max\!\left(0,\left\lceil
            \frac{\min(c_r,\rho)/\eta-r}{n}
          \right\rceil\right).
$$
Sum $\max(0,1+\lfloor(L-1-r)/n\rfloor-j_r)$ over these residues for the
exact count given by this clearance test. Equality with either threshold is
counted as uncertified. At a residue with positive clearance and $\eta=0$,
every tick is certified if $\rho>0$.

Apply the certificate with this $t$ to the received record. Lean's
`replay_unique` accepts any certified bad sets of size at most $t$.
The theorem `diskFlag_eq` supplies the strict disk clearance implication.
The geometric replay estimate, existence of a regular radial guard, and any bound on
accumulated phase drift are separate from the binary comparison.
A hidden deletion requires reindexing before this certificate applies.
[Disk flag clearance and shadowing](../../TDCSG/Smoothing/OuterEntryPulse.lean) ·
[Guarded outer entry](smoothing-outer-entry.md)

## Independent computations and limits

The search stores the mismatch positions $p_i$ in a common period, and extends
them by $p_{i+d}=p_i+P$ where $d$ is the number of mismatches in that period.
With $H+1=cd+r$, the separating length for the worst common start is
$cP+\max_i(p_{i+r}-p_i)$. Indeed a longest affordable window can start
immediately after a mismatch and must end before the $(H+1)$st following
mismatch. A common phase shift reduces the relative phase to its residue
modulo $\gcd(n,m)$ by the two congruences for the short and long offsets.
The scan can count $d$ without materializing the cycle. In each class
modulo $\gcd(n,m)$ the Chinese remainder theorem pairs every short residue
with every long residue exactly once. For $r>0$, the omitted $d-r$ gaps
cover at least $d-r$ ticks, so the maximal retained gap is at most $P-d+r$.
The [script](../../scripts/EdgeCrossover.lean) uses this pruning bound and
tests both sides of (1) near the crossover. It includes an internal skipped
run in orders seven and nine. In that example ticks one and four agree on
zero while both ones of the short run disappear. The same failure makes a
global one-to-one pairing of ordered rising and falling edges invalid.

An independent bit-packed prefix calculation checked all widths and phases
directly in 99 cases near the crossover at cutoffs 8 through 18. It also checked
504 attaining adjacent placements in both branches at the six cutoffs
$3000,3001,3002,4095,4096,4097$.

The Lean cycle sweep passed 445 cutoff and budget combinations through $K=64$
and visited 551,017 relative-phase representatives across its cutoffs.
The targeted module built, and a direct downstream client checked both
outcomes of the order-eight certificate at $t=3$. The public declarations
use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

A pure column-majority test also loses the one-tick correction at $3\mid m$
because the majority word may have inadmissible width. The arithmetic in the
first branch treats the constrained majority explicitly. Using only one
shift for gap two can fall short of the needed separation near the crossover.
The disjoint comparison (2) fills that range.

Next, reduce the explicit cutoffs for the nonadjacent inequalities and their
small-order boundary cases. The finite certificate resolves individual
instances in the meantime. For smooth dynamics the next test is to bound the
same-tick displacement over the full proposed observation length and count the
clearance indices, including paths close to the cancellation collar.
