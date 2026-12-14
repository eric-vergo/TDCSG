# What one signed cut recovers

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix $M\ge 1$ bins, $m=\lfloor M/2\rfloor$, a cut after bin $a\le m$,
$r=M+1-i$ and $\sigma=(-1)^{M+1}$. Use the
[signed transfer](physics-signed-edge.md#from-records-to-signs)
with the multiplicity of each edge $i\to r$ changed from one to
$1+\eta_i$. Only $\eta_i=-1,0,1$ are literal side selections.
Assume at most one nonzero change per noncentral pair and fix the
central change if there is a middle bin. Put the $m$ values
$\eta_i+\eta_r$ for $i\le m$ into two multisets $U,V$ according
as $i\le a$ or $i>a$, retaining zeros.

**The first $k$ physical totals and raw prefix counts determine
exactly $U,V$ if each contains at most $k$ nonzero entries.**
This extends the [single change](physics-marked-returns.md#one-changed-edge-gives-one-comparison-per-signed-cut).
Even weighting every visit to the prefix by the same variable
cannot distinguish positions within either block. For literal changes
two periods always suffice. For literal changes of one allowed sign
one period suffices.
[Independent review](referee-report-clock-multiset.md)

[SpinMultiset](../../TDCSG/Physics/SpinMultiset.lean) proves the local
elimination and block product. [SpinMultisetRecovery](../../TDCSG/Physics/SpinMultisetRecovery.lean)
proves the inverse for the resulting two-dimensional transfer polynomial.
The identification with the full determinant and trace data below is a
written proof. [SpinMultisetExamples](../../TDCSG/Physics/SpinMultisetExamples.lean)
checks full-matrix examples, a general obstruction and a directed readout.
All claims concern counts on the selected records. Experimental phase
readout needs the coherent comparison described in the signed guide.

## The determinant in two running sums

Let $B'$ denote the changed transfer and $B'(y)$ its version with the
first $a$ rows multiplied by $y$. Write $F(z,y)=\det(I-zB'(y))$.
Before eliminating the $i$th pair set $P=\sum_{j<i}x_j$,
$Q=\sum_{j\le r}x_j$, $x=x_i$, $w=x_r$, $b=\eta_i$, $g=\eta_r$,
$d=(-1)^i$ and $v=y$ for $i\le a$, $v=1$ otherwise.
The two homogeneous equations in $I-zB'(y)$ become
$$
 \begin{pmatrix}1&-zdv(b-1)\\-zd\sigma(1+g)&1\end{pmatrix}
 \binom{x}{w}=\binom{2zdvQ}{2zd\sigma P}.
$$
Set $t=\sigma vz^2$, $D=1-t(b-1)(1+g)$. The determinant of the
displayed matrix is $D$. By `pair_apply`,
$$
 D\binom{d(P+x)}{Q-w}
 =H_v(b,g)\binom{-dP}{Q},\qquad
 H_v(b,g)=\begin{pmatrix}
 -1+t(1-b)(1-g)&2zv\\
 2z\sigma&1-t(1+b)(1+g)
 \end{pmatrix}.
$$
The alternating sign multiplies only the first running sum. Start at
$(0,1)^\top$ and apply the **numerators** $H_v$ from outside in.
Write $\ell=(-1)^{m+1}$. Finish with the row
$$
 (\ell(1+cz),1-ez),\qquad
 (c,e)=
 \begin{cases}
 (0,0)&M=2m,\\
 (\ell(1-\eta_{m+1}),\ell(1+\eta_{m+1}))&M=2m+1.
 \end{cases}
$$
The scalar obtained is $F$. Indeed, adjoin $Q_0$ with last equation
$Q_0-\sum_j x_j=0$. Replace $Q$ by $Q_0$ minus the removed deep
coordinates using that equation, preserving the determinant. Eliminate
each pair using the displayed pivot, ordering equations and variables
together. Every pivot contributes $D$ and divides the running sums by
$D$, so the factors cancel in the final scalar. At even size the last
equation is $Q-P=0$. At odd size the middle variable $s$ satisfies
$s=z\ell(2P+(1+\eta_{m+1})s)$ and $Q-P=s$. Its pivot $1-ez$
likewise clears the denominator and gives the stated row
(`odd_endpoint`). All pivots are units near zero, so the identity
holds polynomially, including at their zeros.

Each $H_v$ is symmetric in the changes, even for reciprocal pairs
(`pair_swap`). If $bg=0$ it equals $H_v(0,0)-t(b+g)I$.
Thus each block with multiset $W$ gives
$$
 \sum_{j=0}^{|W|} e_j(W)(-t)^j H_v(0,0)^{|W|-j}
$$
by `block_eq`, where $e_j$ is the elementary symmetric function.
The two blocks need not commute with each other.

## Why physical periods suffice

Set $G=F(z,y)F(-z,y)=\det(I-z^2 B'(y)^2)$. Write $T_p$
for the trace of $(B')^{2p}$ and $L_p$ for its diagonal sum up to $a$.
With $\varepsilon^2=0$, formal differentiation gives
$$
 [z^{2p}]\log G(z,1+\varepsilon)=-T_p/p-2\varepsilon L_p.
$$
In fact $y$ marks visits at each of $2p$ cyclic starting positions,
all with the same trace contribution. Hence data through $p$ are
equivalent to the coefficients of $G(z,1+\varepsilon)$ through $2p$.

If two profiles agree on both lists of elementary symmetric functions
through $p-1$, the first possible coefficient difference in $G$ is
$$
 [z^{2p}]\Delta G =
 2(-\sigma)^p\big((1+p\varepsilon)\Delta e_p(U)+\Delta e_p(V)\big).
$$
Each shift costs $z^2$, and at zero the unperturbed factors fix the
second basis vector. This is `physical_diff`. The two components
determine the two differences. Induct and factor the monic polynomials
with roots $U,V$, using the sparsity bound for the remaining coefficients
(`physical_iff`). Equivalently, after subtracting the contributions
from earlier orders the new power sums enter $T_p$ with coefficient
$2\sigma^p$ for both blocks and $L_p$ with coefficient $\sigma^p$
for $U$ only, by Newton's identities. For literal changes the first
two power sums count additions minus deletions and additions plus
deletions.

For $k\ge1$ the bound is sharp for arbitrary real weights when one
block has room for $k$ changes. Perturb the constant term of a monic degree-$k$
polynomial with $k$ distinct nonzero real roots. Small perturbations
preserve a root in each of $k$ disjoint intervals avoiding zero by
opposite endpoint signs. The first $k-1$ elementary symmetric functions
agree, giving identical data through period $k-1$. For an unknown
middle multiplicity at odd size take $a=m$. Then
$\Delta T_1-2\Delta L_1=(1+\eta_{m+1})^2-1$ relative to the unchanged
grid. This determines the middle multiplicity if nonnegative.

## Reciprocal pairs and orientation

At $M=5,a=2$ the following entries are $(T_p,L_p)$ from the full matrix
(`reciprocal`, `reversal` and `cancellation`).

| Changes in bin order | Period one | Period two |
|---|---:|---:|
| $(1,0,0,0,1)$ | $(3,1)$ | $(35,17)$ |
| $(0,1,0,1,0)$ | $(3,1)$ | $(3,1)$ |
| $(1,1,0,0,0)$ or $(1,0,0,1,0)$ | $(1,0)$ | $(17,8)$ |
| $(1,-1,0,0,0)$ | $(-3,-2)$ | $(9,4)$ |
| $(0,0,0,0,0)$ | $(-3,-2)$ | $(5,2)$ |

Reciprocal changes can expose depth. They can also hide multiplicity
entirely. For $M\ge2$ with $\eta_M=-1$ the last row is zero, so any change in
$\eta_1$ disappears from every diagonal at every power (`deleted_last`).

Arbitrary independent row weights still leave the two directions
indistinguishable. In the ungauged elimination replace $zdv,zd\sigma$
by arbitrary $E,R$ and $t$ by $ER$. Both diagonal entries remain
symmetric in $b,g$, and the off-diagonal entries $2E,-2R$ are
unchanged. In contrast the **ordered** four bins $(i,r,1,1)$ give
$$
 B'_{ir}B'_{r1}B'_{11}B'_{1i}=8\sigma(1+\eta_i),\qquad 1<i<M.
$$
This is `ordered_four`, including the middle loop. For $M\ge2$ the
endpoint pair is special. Every closed bin word uses $1\to M$ and $M\to1$
equally often since bin $M$ has no other neighbor. Even ordered bin
words see only the product of those two side counts.

## Locating separated changes

With the total multiset known, a cut returns the multiset to its left.
For an interval of $n$ slots containing a known multiset $W$ including
zeros, the optimal worst-case number of adaptive cuts is zero if all
entries agree. Otherwise it satisfies
$$
 C(W)=1+\min_{1\le j<n}\ \max_{\substack{U\subseteq W\\ |U|=j}}
       \big(C(U)+C(W\setminus U)\big).
$$
Here inclusion and subtraction respect multiplicities. After the
first cut, each further cut queries just one subinterval after removing
the known contribution of the other. Adversaries in the two intervals
can independently force their respective costs, even under interleaving.
This proves the recurrence and gives an optimal strategy.

For $q$ nonzero changes in $m$ slots with $1\le q\le m/2$ the cost
is $q\log_2(m/q)+O(q)$. Bisect occupied intervals, querying at most
$\min(2^j,q)$ cuts at level $j$. Conversely give one prescribed
nonzero change to each of $q$ disjoint blocks of $\lfloor m/q\rfloor$
slots. Each cut now has at most two answers. Fixed cuts require all
$m-1$ boundaries whenever the multiset is nonconstant, since two
unequal entries could be swapped across any missing boundary.
These costs count distinct cuts supplied with sufficient periods.
