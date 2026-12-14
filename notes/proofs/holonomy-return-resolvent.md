# From marked returns to a periodic Dirichlet germ

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**Four bins and a quarter cut give a completely multiplicative sequence
without supplying character weights.** The choice of variable matters.
The marked counts begin $6,148,\ldots$ in the even half-step variable.
A rational change of variable and expansion at a different point give
the coefficients $1,0,1,0,-1,0,-1,0,\ldots$ starting at index one.
The Dirichlet series of those coefficients continues along every complex
path from the absolute half-plane.

## 1. Which disk records enter?

The [geometric coding](physics-marked-returns.md#one-record-three-measurements)
selects a family in the saturated tangent subsystem.
Lean gives a [unique boxed physical lift](smoothing-tangent.md) for each
closed side-decorated record of positive even length. With $M=n+1$
bins numbered from one, their multiplicities are
$A_{ij}=2[i+j<M+1]+[i+j=M+1]$. The matrix is `RadialScan.edge` with
indices shifted down by one. A physical period has two half-steps.
For a cut $0\le a\le M$ set $b_i=[i\le a]-a/M$.
The existing [record count](../../TDCSG/Physics/DyadicReturn.lean)
`recordMoment_eq_sum` gives $\Delta_{2p}=\sum_i b_i(A^{2p})_{ii}$
for closed records with a marked start. The term at $p=0$ vanishes.

## 2. The finite inverse and the return germ

Use $y=-((w-1)/(w+1))^2$ and $v=w^2$. In characteristic zero
[`reading_eq`](../../TDCSG/Continuation/ReturnResolvent.lean) proves

$$
 1+4\sum_i b_i [(I-yA^2)^{-1}]_{ii}
 = P_a(v) = \frac{v^a+v^{M-a}}{1+v^M}
 \qquad (w+1\ne0,\ 1+v^M\ne0).
$$

Here is the [Green matrix](../../TDCSG/Continuation/ReturnResolventGreen.lean)
proof. Write $B$ for the integer tridiagonal matrix satisfying
$(I+A^2)B=4I$ in [RadialScan](../../TDCSG/Physics/RadialScan.lean).
Set $g(d)=w^d-w^{2M-d}$ and $G_{ij}=g(|i-j|)+g(i+j-1)$.
The second summand imposes $G_{0j}=G_{1j}$, while
$g(2M-d)=-g(d)$ gives $G_{M+1,j}=-G_{Mj}$. Away from the source
$(1+w^2)g(d)=w(g(d-1)+g(d+1))$. The jump at the source gives

$$
 (wB+(w-1)^2I)G=(1-w^2)(1+v^M)I.
$$

This is a polynomial identity over any commutative ring. Multiplying
$(I-yA^2)B$ out gives $4(wB+(w-1)^2I)/(w+1)^2$. On the diagonal
$G_{ii}=1-v^M+w(v^{i-1}-v^{M-i})$. Centering kills the constant
part. Multiplication by $v-1$ turns the remaining difference of
powers into the successive difference of $v^i+v^{M-i}$ times $w$.
The cut sum telescopes. The proof handles $w=1$ directly and $w=0$
by the inverse $B/4$. At $M=1$ both boundary corrections act on the
same row. The two endpoint cuts have zero weights and read one.
The Cayley parameter requires $w+1\ne0$. If $w+1\ne0$ but
$1+v^M=0$, the first column of $G$ gives a nonzero kernel vector
for $wB+(w-1)^2I$. Its first entry is $(w+1)^2/w$.
Since $B$ is invertible, the original matrix is singular at such a
point, even when the scalar quotient for a particular cut cancels.

In [`eventually_hasSum_even`](../../TDCSG/Continuation/ReturnResolventSeries.lean)
the choice $w=(1+iz)/(1-iz)$ makes $y=z^2$. Near $z=0$ the matrix
geometric series converges, giving
$1+4\sum_{p\ge0}\Delta_{2p}z^{2p}=P_a(v)$. This identifies the germ
at $v=1$. For coefficient extraction use the same rational function
at $v=0$. No convergence claim about the original matrix series at
that second point is needed.

## 3. Read coefficients, then form the Dirichlet series

At $M=4,a=1$, multiplying by $1-v^8$ gives $v+v^3-v^5-v^7$.
`modEight_numerator`, `modEight_one` and `modEight_mul` check the
numerator, normalization and complete multiplicativity by reduction
to the eight residues. The table $c$ has mean zero. For $|v|<1$,
`quarter_cut` identifies the finite inverse reading with
$\sum_{k\ge0}c(k)v^k$. It also proves ordinary summation of
$\sum_{k\ge1}c(k)k^{-s}$ for $\Re s>1$ and a lift of its germ along
any path from that half-plane, including a path ending at one.

The [two-shift construction](../../TDCSG/Continuation/ReturnResolventShifts.lean)
handles arbitrary periods. For $\zeta$ primitive of order $2M$ put
$r=\zeta^a$, $t=\zeta^{M-a}$, $P_\pm=P_a(\zeta^{\pm1}v)$.
For $0<a<M$, $2a\ne M$, `residue_eq` gives

$$
 \frac{rP_++tP_-}{r^2-t^2}=\frac{v^a}{1-v^M}.
$$

Indeed $\zeta^M=-1$ and the two numerators have coefficient rows
$(r,t)$ and $(-t,-r)$. Primitivity separates $2a$ and $2(M-a)$.
At the midpoint use $P_+/(2r)$. Each evaluation uses the actual
inverse at a square root of the shifted variable, always with cut
$\min(a,M-a)$. The rational identity makes the root choice immaterial. Both
evaluations are in the open unit disk, so no analytic choice of square
root along a path is needed. The primitive root is a common choice
that makes $\zeta^M=-1$ and the noncentral pair determinants nonzero.
For a single pair those two conditions suffice.

For any supplied $M$-periodic $c$ with $c(0)=0$,
`two_shift_continuation` sums these readings with weights $c(a)$
to obtain the power series on $|v|<1$. The vanishing zero residue
is needed for this menu: each interior cut contributes only its two
nonzero residues. To include the missing class in a series starting at
index one, add $c(0)v^M/(1-v^M)$ separately. The same table enters the
[periodic continuation theorem](holonomy-periodic-series.md).
A lift exists exactly when the mean is zero or the entire path
avoids one. The passage $v^k\mapsto k^{-s}$ for $k\ge1$ acts on
coefficients. A Mellin integral would be separate analytic processing.
No spectral identification of zeros follows.

## Reproduce

The [examples](../../TDCSG/Continuation/ReturnResolventExamples.lean)
test the rational value $68/257$ at $w=1/2$, exceptional inputs,
a midpoint and a reflected cut, and two tables giving
different outcomes on every path from two to one.
[Independent review](referee-report-resolvent-selector.md) checks
both hypotheses of the shift construction and an interior visit to one.
Build the examples with

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG.Continuation.ReturnResolventExamples
```
