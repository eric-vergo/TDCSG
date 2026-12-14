# Stability of two marked radial count lists

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Use the saturated winding matrix of the [marked return guide](physics-marked-returns.md#one-record-three-measurements).
The two lists are $Y_p(M)$ and $Y_p(b)$ for the first $P$ physical
periods, with $1\le b\le M$. Each raw count has an independent
additive error in $[-\varepsilon,\varepsilon]$. The unknown profile
is real and the loss is its maximum absolute coordinate error.
The counts are sums over selected decorated returns. The geometric
identification uses the [written tangent coding](physics-tangent-spectrum.md#an-exact-subsystem-at-finite-width).
See the [independent review](referee-report-gates-fields.md).

## Periods and the optimal error

Let $O$ be the $2P$ by $M$ measurement matrix. Exact recovery
requires
$$
 P\ge\max(\lceil M/2\rceil,b).
$$
Subtracting the gated list from the unrestricted list leaves a
measurement supported on the first $M-b$ bins, since any omitted
predecessor $x>b$ on an allowed edge satisfies $i\le M-b$.
Consequently the rank is at most $P+\min(P,M-b)$. The necessary
period count and the literal interpretation of the measurement as
a sum over side records are checked in
[GateRecovery.lean](../../TDCSG/Physics/GateRecovery.lean).
The [kernel classification](physics-marked-returns.md#when-does-a-second-mark-recover-the-whole-profile)
gives sufficiency of $P=M$ when $2b-M\le2$ and excludes every
$P$ at larger widths. Exact finite checks below reach the lower
bound throughout their tested range.

For injective $O$, define
$$
 \kappa(O)=\max_{\|Ov\|_\infty\le1}\|v\|_\infty
       =\max_{1\le i\le M}\min_{O^\top a=e_i}\|a\|_1.
$$
The second equality is finite linear programming duality applied
coordinate by coordinate. Both extrema are attained. At observation
zero, $v$ and $-v$ with errors $-Ov$ and $Ov$ force error at least
$\|v\|_\infty$ for every reconstruction procedure. Conversely,
a minimizing dual vector for each coordinate gives a linear decoder
with error at most $\kappa(O)\varepsilon$ across the entire data
space. A nonzero kernel makes the error unbounded. The same certificate
works for nonnegative weights by translating the pair by a common
positive profile and translating the observations accordingly.

At $M=4$, $b=P=2$, the actual rows in order unrestricted then gated
are
$$
 O=\begin{pmatrix}
 13&9&5&1\\309&221&101&13\\8&8&5&1\\224&192&101&13
 \end{pmatrix}.
$$
The inverse absolute row sums are $1,3,79/18,125/18$. The profile
$(-1,3,-79/18,125/18)$ gives observations $(-1,1,1,-1)$ and attains
the bound. [GateRecoveryFour.lean](../../TDCSG/Physics/GateRecoveryFour.lean)
checks the matrix against the physical readout, the decoder and the
lower bound against every decoder. At the same period budget width
one has amplification $181/5$. Width three cannot identify four bins
in two periods. Four periods with the single anchored list have
amplification $127$ by the [one-bin inverse](physics-radial-scan.md#stability-for-raw-weighted-counts).

## A Green function for the two marks

Write $G_b(y)=\sum_{p\ge1}Y_p(b)y^{p-1}$, a rational function
with denominator $D(y)=\det(I-yA^2)$. Set $u=e^t$,
$y=-\tanh^2(t/2)$, $\gamma=y/(1+y)$, and
$l_i=u^i+u^{1-i}$. The following formula holds on every allowed
edge $i+x\le M+1$:
$$
 [A(I-yA^2)^{-1}]_{ix}
  =\frac{1}{1+y}\left(
    \frac{2\cosh((i-1/2)t)\cosh((x-1/2)t)}{\cosh(Mt)}
       -[i+x=M+1]\right).                                      \tag{1}
$$
To prove it, let $H=(4(A^2+I)^{-1}-4\gamma I)^{-1}$. The
[Green function for the tridiagonal inverse](physics-marked-returns.md#a-finite-green-function-for-1)
gives $H_{kx}=l_xr_k/W$ for $k\ge x$, where
$r_k=u^{M+1-k}-u^{k-M}$ and
$W=(u-u^{-1})(u^{M+1}+u^{1-M})$. The end conditions give
$H\mathbf 1=(2He_M-\mathbf 1)/(4\gamma)$.
Put $j=M+1-i$, so $j\ge x$. Since
$(1+y)(I-yA^2)^{-1}=I+4\gamma H$, its product on the left by
$A$, at entry $ix$, is
$$
 -[x=j]+\frac{l_x}{W}\left(4r_M-4\gamma
        \left(r_j+2\sum_{k>j}r_k\right)\right).
$$
Summing the two geometric progressions and using
$4\gamma=2-u-u^{-1}$ reduces the parentheses to
$(u-u^{-1})l_i$. This gives (1), including the removable case
$t=0$. Multiplying each entry by $w_i A_{xi}$ and summing over
$x\le b$ gives the rational function for the actual gated list.

At $y=-1$ the rational function has no pole. With $s=e^{-t}$,
$1+y=4s/(1+s)^2$. The hyperbolic quotient in (1) is
$$
 \frac{s^{M+1-i-x}+s^{M+i-x}+s^{M-i+x}+s^{M+i+x-1}}{1+s^{2M}}.
$$
The coefficient of $s$ after subtracting the saturation term gives,
for $M\ge2$,
$$
 G_b(-1)=\frac{w_M+[b=M]w_1}{4}
              +\frac12\sum_{i=\max(1,M-b)}^{M-1}w_i.            \tag{2}
$$
For $M=1$ the value is $w_1/2$.

The linear extrapolation to (2) from one list through $P=M$
has exact raw error amplification $M/2$ on arbitrary perturbed
count vectors. In fact let $D(y)=\sum_{j=0}^M d_j(-y)^j$ with
$d_j\ge0$. The numerator of $G_b$ has degree at most $M-1$.
Multiplication by $D$ and truncation gives the coefficient of
$Y_p(b)$ in $G_b(-r)$ as
$$
 (-r)^{p-1}\frac{\sum_{j=0}^{M-p}d_jr^j}{D(-r)}.
$$
Each coefficient has magnitude at most $r^{p-1}$ for $0\le r\le1$.
At $r=1$, summing their absolute values gives $M-\sum_j jd_j/D(-1)$.
The eigenvalues $x_j=\cot^2((2j+1)\pi/(4M))$ of $A^2$ come in
reciprocal pairs, so $\sum_j x_j/(1+x_j)=M/2$. Alternating raw
errors attain the bound. This controls the aggregate (2) for a fixed
aperture. If all apertures are measured, consecutive differences $G_b(-1)-G_{b-1}(-1)$ for $2\le b<M$
isolate bins $1,\ldots,M-2$ with amplification at most $2M$ each
after rescaling. At a fixed pair of apertures, full profile recovery
is a separate estimate.

## What adding late periods can achieve at fixed grid size

For distinct squared eigenvalues $x_j>0$, let $H_jw\in\mathbb R^2$
be the pair of modal coefficients, so the stacked reading at period
$p$ is $\sum_j x_j^{p-1}H_jw$. Call the modes with $x_j>1$
unstable, those with $x_j\le1$ stable, and put $U=\bigcap_{x_j>1}\ker H_j$. Assume the two lists
are jointly injective through $P=M$.

The minimax constants decrease with $P$ to
$$
 \max\{\|w\|_\infty:w\in U,\ \|O_p w\|_\infty\le1\text{ for every }p\ge1\},
$$
where $O_p$ here is the two-row reading at period $p$. The feasible
balls for $P\ge M$ are nested closed subsets of one compact set. A
bounded infinite sequence of readings forces the coefficients of
$x_j>1$ to vanish, by dividing by the largest such power and
iterating. Conversely every $w\in U$ has bounded readings,
so this limit is positive exactly when $U\ne0$.

If $U=0$, let $\rho>1$ be the largest eigenvalue threshold for
which the modes with $x_j\ge\rho$ are jointly injective. Then
$\kappa(O)=\Theta_M(\rho^{-P})$ as $P\to\infty$ for this aperture.
The last $M$ periods give a fixed Vandermonde matrix acting on
$x_j^{P-M}H_jw$. Bounded readings give a bound on every such vector
and hence on $w$ from modes with $x_j\ge\rho$. For the lower
bound choose a nonzero $w$ in the common kernel of the modes with
$x_j>\rho$ and scale it by a constant times $\rho^{-P}$.

At odd $M$ there are at most $M-1$ unstable scalar rows so every
injective aperture has a positive limiting error. At even
$M=2m$ and $b=m+1$, the modal differences still see at most
$m-1$ coordinates while the unrestricted list contributes at most
$m$ unstable rows. Hence this exceptional injective aperture also
has a positive floor. A quantitative bound follows from a unit
profile in $U$. For a stable mode set $\theta_j=(2j+1)\pi/(2M)$ and $c_i=\cos((i-1/2)\theta_j)$.
On $i\le M-b$, $|\sum_{x\le b} A_{xi}c_x|=|\sin(b\theta_j)/
\sin(\theta_j/2)|\le\sqrt2$. Beyond the prefix this sum is
$\lambda_j c_i$ of absolute value at most one. The eigenvector
normalization $M/2$ shows that each stable scalar modal coefficient
has magnitude at most $2\sqrt2$. Summing over the stable modes
bounds all the raw readings by $\sqrt2(M+1)$. This gives a floor
of at least $1/(\sqrt2(M+1))$ in both cases.

At $M=2,b=1$, the unstable eigenvector has both coordinates nonzero.
The union of its unrestricted row and gated row has rank two:
both rows have the same second entry, and their difference in the
first entry is a nonzero contribution from the second predecessor.
Thus $\rho=(1+\sqrt2)^2$ and the minimax error tends to zero
at the corresponding rate. In fact writing
$A^{2p-1}=\left(\begin{smallmatrix}a_p&c_p\\c_p&d_p\end{smallmatrix}\right)$,
the two period-$p$ rows are $(2a_p,c_p)$ and $(2a_p+c_p,c_p)$.
Their inverse gives upper amplification $(4a_p+c_p)/c_p^2$.
The profile
$$
 v=\left(-2/c_p,\ (4a_p+c_p)/c_p^2\right)
$$
attains it and satisfies all earlier constraints. In fact
$a_q=2c_q+d_q$ by commutation with $A$. The entries are
nonnegative, and $d_q\le c_q$ follows first at $q=1$ and then by
multiplying by $A^2$. Also $c_{q+1}=2a_q+c_q\ge5c_q$.
Both period-$q$ readings on $v$ are therefore bounded in absolute
value by $(c_q/c_p)(1+4|a_p/c_p-a_q/c_q|)\le1$ for $q<p$.
This gives exact amplification $9$ for $p=1$ and $53/25$ for $p=2$.

For general even $M$ and $b\le M/2$,
the rank of the unstable rows remains to be settled. The fixed-grid
result does not give a bound uniform in $M$ at $P=M$.

## Exact finite checks

Exact integer powers of $A$ and rational row reduction verify the
rank and the minimum common period count
$\max(\lceil M/2\rceil,b)$ at 98 injective apertures through $M=18$.
Equation (1) was checked against the inverse of $I-yA^2$ at
$s=1/2,1/3,2/3$ for $2\le M\le18$, giving 3417 entry checks.

For the noise calculations, build the rows as
$O_{(p,b),i}=\sum_{x\le b} A_{xi}(A^{2p-1})_{ix}$. For each
coordinate maximize $v_i$ subject to $-1\le Ov\le1$. Split
$v$ as a difference of nonnegative variables and start rational
simplex at the feasible slack basis with right-hand sides one.
Each coordinate maximum was checked with both a feasible profile and
a dual vector $a$ verifying $O^\top a=e_i$ and
$\|a\|_1=v_i$. The tests checked 328 such pairs through nine bins.
The table shows rounded values with $P=M$.
Width $\lfloor M/2\rfloor$ is used for the half aperture, and the
best width is optimized over every injective aperture of this grid.

| Bins | Width one | Half width | Best width | Optimal amplification |
|---:|---:|---:|---:|---:|
| 2 | 2.120 | 2.120 | 1 | 2.120 |
| 3 | 3.393 | 3.393 | 2 | 3.061 |
| 4 | 6.128 | 3.121 | 2 | 3.121 |
| 5 | 4.126 | 3.705 | 2 | 3.705 |
| 6 | 5.042 | 6.177 | 2 | 4.249 |
| 7 | 4.297 | 4.482 | 1 | 4.297 |
| 8 | 3.876 | 3.978 | 1 | 3.876 |
| 9 | 20.658 | 4.325 | 4 | 4.325 |

At the minimum common period budget, eight bins prefer width four
($12.246$) and nine bins prefer width four ($8.103$). Best widths
can depend on the period budget. These checks do not determine
whether the optimum at $P=M$ remains bounded by a polynomial in
$M$. The next test is to control the inverse on the unstable modes
uniformly and combine it with the reciprocal stable modes at the
same physical periods. For continuation, negative real resolvent
values already admit the stable transfer shown above, whereas
complex evaluation needs a separate bound on the denominator.

Rebuild the declarations from the repository root with

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 \
  lake build TDCSG.Physics.GateRecoveryFour
```

The rank sweep can be rerun with the Python standard library.
It should print `98 injective apertures`.

```sh
python3 - <<'PY'
from fractions import Fraction

def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, column)) for column in zip(*b)] for row in a]

def rank(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    pivots = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(pivots, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[i], rows[pivots] = rows[pivots], rows[i]
        pivot = rows[pivots]
        for i in range(pivots + 1, len(rows)):
            factor = rows[i][j] / pivot[j]
            rows[i] = [a - factor*b for a, b in zip(rows[i], pivot)]
        pivots += 1
    return pivots

checked = 0
for m in range(2, 19):
    edge = [[2 if i+j < m-1 else int(i+j == m-1) for j in range(m)] for i in range(m)]
    squared = multiply(edge, edge)
    power = edge
    scans = [[] for _ in range(m)]
    for _ in range(m):
        for b in range(1, m+1):
            scans[b-1].append([sum(edge[i][x]*power[i][x] for x in range(b)) for i in range(m)])
        power = multiply(squared, power)
    for b, scan in enumerate(scans, 1):
        identifiable = 2*b-m <= 2
        assert (rank(scans[-1] + scan) == m) == identifiable
        if identifiable:
            p = max((m+1)//2, b)
            assert rank(scans[-1][:p] + scan[:p]) == m
            checked += 1
print(checked, 'injective apertures')
PY
```

For the resolvent check, solve $(I-yA^2)R=I$ by rational elimination
at the three specified $s$ and compare every allowed entry of $AR$
with (1) in its rational form. For the noise sweep, use the same
rows at $P=\lceil M/2\rceil$ and $P=M$ for $2\le M\le9$. Skip
rank-deficient instances and check the primal and dual identities
above before rounding any value.
