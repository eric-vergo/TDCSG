# Two signed orbit determinants and a common Dirichlet series

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A pair of histories grows by an integer factor $n$ between successive
markers. The same replacement raises a phase to the $n$th power.
This gives an example where the time $\log n$ and the arithmetic
operation have one source. **The choice of replacement is additional
structure.** Neither the original disk letters nor the logistic twists
specify that choice.

Here is the result of the **written argument**. Let $b=2$ on the two
strips and $b=3$ on the full shrinking layer. For a Dirichlet character
$\chi$ modulo $q$, put $P_b e_r=e_{br\bmod q}$ on the $q$ residues.
Use the primitive orbit product with relative spin described below.
Including both sides, its value in the domain of absolute convergence is

$$
 D_{b,\chi}(s)=
 \left((1-b^{1-s})\,
       \frac{\det(I-b^{-s}P_b)}{1-b^{-s}}\,L(s,\chi)\right)^2.
$$

The quotient of finite polynomials is itself a polynomial in $b^{-s}$,
with no zeros for $\Re s>0$. The two bases give entire regularizations
of the same scalar series. Their elementary factors allow recovery of
its meromorphic continuation. No assertion about location of zeros
follows. A signed readout modulo three gives a real zero off the
critical line with the same two regularizations.

**Evidence.** The [rim coding](smoothing-rim.md) and
[analytic path criteria](holonomy-word-atlas.md) are Lean theorems.
The [loop-history results](holonomy-loop-growth.md) verify the sharp
words, block exponents, letter stretch and phase power law.
The [scalar continuation](holonomy-periodic-series.md) is a Lean
theorem for every periodic complex coefficient sequence, including
the residue at one and the criterion for continuation along paths.
The primitive product, its identification with the signed determinant
and the operator arguments below are written proofs. The
[executable](../../scripts/physics/OrbitDeterminants.lean) checks finite
instances using exact arithmetic in Lean with `Std`.

![Two sharp loops, their seventh powers and the fifth-root action](../figures/physics/10-orbit-determinants.svg)

## 1. From winding to a signed alphabet

Use centers $0,1$, radius one, a positive integer order $p$ and positive
squared-radius logistic twists with $0<h\le1/100$. A word of $2p$
letters at zero followed by $2p$ at one acts by $T^2$ with

$$
 Tz=1-\exp(2\pi i F(x))z,\qquad
 x=(|z|^2-1)/h,\qquad F(x)=2/(1+e^x).
$$

Indeed the coordinate change $Cz=1-z$ conjugates the first block to
the second. Its linear part is $-1$, preserving rotation orientation.
By [`conjugacy`](../../TDCSG/Smoothing/RimTopology.lean) the two-sided
survivor $|x|\le3$ at every half step is the shift of legal winding
paths. The [angle bounds](../../TDCSG/Smoothing/RimBounds.lean) and
winding equation give $|F-m|<5/12$ for the integer winding $m$.
The ratio of the lift $\exp(\pi i F)$ to the shortest rotation lift
$\exp(\pi i(F-m))$ is therefore $(-1)^m$. Take the two comparisons
separately and multiply them. This observable depends on a reference
path and differs from the derivative of a radial twist.

An upper same-side step has windings $1,2$ in the low and high
bands, respectively. A lower one has $0,1$. Write $E,O$ for the
even and odd choices and $X$ for the side change of winding one.
In binary keep only $E,O$. In ternary keep all three. Read pairs
in chronological order.

| Pair | Projected symbol | Ending side | Relative sign |
| --- | --- | --- | --- |
| $EE,OO$ | digits $0,1$ respectively | same | $+$ |
| $EO,OE$ | markers $2,3$ respectively | same | $-$ |
| $XX$ | digit $2$ | same | $+$ |
| $EX,OX,XE,XO$ | digit $0$ | opposite | $-,+,-,+$ |

The first bit is winding parity, so on the upper strip it interchanges
the two band names. [`unique_periodic_seed` and `card_strip_fixed`](../../TDCSG/Smoothing/RimPeriodic.lean)
give the periodic lifts on the strips and $2\cdot4^j$ fixed seeds
of the $j$th iterate. On the whole layer the two-sided conjugacy gives
the written count $\operatorname{tr}\left(\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)^{2j}\right)
=9^j+1$, with the trace taken **after** the power. For constant time
and trivial phase the signed half-step matrix is
$\left(\begin{smallmatrix}0&-1\\-1&0\end{smallmatrix}\right)$.
Thus every signed full-layer word trace is two.

For a closed walk with a distinguished starting time, toggle $E,O$
at the first pair that changes sides. This pairs all such walks
with opposite signs and the same projected symbols. The toggle can
change least period. Apply it to pointed traces including powers,
before recovering a determinant. The remaining walks give two
copies of the indicated digit and marker system.

## 2. Two histories and one observer

We now pass from the smooth symbol source to a separate sharp
experiment. In coordinates $-1,1$ start at zero. Use the inverse of
each clockwise [generator](../../TDCSG/Basic.lean), hence a positive
angle. Five consecutive letters at one center describe either

$$
 A(t)=-1+e^{2\pi i t},\qquad B(t)=1-e^{2\pi i t},\qquad 0\le t\le1.
$$

Every test has distance one, strictly legal at each $r>1$. Interpolate
by the indicated circular arcs. Replacing each arc by its chord
preserves both windings since its circular segment misses the center
(angle $2\pi/5<\pi$) and the other center lies outside its unit disk.
Both words act by the identity after the fifth turn. Along these paths
the normalized germ of $(1+z)^\alpha(1-z)^\beta$ at zero with real
exponents has respective multipliers $e^{2\pi i\alpha},e^{2\pi i\beta}$.
For instance on $A$ the second argument $1-z$ stays in the open right
half-plane and $1+z$ makes a full positive turn. Thus the multipliers
range over the two circles independently.

Use positive concatenation of complete loops. Write $t$ for a marker
label in $\{2,3\}$ and $j$ for a digit in $\{0,\dots,b-1\}$.

| Base | Initial registers | Read | Digit update | Marker update |
| --- | --- | --- | --- | --- |
| 2 | $(U,V)=(A,B)$ | $U,V$ | $(U,V^2U^j)$ | $(V,V^t)$ |
| 3 | $(U,Z)=(A,B)$ | $U,V=UZ$ | $(U,Z^3U^j)$ | $(V,V^{t-1})$ |

In ternary the initial phases are those of $A,AB$, still independent
since the original second phase is their quotient. In either case the
phase pair of the readings changes by the following monomials, with
$c=2(b-2)$.

$$
 D_j(x,y)=(x,y^b x^{j-c}),\qquad M_t(x,y)=(y,y^t).
$$

In particular, the negative exponent in ternary requires no backwards
traversal of a history. Phases commute, words need not. A marker makes
the two readings literal powers of the preceding $V$. If they are
$V,V^n$ in terms of that original history, a digit replaces $n$ by
$bn+j-c$. Each complete block, from a marker up to the next marker
excluded, thus ends with $V^n$. The children of the roots $2,3$ and
of all later integers form disjoint consecutive intervals covering
all integers from four on. In binary one appends digits to $n$,
in ternary to $n-1$. This enumerates $n\ge2$ once each, after side
cancellation. The plate uses marker three followed by digit one or
zero, respectively.

On the angular tangent line $(u,1)$ the digit stretch in the second
coordinate is $\lambda=b+(j-c)u$, and the new ratio is $u/\lambda$.
A marker gives $\lambda=t$ and ratio $1/t$. These are also the exact
length rules for $u=|U|/|V|$, counting letters. Binary starts at
$u=1$, entering $[0,1/2]$ in one step. Ternary starts at $1/2$.
Thereafter $2\le\lambda\le3$ and the ratio derivative is at most
$b/\lambda^2\le3/4$. On a bi-infinite path the past selects a unique
ratio by contraction. An all-digit past gives zero. Use $\log\lambda$
as the clock. Marked blocks have total $\log n$ and unmarked cycles
of length $j$ have total $j\log b$. The latter use the limiting ratio,
since a finite positive initial register need not have ratio zero.
Every length-$j$ cycle therefore has integer weight at least $2^j$.

The transfer between the models is precisely the table in §1 followed
by these substitutions. It forgets the smooth position and collapses
some symbols. Powering histories acts on characters. On a cover
$w^q=z$ a single loop translates the exponents on the fiber over one.
A power map multiplies exponents and fixes the root one, hence can
equal such a translation only when $n\equiv1\bmod q$. The reset
also loses a coordinate, as witnessed by the Laurent relation
$Y-X^t$ on its image.

## 3. Torsion sectors and the finite factors

Fix a primitive $q$th root $\xi$. Use the states
$(\xi^a,\xi^{ar})$ with $a$ a unit and $r$ an arbitrary residue.
Drop outputs whose first coordinate loses exact order. After a
marker both coordinates are powers of its input $y$, so a lost order
cannot return. The pushforward on

$$
 e_r^\chi=\sum_{a\text{ unit}}\overline{\chi(a)}
             [(\xi^a,\xi^{ar})]
$$

acts by $D_j e_r=e_{br+j-c}$ and $M_t e_r=\chi(r)e_t$.
Changing the summation index to $ar$ gives the displayed sign of the
character exponent. A nonunit $r$ gives zero at a marker. For $q=1$
the sole residue is a unit. Spin is separate. We can also replace
$\chi(r)$ in the marker rule by any periodic readout $a(r)$ with
$a(1)=1$, now without claiming a character realization.

Use $[m][n]=[mn]$, a length variable $u$ independent of the earlier
ratio, and $X=u[b]$. A primitive physical cycle $\gamma$ of length
$j$ and integer weight $n$ contributes

$$
 \det(I-\epsilon_\gamma u^j[n]T_\gamma),
$$

where $\epsilon_\gamma$ is the spin product and $T_\gamma$ is the
chronological product of the residue maps. For the negative logarithm,
a repetition $k$ contributes $\epsilon_\gamma^k u^{jk}[n^k]
\operatorname{tr}(T_\gamma^k)/k$. Equivalently sum over pointed
closed paths of length $jk$ and divide by $jk$, since that primitive
orbit supplies $j$ different starting positions. This justifies the
toggle of §1 coefficientwise.

**Unmarked paths.** For $m=b^j$, the $m$ possible digit strings send
$r$ to $mr+v$ with $v$ running from $0$ to $m-1$ or from $1-m$
to $0$. A fixed point exists precisely when $g=\gcd(m-1,q)$ divides
$v$, and then there are $g$ choices. The trace is $m-1+g$.
As $\operatorname{tr}(P_b^j)=g$, the determinant per surviving copy is

$$
 (1-bX)\frac{\det(I-XP_b)}{1-X}.
$$

Each directed cycle of the pure power map contributes $1-X^\ell$
for its length $\ell$, and transient vertices contribute one.
The fixed residue zero supplies the divisor. At $q=5$, both bases
give one fixed point and one four-cycle. Thus each sector has
unmarked factor $(1-bX)(1-X^4)$. A marker reading a multiple of five
still vanishes even for the principal character modulo five.
Replacing just that marked series by the $q=1$ series restores the
missing Euler factor at five. No identification with an ideal count
is needed here.

**Marked paths.** Take the trace starting at a marker. The reset
makes the product rank at most one, and closure forces the incoming
residue to equal the last block exponent modulo $q$. Thus the trace
is the product of the readings on the blocks. Let
$R=\sum_{n\ge2}a(n)u^{\ell_b(n)}[n]$ with $\ell_b(n)$ the unique
block length. The negative logarithm of the marked product per copy
is $\sum_{k\ge1}(-1)^k R^k/k=-\log(1+R)$. Indeed cutting a primitive
marked necklace at its markers gives a primitive block necklace
and conversely. A rotation preserving the symbols preserves marker
positions. A $d$-fold repeat of a primitive list of $k/d$ blocks
has $k/d$ distinct block starts, producing the factor $1/d$.
Consequently the marked factor is $1+R$.

These are formal identities with finite support per length. With
$u=1$ and $[n]=n^{-s}$, absolute convergence for characters and
bounded-by-one controls follows for $\sigma=\Re s>\log_2 9$ in both
models by the path counts and $n\ge2^j$. In binary one can instead
use $\zeta(\sigma)<2$ and $\sigma>1$ by summing absolute block
weights and the unmarked geometric series separately. This yields
the stated determinant. For $q=1$ the coefficient at $[n]$ per copy
is $1-b\mathbf1_{b\mid n}$, in particular alternating in binary.

**Unsigned control at $q=1$.** Binary gives $(1-2X)(1-R)$ per side.
For ternary the side swap has eigenvalues $\pm1$. The projected
digit zero now has weights $1\pm4$, with other digits and markers
of weight one. If $z(n)$ counts zero digits after the leading ternary
digit of $n-1$, the two factors to multiply are

$$
 (1-(3\pm4)X)
 \left(1-\sum_{n\ge2}(1\pm4)^{z(n)}u^{\ell_3(n)}[n]\right).
$$

The extra weight on digit zero changes the residue transfer matrix
for $q>1$. This unsigned calculation uses only the one-state model.

## 4. Continuing the regularized series

The [Lean construction](holonomy-periodic-series.md) proves the
scalar continuation below, using a mean value estimate and exact
agreement of overlapping finite-difference charts. The
[truncation theorem](../../TDCSG/Continuation/PeriodicSeriesTail.lean)
proves the pointwise estimate below. A compact set admits the stated
uniform bound by bounding the prefactor and real parts there.

Let $a$ be any periodic readout above. Set $Q=bq$ and
$c_0(n)=a(n)-b\mathbf1_{b\mid n}a(n/b)$ with the second term
interpreted as zero away from multiples. This has mean zero over
$Q$ entries. Write $H_b(s)=\sum c_0(n)n^{-s}$ initially for
$\Re s>1$. Recursively choose the unique mean-zero periodic sequence
$c_j$ with $c_j(n)-c_j(n-1)=c_{j-1}(n)$. Summing within a period
and subtracting the mean gives $\|c_j\|_\infty\le2Q\|c_{j-1}\|_\infty$.

Put $f_s(n)=n^{-s}$ and $\Delta f(n)=f(n)-f(n+1)$. Repeated summation
by parts, initially in the absolute half-plane, gives

$$
 H_b(s)=-\sum_{j=1}^k c_j(0)\Delta^{j-1} f_s(1)
         +\sum_{n\ge1}c_k(n)\Delta^k f_s(n).
$$

The negative boundary term comes from shifting the sum starting at one.
By integrating the derivative $k$ times over a unit cube,
$\Delta^k f_s(n)$ is $s(s+1)\cdots(s+k-1)$ times the integral of
$(n+t_1+\cdots+t_k)^{-s-k}$. For $\sigma>1-k$ the tail after $N$
is bounded by

$$
 (2Q)^k\|c_0\|_\infty
 |s(s+1)\cdots(s+k-1)|\frac{N^{1-\sigma-k}}{\sigma+k-1}.
$$

For $N\ge1$ this bound is uniform on every compact subset after taking
the maximum of the prefactor and using the minimum of $\sigma$ in
both the exponent and denominator. The charts are holomorphic
and agree by uniqueness on the intersections. Thus $H_b$ is entire.
The entire expression for the full determinant is the square of
$H_b$ times the square of the remaining finite polynomial.

On $\Re s>1$ we have
$H_b=(1-b^{1-s})\sum a(n)n^{-s}$. Hence
$(1-3^{1-s})H_2=(1-2^{1-s})H_3$ everywhere. The denominators vanish
together only at one, since no positive powers of two and three
coincide. Their quotients therefore agree and cover the punctured
plane. At one the $k=1$ summation by parts formula agrees with
the ordinary sum by bounded partial sums. Truncating it at $bN$ gives

$$
 \sum_{n=1}^{bN}c_0(n)/n=\sum_{N<n\le bN} a(n)/n
       \longrightarrow \operatorname{mean}(a)\log b.
$$

Indeed the centered sequence contributes $O(1/N)$. The denominator
has derivative $\log b$ at one, so the residue is $\operatorname{mean}(a)$.
A nonprincipal character has sum zero by multiplication by a unit
on which its value differs from one. Its quotient extends holomorphically
there. For other readouts this same criterion decides removability.

These formulas give single-valued continuation along every complex path
in the holomorphic domain. In particular, restrict a continued function
to open disks about points of a path and take the germs of that function.
These supply a lift, with its original germ on returning. The verified
[residue](../../TDCSG/Continuation/Residue.lean) and
[word transport](../../TDCSG/Continuation/WordAtlas.lean) criteria
translate such lifts to algebraic chart data. A nonremovable pole
excludes a lift through the pole by uniqueness up to first contact.
The estimates above supply the analytic input. They provide no extension
of absolute convergence for the primitive orbit product itself.

**Control.** Start with a primitive third root. After powering by $n$
read $-1$ at unity and $+1$ otherwise. This is a matrix coefficient on
the full three-state space, using the initial basis vector and a signed
linear functional. The marked series is

$$
 2L(s,\chi_{0,3})-\zeta(s)=(1-2\cdot3^{-s})\zeta(s).
$$

It has a real zero at $\log 2/\log 3$, strictly between $1/2$ and one.
Yet $a(9)=-1\ne a(3)^2$, excluding any one-dimensional power
representation. In a multi-block trace the prescribed marker rule
reads each block separately. This operation requires a reset, since
a single reading on the product exponent need not agree.

## 5. An operator test and a distinction between the bases

Let $C_b(n)=\{bn-c,\ldots,bn+b-1-c\}$. On sequences indexed by $n\ge2$
use the Banach space $f(n)=g(n\bmod q)+h(n)$ with norm
$\|g\|_\infty+\sup n|h(n)|$. The decomposition is unique by the
limit on each residue class. Put

$$
 B_{b,s}f(n)=\sum_{m\in C_b(n)}(m/n)^{-s}f(m),\quad
 \ell_s f=2^{-s}f(2)+3^{-s}f(3),\quad T_{b,s}=B_{b,s}-a\,\ell_s.
$$

The restriction $u=1/n$, residue $r=n\bmod q$, is preserved by each
projected symbol. Digit stretches are $m/n$ and markers reset to
the two roots. The operator uses functions on the states, dual to
the earlier weighted pushforward.

On remainders $B_{b,s}^k$ sums over $b^k$ distinct descendants with
telescoped weights $(m/n)^{-s}$. Since $m\ge b^k n/2$, its norm is
at most $2^{1+\sigma}b^{-k\sigma}$ for $\sigma>0$. On periodic inputs
the operator is $b^{-s}A_b$ modulo remainders, with
$A_b g(r)=\sum_{j=0}^{b-1}g(br+j-c)$. The error is $O_s(1/n)$ by
the derivative bound on $[2,3]$. The same bound holds locally
uniformly for the first two $s$-derivatives, giving holomorphy in
operator norm by Taylor's formula.

For the quotient, $A_b^k g$ sums $b^k$ consecutive periodic entries.
Splitting into complete periods and a final fragment shows

$$
 \|A_b^k g-b^k\operatorname{mean}(g)\|_\infty\le2q\|g\|_\infty.
$$

Thus an eigenvector with eigenvalue of modulus greater than one
must be constant by comparing its values at any two residues. Its
eigenvalue is $b$. A direct forward difference of $A_b g$ would
retain a sum of $b$ jumps. The complete-period argument avoids
discarding those terms. Solve on the finite quotient first and use
the Neumann series on remainders. This gives $R_b=(I-B_{b,s})^{-1}$
for $\Re s>0$ except possibly where $b^{1-s}=1$.

For $\sigma>1$ the iterates on bounded functions have norm at most
$2^\sigma b^{k(1-\sigma)}$. Iterating $F_b=R_b a=a+B_{b,s}F_b$
and evaluating at the roots counts each integer $n\ge2$ once.
Thus $1+\ell_sF_b=\sum_{n\ge1}a(n)n^{-s}$. Analytic uniqueness and
§4 extend this identity wherever the indicated inverse exists in the
punctured right half-plane. In the open strip the kernel of $I-T_{b,s}$
is zero unless this scalar vanishes. At such a zero it is precisely
the line through $F_b$, since $f=-F_b\ell_s f$. Elsewhere the inverse
is

$$
 R_b-\frac{F_b\ell_s R_b}{1+\ell_s F_b}.
$$

At a zero the numerator applied to $a$ equals $-F_b\ne0$.
The pole order therefore equals the scalar zero multiplicity.
The kernel dimension does not determine that order.

**The two responses differ.** For $\gcd(q,6)=1$ and $0<\sigma<1$,
$F_2$ and $F_3$ cannot coincide, even when their scalar readings
agree. Otherwise their common periodic part $g$ would satisfy
$2^{-s}A_2g=3^{-s}A_3g$. Taking means forces mean zero since
$A_b$ multiplies the mean by $b$ and $2^{1-\sigma}\ne3^{1-\sigma}$.
Write $g(r)=H(r+1)-H(r)$ with $H$ periodic, unique up to constants.
Telescoping gives

$$
 A_b g(r)=H(b(r+1)-c)-H(br-c).
$$

Hence on this space $A_b$ is conjugate to pullback by $r\mapsto br-c$
on periodic primitives modulo constants. Both maps are permutations
under our coprimality hypothesis. Both preserve the norm of the
centered primitive in $\ell^2$. Equality of the scaled images would
force $g=0$ since $2^{-\sigma}\ne3^{-\sigma}$. But the quotient
equation $g-b^{-s}A_b g=a$ then contradicts $a(1)=1$.

**Dependence on the norm.** On square-summable remainders
Cauchy–Schwarz and disjoint descendant sets give
$\|B_{b,s}^k\|\le 2^\sigma b^{k(1/2-\sigma)}$. For $\sigma=1/2$
a homogeneous solution $h=B_{b,s}h$ still vanishes by applying this
bound to the tail containing the descendants. For $0<\sigma<1/2$
put $v(n)=n^{-s}h(n)$, give two siblings values $1,-1$ and split
each value equally among its children forever. Set all remaining
entries to zero. Both roots vanish and $h=B_{b,s}h=T_{b,s}h$.
The squared norm at depth $k$ below the siblings is
$O(b^{k(2\sigma-1)})$. Disjoint subtrees supply infinitely many
independent solutions. This boundary at one half applies also to
the control in §4. These parameter-dependent operators give no
self-adjoint spectral interpretation of zeros.

## 6. Reproduction and next tests

From a trusted checkout using the project toolchain, run

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/OrbitDeterminants.lean
```

The computation uses both starting sides. Counts below retain only
paths within the weight limit. The depth cutoff follows from the lower
bound $2^j$ on weight. The script checks the untruncated fixed counts
and spin sums at each depth before restricting by weight.

| Base | Maximum weight | Maximum length | Pointed closed paths | Primitive cycles |
| --- | ---: | ---: | ---: | ---: |
| 2 | 256 | 8 | 22,224 | 3,504 |
| 3 | 81 | 6 | 16,004 | 3,556 |

1. Enumerate the raw half steps, tracking signs, starting sides and
   windings. Pick the strict least rotation of each primitive path
   with the side recorded at every word boundary. Independently
   recover blocks by reversing the integer child rule. Compare literal
   strings of inverse generator letters to powers of the original
   history and check the exact stretch at each step. This checks the
   symbolic winding table and substitutions, with the geometry supplied
   by the separate results above.
2. Push Fourier vectors on pairs of residues through the monomials.
   Compare with the sector rule on every basis vector and symbol for
   $q=1$, the nonprincipal character modulo three, its imprimitive
   lift to six, and all four characters modulo five with $\chi(2)=i^k$.
   Use Gaussian integer arithmetic. Test the signed modulus-three
   control as a general readout only. Run unsigned tests at $q=1$.
3. For each primitive orbit find all directed cycles of its residue
   return map and multiply in their factors by descending degree.
   Compare the marked and unmarked arrays separately with §3 at every
   pair $(j,n)$ in the box. Independently accumulate the pointed
   traces, including repetitions. Their product with the determinant
   must equal $-u\,\partial D/\partial u$.
4. At $u=1$ test the logarithmic derivative for signed characters.
   For the full two-copy determinant, the coefficient at $p^k$ in
   $-D'/D$ is
   $2(\chi(p^k)-\mathbf1_{p=b}(b^k-1+\gcd(b^k-1,q)))\log p$.
   Other coefficients vanish. Check after multiplying by $D$, using
   integer valuations for the separate $\log p$ components.
5. At $s=0,-1,\ldots,-8$ evaluate the finite boundary sums from §4
   with $k=1-s$ and integral scaling by $Q^k$. Compare the two
   quotients by cross multiplication. Check $\zeta(-1)=-1/12$
   and the separate modulus-three identity at those arguments.

The next formal targets are the pointed side involution, the finite
residue trace and the primitive block correspondence with powers.
An independent analytic target is a numerical implementation of
the certified truncation estimate. For a geometric test, change the
digit assigned to only one of $EX,OX$.
The toggle then fails to preserve the observer. Compare the first
changed coefficient with the unsigned control to measure how much
of the arithmetic depends on the chosen projection.
