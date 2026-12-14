# What a marked disk return can distinguish

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Allow one more side of a trajectory on either of two edges. At eight
winding bins, the **signed quarter counts agree for every period**.
The second unsigned totals already distinguish the two changes.
Restore the original edges and that same quarter cut gives exact
Dirichlet values from just four bins. For an unknown radial profile,
one extra mark can recover every weight, with a sharp penalty for noise.

![The two possible side changes and what survives a quarter cut](../figures/physics/13-marked-returns.svg)

The arguments here are written proofs. Lean proves the underlying
[decorated path count and anchor recovery](physics-radial-scan.md),
[unsigned doubling and formal inverse](physics-dyadic-return.md),
[signed transfer powers](physics-signed-edge.md) and
[continuation theorem for periodic series](holonomy-periodic-series.md).
The [exact experiment](../../scripts/MarkedReturns.lean) checks finite
examples. The correspondence with geometric trajectories uses the
[written tangent coding](physics-tangent-spectrum.md#an-exact-subsystem-at-finite-width).

## One record, three measurements

Place the centres at zero and one. Use identical squared-radius logistic
profiles $x_h(r)=(1+\exp((r^2-1/4)/h))^{-1}$ with
$N=M+2$, $M\ge1$ and $0<h\le 1/(4096N^3)$. Turn about zero by
$Nx_h(|z|)$ revolutions, then exchange centres by $z\mapsto1-z$.
Two such steps make the physical word, one block per centre in order.
At each block start read the band $|Nx_h-i|\le1/4$ and the side of
the real axis in these coordinates. At odd steps the physical distance
is to one and the upper side in the record is the physical lower side.

Keep both source sides on $i+j<M+1$, only the upper on $i+j=M+1$
and neither elsewhere, including on the closing edge. Hence
$$
 A_{ij}=2[i+j<M+1]+[i+j=M+1],\qquad 1\le i,j\le M .
$$
A physical period $p$ uses $2p$ edges. Each closed record with a marked
start specifies one selected fixed point, including repeats of shorter
periods. Selecting this family requires tests around the whole orbit.
All comparisons below concern this family, with explicit changes where
indicated. Counting all isolated points of the plane is a different problem.

1. **Mark one bin.** A cut after $a$ has centered physical count
   $\Delta_{2p}=\sum_{i\le a}(A^{2p})_{ii}-(a/M)\operatorname{tr} A^{2p}$.
   It is a radial comparison $x_h<(a+1/2)/N$ on the selected bands.
   At $a=M/4$ this is exactly $x_h<1/4$.
2. **Retain the winding signs.** Replace $A$ by $B_{ij}=(-1)^i A_{ij}$.
   The sign compares each lifted block to the shortest turn with the
   same endpoints. One can compute it from the record. A spin experiment
   would require a coherent reference with the other phases matched.
3. **Mark two consecutive bins.** Weight the second bin $i$ by $w_i$
   and admit only first bins $x\le b$. Record
   $Y_p(b)=\sum_{i=1}^M\sum_{x=1}^b w_i A_{xi}(A^{2p-1})_{ix}$.
   Use raw counts here.
   $Y_p(M)$ is the one-site measurement without centering.

## The quarter cut at two resolutions

Write $E_{M,a}(z)=\sum_{p\ge1}\Delta_{2p}z^{2p}$.
The finite identity behind the comparison is
$$
 1+4E_{M,a}(z)=\frac{\cos((M-2a)t)}{\cos(Mt)}
   =P_a(v)=\frac{v^a+v^{M-a}}{1+v^M},\qquad
 t=2\arctan z,\quad v=\left(\frac{1+iz}{1-iz}\right)^2.       \tag{1}
$$
In particular $E_{M,M/4}(\tan(u/(2M)))=(\cos(u/2)/\cos u-1)/4$.
The raw counts vary considerably.

| Bins | Cut | $\Delta_2$ | $\Delta_4$ | $\Delta_6$ | $[u^2]$ | $[u^4]$ | $[u^6]$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 6 | 148 | 3730 | $3/32$ | $19/512$ | $307/20480$ |
| 8 | 2 | 24 | 2416 | 248264 | $3/32$ | $19/512$ | $307/20480$ |

For example the second calibrated coefficient is
$(\Delta_4+2\Delta_2/3)/(2M)^4$. The [continuum trace calculation](physics-dyadic-return.md#from-one-finite-system-to-the-continuum)
identifies these coefficients for $p\ge1$ as
$$
 C_{2p}=\frac{(2/\pi)^{2p}}{\pi\sqrt2} L(2p+1,\chi_{-8}).
$$
Thus the four-bin cut gives $3\pi^3/(64\sqrt2)$ and
$19\pi^5/(4096\sqrt2)$ at arguments three and five. The signs of
$\chi_{-8}$ are $+,+,-,-$ on residues $1,3,5,7$ modulo eight and
zero on evens. The arithmetic normalization uses the tangent clock.
The even values of $\chi_8$ in the same calibration use the auxiliary
odd half-steps.

### A finite Green function for (1)

Here is a derivation independent of the continuum spectrum. Use a
rational indeterminate $w$, $y=-((w-1)/(w+1))^2$,
$\gamma=y/(1+y)$ and $v=w^2$. The
[tridiagonal inverse](physics-radial-scan.md#finite-algebra)
$Q=4(A^2+I)^{-1}$ acts by $2x_j-x_{j-1}-x_{j+1}$ with
$x_0=x_1$ and $x_{M+1}=-x_M$. Put $T=Q-4\gamma I$.
Since $2-4\gamma=w+w^{-1}$, the left and right homogeneous solutions
$$
 l_j=w^j+w^{1-j},\qquad r_j=w^{M+1-j}-w^{j-M}
$$
satisfy the respective end conditions. At every $k$ the jump is
$l_{k+1}r_k-l_k r_{k+1}=W=(w-w^{-1})(w^{M+1}+w^{1-M})$.
Applying $T$ to each column now gives
$$
 (T^{-1})_{jk}=l_{\min(j,k)}r_{\max(j,k)}/W,\qquad
 (I-yA^2)^{-1}=\frac{I+4\gamma T^{-1}}{1+y}.
$$
In $l_jr_j$ the variable part $w^{M+2-2j}-w^{2j-M}$ is antisymmetric
under $j\mapsto M+1-j$. Subtracting the mean diagonal therefore leaves
this part times $4\gamma/((1+y)W)$, which is
$(P_j(v)-P_{j-1}(v))/4$ after cancellation. Sum to $a$ and use
$P_0=1$. Substituting $w=(1+iz)/(1-iz)$ gives $y=z^2$.
The cancellation precedes evaluation at the removable singularity $w=1$.

### Which scale and cut were observed?

For $k\ge1$ integral, $S_k(z)=\tan(k\arctan z)$ is rational by
expanding $(1+iz)^k$. It sends $v$ to $v^k$, so
$$
 E_{kM,ka}=E_{M,a}\circ S_k .
$$
Centered prefix weights span the zero-sum profiles by successive
differences. The same law holds for such profiles copied onto all
$k$ children. The [Lean doubling theorem](../../TDCSG/Physics/DyadicReturnSeries.lean)
also covers odd degrees at $k=2$.

For $0<a<M$ set $x=a(M-a)$ and $S=M^2+x$. Expansion gives
$$
 \Delta_2=2x,\qquad \Delta_4=4x(2S-1)/3 .
$$
These determine $M$ and $\{a,M-a\}$. Consequently agreement after
substitution through degree four already certifies the claimed integer
subdivision for single interior cuts up to reflection. In degree two
alone $(7,1)$ and $(5,2)$ agree. Endpoint cuts vanish identically.

Even with one unknown nonzero common gain $g$, three physical periods
suffice. Let $c_j=[t^j]gE_{M,a}(\tan(t/2))$. Then
$$
 (c_2,c_4,c_6)=g\left(\frac x2,\frac{xS}6,
              \frac{x(3M^2 S+x^2)}{45}\right).
$$
Compute $S=3c_4/c_2$, $T=45c_6/(2c_2)$. Since $x\le S/5$,
$4T-3S^2=(3S-2x)^2$ fixes $x$ by the positive root.
Now $M=\sqrt{S-x}$, the smaller cut is
$(M-\sqrt{M^2-4x})/2$, and $g=2c_2/x$. This assumes the
prescribed centering was performed before gain was applied.
Two periods can fail even at integral sizes. Triples $(M,a,g)$
equal to $(13,5,13)$ and $(14,1,40)$ both give raw gained moments
$1040,289120$, then respectively $79162928$ and $90624560$.

## Even physical returns give the full Dirichlet family

For fixed $M$ the denominator $\det(I-z^2 A^2)$ is known and has
degree $M$ in $z^2$. Multiplication by it recovers the numerator from
the first $M$ positive moments and the constant. Even if only the degree
bounds are known, two candidates agreeing through $2M$ positive moments
agree identically by cross multiplication. The following operations
are on those exact rational functions.
The [finite resolvent proof](holonomy-return-resolvent.md) verifies
the rational identity in Lean, connects it to the even counting
germ, and implements the fixed pair of primitive shifts. The
geometric coding, angular estimates, and Mellin integral here have
written proofs.

For $1\le a<M/2$, $X=e^{-x}$, $x>0$, and an odd integer $u$, put
$\xi=e^{i\pi/M}$ and $\alpha=u\pi a/M$. Provided both divisors are
nonzero, (1) gives
$$
 \frac{P_a(\xi^u X)+P_a(\xi^{-u} X)}{2\cos\alpha}
       =\frac{X^a-X^{M-a}}{1-X^M},\qquad
 \frac{P_a(\xi^u X)-P_a(\xi^{-u} X)}{2i\sin\alpha}
       =\frac{X^a+X^{M-a}}{1-X^M}.                           \tag{2}
$$
Use $u=1$ for all pairs initially. For even $M$ at the midpoint
$P_{M/2}(\xi X)/(2i)=X^{M/2}/(1-X^M)$. From $v=1$, first move
radially inward and then turn. All poles are avoided, and inversion of
the Cayley square gives the same answer for either root since
$P_a(v)=P_a(1/v)$. The two monomials in a pair now separate.
Each pair is necessary under these shifts and linear combinations
at fixed $M$, by disjoint residue support. This spans the periodic
sequences vanishing at residue zero. Add $X^M/(1-X^M)$ separately
for the remaining residue.

For a character $\chi$ modulo $M>2$, weight the unit pairs by $\chi(a)$
using the difference for odd characters and the sum for even ones.
Modulo two use the midpoint. This gives
$$
 H_\chi(x)=\sum_{n\ge1}\chi(n)e^{-nx},\qquad
 \int_0^\infty x^{s-1}H_\chi(x)\,dx=\Gamma(s)L(s,\chi),
 \qquad \Re s>1.
$$
Absolute convergence justifies the integral. The odd indicator yields
$(1-2^{-s})\zeta(s)$, with division interpreted meromorphically.
The [periodic continuation theorem](holonomy-periodic-series.md)
applies once the coefficients are identified. Their mean is the
residue at one, also the coefficient of $1/x$ in the exponential sum
near zero. The shifts in (2) are algebraic over a cyclotomic
field. The final character weights, exponential and Mellin integral
are supplied by the observer. This construction makes no spectral
identification of zeros.

### Angular resolution

The two evaluations mix the two residue series by the matrix with
rows $(e^{i\alpha},-e^{-i\alpha})$ and
$(e^{-i\alpha},-e^{i\alpha})$. Its singular values are
$2|\sin\alpha|,2|\cos\alpha|$ by sums and differences.
At the quarter cut with $u=1$ the first monomial receives the two
mixing phases $\pm\pi/4$, giving condition number one. The worst
noncentral pair at $u=1$ has condition number of order $M$.

For odd symmetric shifts as in (2), a menu of **order $\log M$ pairs**
suffices to keep this number at most $1+\sqrt2$ for every noncentral
cut, choosing one pair per cut. Set
$y=\min(a/M,1/2-a/M)$. For $y\ge1/8$ take $u=1$. Otherwise choose
the least $j$ with $2^j y\ge1/8$, then $u=2^j+1$ gives
$uy\in[1/8,3/8]$. Reflection about $1/2$ interchanges absolute sine
and cosine for odd $u$. Thus the ratio is at most
$\cot(\pi/8)=1+\sqrt2$. Since $y\ge1/(2M)$ this uses only
logarithmically many choices. At $a/M=1/8$ every odd symmetric choice
attains that bound.

Conversely take $k$ choices $u_1,\dots,u_k$. Place the
$1+\lfloor(M-1)/2\rfloor$ vectors $n(u_1,\ldots,u_k)/M$ modulo one,
starting at $n=0$, in $9^k$ half-open cubes of side $1/9$. A collision
gives a noncentral difference $a$ for which all $au_j/M$ are within
$1/9$ of integers. Every ratio then exceeds the target. This proves
the matching lower order. For any fixed finite target one can use a
sufficiently fine fixed grid instead.

For unrestricted pairs of rotation angles $\theta_1,\theta_2$ the parity
of $M$ matters. Clear the known denominators. Row $j$ is then
$(e^{ia\theta_j},e^{i(M-a)\theta_j})$. Removing row and column phases
gives singular values $2|\cos\beta|,2|\sin\beta|$ with
$\beta=(M/2-a)(\theta_1-\theta_2)/2$. For **even** $M$ the integer
$M/2-a$ ranges from one to $M/2-1$. Apply the same pigeonhole proof
to the normalized differences $(\theta_1-\theta_2)/(2\pi)$, using
the collision distance as $M/2-a$. For **odd** $M$, angles zero and
$\pi$ suffice for every pair. The cleared rows are $(1,1)$ and
$((-1)^a,-(-1)^a)$, giving condition number one. The two denominators
here are different, $1+X^M$ and $1-X^M$.

These bounds concern only the two-by-two linear system.
They give no error control for rational extrapolation from noisy counts.

## Which unshifted cuts are characters?

Before any angular shift, (1) has integer powers of $v$. In particular
$$
 P_1(e^{-x})\big|_{M=4}=\frac{\cosh x}{\cosh(2x)}
      =\sum_{n\ge1}\chi_{-8}(n)e^{-nx}.
$$
Here no character weights have been supplied. For even $M$, the
[odd half-step formula](physics-dyadic-return.md#finite-trigonometric-form)
at the complementary cut $M/2-a$, multiplied by $4/i$, gives
$Q_a(v)=(v^a-v^{M-a})/(1+v^M)$ for $1\le a\le M/2$.
At four bins this gives $\sinh x/\cosh(2x)$ and $\chi_8$. For odd
$M$ the analogous powers are half-integral and are excluded here.

Normalize one nonzero series at $v^1$. Up to reflection this requires
$a=1$. If its coefficients are completely multiplicative, every unit
modulo $2M$ has nonzero coefficient since some power is one modulo
$2M$. Units reduce onto the units modulo $M$ (choose an odd lift),
where only $\pm1$ occur. Thus $\varphi(M)\le2$, forcing
$M=2,3,4,6$ by the prime-power formula. For odd $M$, even a linear
combination of the $P_a$ fails. Its coefficients satisfy
$c_{n+M}=-c_n$. Comparing $c_{2(1+M)}$ with $c_2$ forces $c_2=0$,
contradicting $c_{1+M}=-1$ since $1+M$ is even. Expanding the
remaining fractions gives exactly

| $M$ | Physical even part | Auxiliary odd part |
|---:|---|---|
| 2 | $P_1/2$ gives $\chi_{-4}$ | $Q_1=0$ |
| 4 | $P_1$ gives $\chi_{-8}$ | $Q_1$ gives $\chi_8$ |
| 6 | $P_1$ gives $\chi_{-4}$ restricted to units modulo 12 | $Q_1$ gives $\chi_{12}$ |

For even $M$ the two sectors together span precisely the anti-periodic
sequences with $c_0=0$ by taking sums and differences on each pair.
A Dirichlet character modulo $2M$ belongs exactly when
$\chi(1+M)=-1$, since $n(1+M)\equiv n+M$ for odd $n$ and the even
coefficients vanish. This is failure to factor through the unit group
modulo $M$, whose reduction kernel is $\{1,1+M\}$. Thus all primitive
characters of conductor divisible by four occur. Odd characters have
$c_{M-a}=c_a$ and need only physical periods. Even ones use $Q_a$.
Equation (2) removes that parity restriction.

## One changed edge gives one comparison per signed cut

At even $M$ the [signed count formula](physics-signed-edge.md#from-records-to-signs)
gives total $M$ and centered prefix $2p[a\text{ odd}]$ at physical
period $p$. In particular doubling four bins to eight takes the
signed quarter count from $2p$ to zero. For an unsigned quarter cut
the first physical count instead quadruples. We now ask whether a
change to the side rule can be located by recording many periods.

Change the multiplicity of **one directed edge** $i\to r=M+1-i$
by $\eta\ne0$ with $i\ne r$. Literal addition or deletion of one side
gives $\eta=1$ or $-1$. Let $s=\min(i,r)$, $t=\max(i,r)$,
$d_j=(-1)^j$, $\sigma=(-1)^{M+1}$ and $B'=B+\eta d_i e_i e_r^\top$.
For a fixed $a$, the entire sequence of signed prefix counts depends
on the location only through
$$
                             s\le \min(a,M-a).                \tag{3}
$$
In fact the first period already gives this comparison given the total.
The signed total changes by $2\sigma\eta$ and the raw prefix by
$\sigma\eta([s\le a]+[t\le a])$, from the diagonal of $(B')^2-B^2$.
For $a\le M/2$ the bracket sum is the indicator of (3), and for
$a>M/2$ it is two minus that indicator.

Here is why longer periods add no location information. Write
$c=2z^2/(1+z)$, $D=1+\sigma z^2$. The
[signed resolvent](physics-signed-edge.md#separated-changes-and-physical-periods)
is $R=(I-zB)^{-1}=(I+zB-c d\mathbf1^\top)/D$.
A rank-one update changes diagonal $j$ by
$$
 \frac{z\eta d_i R_{ji}R_{rj}}{1-z\eta d_i R_{ri}},\qquad
 d_i R_{ri}=\sigma(z-c)/D .
$$
Put $h_k(j)=2[j<k]+[j=k]$. Direct multiplication gives
$$
 D^2 d_i R_{ji}R_{rj}=\sigma\left(
   (z-c)[j\in\{s,t\}]+d_j(zh_s(j)-c)(zh_t(j)-c)\right).
$$
Now $h_s h_t=2h_s$. Also $\sum_{j\le a}d_j h_k(j)$ is $-1$ when
$a\ge k$ and $2\sum_{j\le a}d_j$ otherwise. Thus the prefix uses
only the two endpoint comparisons, which together reduce to (3).
This holds coefficientwise, before restricting to physical periods.
The total carries no position information, so centering preserves
the same conclusion.

For $M\ge2$ there are $m=\lfloor M/2\rfloor$ possible values of $s$.
With the total known, the optimal worst-case number of adaptive
cuts is $\lceil\log_2 m\rceil$, attained by binary search. Each comparison has
at most two outcomes. Fixed cuts partition the ordered candidates
into at most one more interval than their number, so exactly $m-1$
are necessary and sufficient. Orientation is invisible even with
every cut. In contrast the second **unsigned** total changes by
$$
 4\eta(4M-3+8(s-1)(M-s))+2\eta^2
$$
by the [unsigned expansion](physics-signed-edge.md#separated-changes-and-physical-periods).
This separates all depths for known nonzero $\eta$, also determined
by the first unsigned change $2\eta$. At eight bins adding a side
at depth one or two gives signed centered quarter change $-1/2$ at
period one and identical responses thereafter. Unsigned changes at
period two are $118$ and $310$. Several separated changes still give
a position-independent signed total by the determinant formula in the
same guide. For several changes, a [single cut](physics-spin-multiset.md)
recovers two multisets of weights. Even all cuts miss the directions.

## When does a second mark recover the whole profile?

Take real $w$ and the two lists $Y_p(M),Y_p(b)$ for $1\le p\le M$.
Put $L=M-b$ with $1\le b\le M$. Their joint kernel consists
**exactly of symmetric zero-sum profiles supported on**
$L+1,\ldots,b$, allowing an empty interval. Its dimension is
$\max(0,\lceil(2b-M)/2\rceil-1)$. Thus recovery is exact for
$2b-M\le2$. At eight bins the joint ranks as $b$ increases are
$8,8,8,8,8,7,6,5$. For $b=6$ an invisible profile is
$(0,0,1,-1,-1,1,0,0)$.

### Proof on the half-grid

For each $0\le k<M$ write $\theta=(2k+1)\pi/(2M)$,
$c_i=\cos((i-1/2)\theta)$ and
$\lambda_k=(-1)^k\cot(\theta/2)$. These are eigenvectors of $A$
of squared norm $M/2$, with distinct nonzero squared eigenvalues.
The unrestricted list separates the modal sums $\sum_i w_i c_i^2$
by a Vandermonde matrix. Summing over modes gives zero mean for
a null profile. The [odd cosine basis](physics-radial-scan.md#one-site-blindness-and-the-continuum)
then gives exactly $w_i=w_{M+1-i}$.

Subtract the gated list from the full one. For $i>L$ every predecessor
already has $x\le b$. Separate the factors $\lambda_k^{2p-1}$ as
before. Vanishing means
$$
 0=\sum_{i=1}^L w_i c_i\left(\lambda_k c_i-2\sum_{x=1}^b c_x\right).
$$
Multiply by $2(-1)^k\sin(\theta/2)$. The factor on $w_i$ becomes
$(1+\cos((2i-1)\theta))\cos(\theta/2)-2\cos(L\theta)c_i$.
Expand in $\cos((j+1/2)\theta)$ for $0\le j<2M$. If $L>0$ the
coefficients for $0\le j<2L$ are
$$
 q_j=[j=0]\sum_{i=1}^Lw_i+\tfrac12 w_{\lfloor j/2\rfloor+1}-g_j,
 \qquad g_j=w_{|j+1/2-L|+1/2},
$$
and the rest are zero. Reflection $j\mapsto 2M-1-j$ negates each
cosine on this grid. The first $M$ columns are invertible by the
orthogonal eigenvectors above. Hence $q_j=q_{2M-1-j}$.

* For $0<L\le b$ each $q_j=0$. Every $|g_j|$ with $j>0$ is at most
  half the maximum of $|w_i|$ over $i\le L$. The same holds at zero
  since $g_0=g_{2L-1}$. These entries cover the whole prefix, forcing
  it to vanish.
* For $L>b$, $q_j=0$ for $0\le j<2b$. On $2b\le j<2L$ the
  half-weight terms at reflected indices agree by symmetry of $w$.
  Thus $g_j=g_{2M-1-j}=g_{j-2b}$, the last equality by reflection
  about $L-1/2$. The maximum occurs among the first $2b$ entries.
  All except possibly entry zero are bounded by half that maximum.
  But $g_0=g_{2L-1}$ reduces to an odd index modulo $2b$, giving
  the same bound at zero.

Reflect to finish. For $L=0$ the lists coincide. Conversely the gate
changes no terms on the claimed support. Counting reflection pairs
and a possible singleton, then imposing the sum, gives the dimension.
The multiplicity **one** on the saturation line matters in this proof.

### A fixed aperture in the continuum

Let $K(t,x)=[t+x<1]$ on the unit interval. For bounded measurable $w$
measure, at every $p\ge1$,
$$
 Y_p(b)=\int_0^1 w(t)\int_0^b K(t,x) K^{2p-1}(x,t)\,dx\,dt,
 \qquad 0<b\le1,
$$
where powers mean iterated kernels. Now use $Y_p(1)$ and $Y_p(b)$.
They determine $w$ almost everywhere exactly for $b\le1/2$.
Above one half the kernel consists of symmetric mean-zero profiles
supported in $[1-b,b]$. A single gated list always has an
infinite-dimensional kernel.

Indeed set $L=1-b$, $\omega_j=(j+1/2)\pi$ for $j\ge0$. The
[triangle modes](physics-dyadic-return.md#from-one-finite-system-to-the-continuum)
are $\sqrt2\cos(\omega_j t)$ with eigenvalues $(-1)^j/\omega_j$.
Integrating each mode in $x$ supplies the factor
$\sin(\omega_j\min(b,1-t))/\omega_j$. The kernel expansion in
$L^2$ may be paired with the bounded integrand, and these integrated
terms are absolutely summable even for $p=1$. Successively dividing
by the largest remaining squared eigenvalue to the power $p$ and
taking the limit separates every mode. For the full list the null
conditions are $\int w+\int w(t)\cos(2\omega_jt)\,dt=0$.
The high-frequency limit gives zero mean. Cosine completeness
then gives reflection symmetry.

For the gated list multiply out the cosines using
$\sin(\omega_j b)=(-1)^j\cos(\omega_j L)$. After removing
nonzero mode factors, the null conditions are
$$
 \int_L^1w(t)\,dt+\int_0^2 h(u)\cos(\omega_j u)\,du=0,\qquad
 h(u)=\begin{cases}
 w(|u-L|)&0<u<2L,\\
 w(u/2)/2&2L<u<2.
 \end{cases}
$$
The high-frequency limit again kills the constant. The odd cosine
modes on $[0,2]$ now give $h(2-u)=h(u)$ almost everywhere.
The first piece also has $h(2L-u)=h(u)$, hence $h(u+2b)=h(u)$
on $(0,2L)$. Equivalently take a $2b$-periodic function even about
$L$ with zero mean on a period and undo the two pieces. The period
integral over $[2L,2]$ equals $\int_L^1 w$. This proves the assertion
about a single gate.

Impose unrestricted symmetry as well. For $0<t<\min(b,L)$,
$$
 h(L+t)=w(t)=w(1-t)=2h(2-2t)=2h(2t).
$$
If $b\le1/2$, the left argument covers a half-period from a symmetry
axis and the last a full period. Their essential suprema in absolute
value force $h=0$. If $1/2<b<1$, this says $w(t)=2w(|2t-L|)$ on
$(0,L)$. The map $t\mapsto|2t-L|$ preserves Lebesgue measure there,
forcing $w=0$ on that interval. Reflect to finish. On the remaining
support every allowed predecessor passes the gate. At $b=1$ only
the unrestricted test remains.

### Noise at the narrowest finite gate

For $b=1$ just the gated list suffices. The [sharp raw-count bound](physics-radial-scan.md#stability-for-raw-weighted-counts)
gives the inverse norm $2\cdot4^{M-1}-1$ in maximum absolute
coordinate error. Alternating errors attain it. Refining four bins to
eight raises the amplification from $127$ to $32767$. In particular
the same quarter moments after calibration coexist with very different
errors for reconstructing an arbitrary profile. The norm concerns the
single anchored inverse. With the full list available as well, the best
achievable error follows from a [two-list optimization](physics-gate-recovery.md).
At four bins using two periods, width two costs $125/18$ and width
one costs $181/5$ in the same units. Normalizing by period
or sampling random returns also changes the noise model.

## What transfers to other boundary problems?

A boundary observation needs a specified set of paths, a rule for
marking them, and a description of the information discarded. Even
the word “angle” can refer to different measurements. For a selected
point $X+iY$, the [circle bounds](physics-tangent-spectrum.md#uniform-bounds-on-all-the-boxes)
give $1/3\le X\le2/3$ and $|Y|\ge\sqrt{h/(2N)}$. In radians the
absolute angle at zero is at least
$\arctan((3/2)\sqrt{h/(2N)})$. Angular errors below this preserve the
side, assuming the band and centre are correct. This is a geometric
clearance. The angles in (2) are choices in evaluating a rational
function after the records have been counted.

The same distinctions suggest concrete tests across the disk models.

| Direction | Result and next test |
|---|---|
| 1. [Fivefold zooms](walls-zoom-scale.md) | For seed zero at radius $R+\epsilon$ above the first threshold, Lean gives finite-depth freezing and a tangent exit. The written construction places the first global change at depth of order $\epsilon^{-1/2}$, with oscillating scaled depth, and the first nonzero point in the shrinking central patch at order $\epsilon^{-1}$. Fix a spatial crop and extraction rule before comparing prescribed Penrose patches with competing selections. |
| 2. [Radial scans](physics-radial-scan.md) | Lean proves exact anchored recovery when two is invertible. The aperture and error arguments above concern real data. The [width comparison](physics-gate-recovery.md#exact-finite-checks) depends on the number of periods. Test the optimum as the grid grows. |
| 3. [Tensor geometry](tensor-laminar.md) | Lean gives one summand with simultaneous rank bounds for nested or disjoint cuts of a shared target, and a crossing obstruction even at zero error. Prefixes here are nested, but our rank is the dimension of a linear measurement. Test the tensor theorem on the amplitude array of closed paths with nested sets of **sites**. |
| 4. [Quantum recovery](physics-record-radius.md) | In the commuting record model the optimal worst squared entanglement fidelity is the best common squared fidelity to the lost states. The channel argument is written. Lean proves the center criterion and two-use trine bounds, $1/2$ for repetition and $1/4$ for all nine letters. Test coherent side erasure with a specified preparation, beyond classical recovery of a label. |
| 5. [Overlapping records](physics-record-holonomy.md) | Pairwise decoder rotations can be incompatible. Lean proves a positive loss from the pairwise prediction $109/135$ in a three-letter model. After passing to nonorthogonal readings, compare three bins jointly before inferring a decoder from two-bin tests. |
| 6. [Spin](physics-spin-multiset.md) | Independent row weights miss orientation even with reciprocal changes. Lean proves that four ordered bins distinguish interior directions. Test how much bin resolution the ordered observation needs. |
| 7. [Arithmetic spectra](physics-return-clock.md) | Lean proves unsigned doubling and single-cut rigidity for an exact analytic clock. The two-angle reconstruction uses even physical periods. Bound the error of the full map from measured moments to residue series on a compact part of $0<X<1$. |
| 8. [Smooth escape](smoothing-escape.md) | For finite hard orbits with a positive weighted gap $D$ away from noncentral rim tests, Lean gives $h\log L_h\to D$ for the shortest exit from sufficiently small fixed neighborhoods. Tangency can have zero gap. Test which signs remain measurable as the geometric clearance shrinks. |
| 9. [Frame thresholds](critical-frame-rate.md) | At order seven the finite frame approximation to the first radius has a Lean upper error bound of order $k^{-1/16}$ and a written improvement to $k^{-1/8}$. The index counts affine frames, which may agree at a seed. Compare frame and endpoint observations before inferring a rate for another threshold. Algebraicity of the limit remains open. |
| 10. [Analytic continuation](holonomy-jet-obstruction.md) | Lean gives finite tests excluding polynomial differential relations via independent changes of derivative data on loops. The detuned application is written. The rational cuts above are single-valued. Test branch separation on the detuned germs before applying such a criterion. |

## Reproduce the experiment

From the repository root run

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/MarkedReturns.lean --check
```

The [Std script](../../scripts/MarkedReturns.lean) uses integer matrix
powers, rational elimination and truncated series. It computes
$\tan(ct)$ from $f'=c(1+f^2)$ and $\tan(c\arctan t)$ from
$(1+t^2)f'=c(1+f^2)$, both with $f(0)=0$.

* For all interior cuts through 16 bins, check (1) through degree 12
  by multiplying by the cosine denominator and recover two trial
  gains. Check refinements by factors two through four with final
  size at most 16 and compare the four quarter cuts.
* Check the angle menu by modular arithmetic for 992 pairs through
  modulus 64, including opposite rotations at odd sizes. Check all
  gate widths through 12 bins, invert each
  one-bin anchor and replay the alternating worst-case errors.
* For 2 through 12 bins, insert and remove one side on every
  noncentral directed saturation edge. Compare signed prefixes within
  each class in (3) for eight physical periods and check the two
  unsigned differences.
* Compare [plate 13](../figures/physics/13-marked-returns.svg) byte
  for byte. Omit `--check` to regenerate it.

These tests use finite record matrices. They neither simulate disk
trajectories nor numerically integrate an $L$-function.
