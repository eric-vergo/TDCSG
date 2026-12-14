# Rigidity from a regular chord grid and one mean

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**Theorem.** Let $N\ge3$ and let $X$ consist of $N$ distinct points of
the real Euclidean plane. Write $D(P,Q)=|P-Q|^2$. Suppose
$$
 D(P,Q)\in\{d_j=2-2\cos(2\pi j/N):0\le j\le\lfloor N/2\rfloor\},
 \qquad \frac1{N^2}\sum_{P,Q\in X}D(P,Q)=2.
$$
Then $X$ is a regular $N$-gon of circumradius one, up to Euclidean
isometry. Conversely every such polygon satisfies both tests.

The mean includes the diagonal. Equivalently the root mean square
radius about the centroid is one. The tests use only the unordered
histogram of distances and the site count. They prescribe the allowed
values, with no assumption on their multiplicities.

This is a written proof with a finite computational part. The argument
below covers all odd orders and reduces the even orders to
$$
 4,6,8,10,12,18,24,30,60.
$$
The [finite check](walls-chord-grid-finite.md) covers this list and
also $14,16,36,42$. The reduction below does not use its computations
at those four orders.

## Odd orders

Use $\mathbb E$ for uniform averaging and let $Z,W$ be independent
samples from the sites after subtracting the centroid, in complex
notation. Then $\mathbb E D=2\mathbb E|Z|^2$, so $\mathbb E|Z|^2=1$.
For $T_j(\cos\theta)=\cos(j\theta)$ we have
$$
 \mathbb E T_2(1-D/2)
 =\operatorname{Var}(|Z|^2)+|\mathbb E Z^2|^2.
$$
Indeed expanding $D=|Z|^2+|W|^2-Z\overline W-\overline ZW$ gives
$\mathbb E D^2=2\mathbb E|Z|^4+4+2|\mathbb E Z^2|^2$.

Write $\zeta=\exp(2\pi i/N)$. For odd $N$ the field automorphism
$\zeta\mapsto\zeta^2$ sends each $1-d_j/2$ to $T_2(1-d_j/2)$.
Apply it to $\mathbb E(1-D/2)=0$. Thus all radii are one. Relative
to any fixed site on that circle, each other site differs in angle
by a multiple of $2\pi/N$, by the chord formula. Distinctness gives
all $N$ positions. The converse follows from the same chord formula
and the zero sum of the roots of unity.

For odd prime $N$ the conclusion even allows repeated entries in the
input. The points on the circle have multiplicities giving a polynomial
of degree at most $N-1$ that vanishes at $\zeta$ by centering. The prime
cyclotomic polynomial forces all multiplicities equal. At any composite
order one can instead repeat a regular proper divisor polygon, allowing
an antipodal pair as a polygon of order two. This preserves the two tests.

We use only the elementary cyclotomic fact that for a prime $k\nmid N$,
$\zeta\mapsto\zeta^k$ is an automorphism. To recall its proof, let
$f,h$ be the monic minimal polynomials of $\zeta,\zeta^k$. Both are
integral factors of $x^N-1$ and $f(x)$ divides $h(x^k)$. If distinct,
their reductions modulo $k$ are coprime since $x^N-1$ is squarefree
there. But $h(x^k)$ reduces to $h(x)^k$, a contradiction. The two
roots generate the same field. Iterating also gives all unit powers
and hence the prime cyclotomic assertion just used.

## Realizing the transformed squared distances

For the rest let $N\ge4$ be even and $k$ the first odd prime not
dividing $N$. Define
$$
 g(d)=2-2T_k(1-d/2).
$$
On grid entries $g$ acts by the cyclotomic automorphism for $k$.
The original sites span the plane. Indeed on a line the span would
be at least $2(N-1)\sin(\pi/N)>2$, by $\sin(\pi/N)\ge 2/N$,
whereas no chord exceeds two.

On $\mathbb C^2$, extend squared distance
**bilinearly**. In the independent coordinates $z=x+iy,w=x-iy$ it is
$(z-Z)(w-W)$ between $(z,w)$ and $(Z,W)$. Let $S_{a,b}$ be the vector
space of complex polynomials of degrees at most $a$ in $z$ and $b$
in $w$. Put
$$
 \mathcal V=\{h\in S_{k,k}:h|_X=0\},\qquad
 Y=\{P:h(P)=0\text{ for all }h\in\mathcal V\}.
$$
Two consequences of the conjugation will be essential.

**1. On $Y$ the transformed distances are realized in a plane.**
Choose a noncollinear triple $O,A,B$ in $X$. Set
$$
 K(P,Q)=\tfrac12\big(g(D(P,O))+g(D(Q,O))-g(D(P,Q))\big).
$$
On $X$ this is the conjugate of the Gram matrix based at $O$.
Its rank is two and its principal block $M$ at $A,B$ is invertible,
since the rank minors and this nonzero determinant are preserved by
the field automorphism. For $F(P)=(K(P,A),K(P,B))^t$ the polynomial
$$
 K(P,Q)-F(P)^t M^{-1}F(Q)
$$
therefore vanishes on $X^2$ by elimination of that block. It lies in
$S_{k,k}$ in either argument separately. First fix $Q\in X$ and extend
the vanishing to $P\in Y$, then fix $P\in Y$ and extend to $Q\in Y$.
Consequently
$$
 g(D(P,Q))=\langle F(P)-F(Q),F(P)-F(Q)\rangle,\qquad
 \langle u,v\rangle=u^t M^{-1}v \quad (P,Q\in Y).
$$
The target form is symmetric and nondegenerate. No positivity of its
conjugated entries is needed.

**2. Many polynomials vanish.** Write $s=(k+1)^2$, $r$ for the
evaluation rank of $S_{k,k}$ on $X$, and $E$ for its evaluation matrix
with sites as rows. The transformed distance matrix has the form
$E H E^t$ with $H$ invertible. In the expansion of $g((z-Z)(w-W))$,
the leading power pairs $z^a w^b$ with $Z^{k-a}W^{k-b}$ with nonzero
coefficient. Every lower power uses a strictly smaller total degree
in the second pair for that row. Ordering rows by increasing total
degree and columns by the corresponding complements gives a triangular
matrix. The ordinary squared-distance matrix has rank at most four
by expanding the squares, hence its conjugate does too. The kernel
of $E H$ has dimension $s-r$, so $4\ge 2r-s$. It follows that
$$
 h:=\dim\mathcal V=s-r\ \ge\ h_0:=\frac{(k+1)^2-4}{2}.
$$

## A common curve forces the polygon

Suppose an irreducible factor $H(z,w)$ common to $\mathcal V$ defines
a curve $C$ other than a line $z=\mathrm{constant}$ or
$w=\mathrm{constant}$. Those lines are called isotropic since every
difference on them has squared length zero. Both coordinates vary on
$C\subset Y$.

We use two elementary facts about plane polynomials. Coprime polynomials
have only finitely many common zeros. Indeed Euclid's algorithm over
$\mathbb C(z)$ in the variable $w$, followed by clearing denominators,
puts a nonzero polynomial in $z$ in their ideal. Exchange $z,w$ to
bound the other projection as well. Here coprimality over the fraction
field follows from Gauss’s lemma on primitive polynomials. Also $C$ is infinite,
since at all but finitely many $z$ its equation has positive degree
in $w$. Thus a polynomial vanishing on infinitely many points of $C$
is divisible by $H$.

Choose $P\in C$ with both partial derivatives of $H$ nonzero. Each
excludes only finitely many points since it is nonzero of smaller
degree. The tangent $v$ there has both coordinates nonzero. Let
$$
 c=2-2\cos(2\pi/k),\qquad 0<c<4.
$$
This is a double root of $g$, by the cosine formula, while
$g'(0)=k^2$. We may choose $P$ so there is $Q\in C$ with
$D(P,Q)=c$. Indeed substitute
$$
 z=z_P+t,\qquad w=w_P+c/t
$$
in $H$. The extreme powers are $\deg_z H$ and $-\deg_w H$.
Their coefficients are the leading coefficient in $z$ evaluated
at $w_P$ and the leading coefficient in $w$ evaluated at $z_P$
times $c^{\deg_w H}$. Avoiding their zeros only excludes finitely
many more points. Clearing the negative power leaves a nonconstant
polynomial with nonzero constant term, hence a nonzero root.

Along a local smooth complex parametrization through $P$ with velocity
$v$, compare the quadratic terms of the transformed distance to $P$.
The image velocity has squared length $k^2 v_z v_w\ne0$. Differentiating
the transformed distance to the fixed $Q$ shows that $F(P)-F(Q)$ is
orthogonal to this image velocity because $g'(c)=0$. It also has
squared length zero. The orthogonal complement of a nonisotropic vector
in a nondegenerate plane is a nondegenerate line. Thus $F(P)=F(Q)$.

For every $S\in C$, put $U=1-D(P,S)/2$, $V=1-D(Q,S)/2$.
Then $T_k(U)=T_k(V)$. Up to a nonzero scalar the difference factors as
$$
 (U-V)\prod_{j=1}^{(k-1)/2}
  (U^2+V^2-2t_jUV-1+t_j^2),\qquad t_j=\cos(2\pi j/k).
$$
For generic $U=\cos a$ the $k$ roots in $V$ are
$\cos(a+2\pi j/k)$ for $0\le j<k$. Pairing opposite shifts proves
the polynomial identity. Some factor vanishes throughout $C$, by
the finite intersection fact. At $S=P$ we have $(U,V)=(1,t_1)$
so only the quadratic for $j=1$ can do so.

By a complex translation and orthogonal change of coordinates write
$P=(b,0)$, $Q=(-b,0)$ with $b=\sqrt c/2$ and put $e=\sqrt{1-b^2}$.
This is possible since $D(P,Q)\ne0$. For $S=(x,y)$ that quadratic is
$$
 b^2\big(x^2+(y-e)^2-1\big)\big(x^2+(y+e)^2-1\big).
$$
Each circle equation is irreducible, being $zw-1$ after recentering
in null coordinates. Hence $C$ is a whole complex unit circle.

Return to the original coordinates and write the circle as
$P(t)=(z_0+t,w_0+t^{-1})$, $t\in\mathbb C^\times$.
Its transformed distances equal the ordinary bilinear squared distances
between $(t^k,t^{-k})$, by $2T_k((u+u^{-1})/2)=u^k+u^{-k}$.
Three distinct such images span affinely since a line meets the circle
in at most two points. The two difference vectors based at one image
have nonsingular Gram matrix, and the corresponding $F$-images have
the same Gram matrix. Matching these bases and origins gives an affine
isometry of target planes. It identifies $F(P(t))$ with $(t^k,t^{-k})$
for every $t$, since subtracting squared distances to three spanning
points determines the two linear coordinates.

Take any $S=(z_0+a,w_0+b)\in X$. Its transformed squared distance to
$P(t)$ therefore has only Laurent powers $0,k,-k$. Yet the input to
$T_k$ is
$$
 1-D(S,P(t))/2=(1-ab+bt+a/t)/2.
$$
The coefficients of $t^{\pm(k-1)}$ in $T_k$ of this expression are
$k(1-ab)b^{k-1}/2$ and $k(1-ab)a^{k-1}/2$, since the lower powers
of $T_k$ have degree at most $k-2$. Thus $ab=1$ or $a=b=0$.
Every site is on the circle or at its center.

At least three distinct real sites are on the circle. They are
noncollinear, so subtracting their circle equations gives two
independent real linear equations for the center, which is therefore
real. If a site were at the center the mean squared radius about it
would be $(N-1)/N$, less than the mean squared radius about the
centroid, which minimizes that quantity. Thus all sites are on the
unit circle and the chord argument finishes the proof in this case.

## Counting points when there is no such curve

Here is an elementary intersection bound that keeps track of all the
independent relations. Suppose a space $W\subset S_{u,v}$ of dimension
$h\ge3$ has no common nonconstant factor. Take $u,v$ to be the actual
maximal degrees in each variable. If either is zero the common zero
set is empty by univariate coprimality. Otherwise the number of distinct
common zeros satisfies
$$
 \# Z(W)\le 2uv-(h-2).
$$
When $u,v\ge2$ the inequality is strict.

**Dimension count.** Choose coprime $f,g\in W$ both of degrees exactly
$u,v$ in the respective variables. First choose $f$ attaining both
maxima, then choose $g$ attaining both and avoiding each irreducible
factor of $f$. Each excluded condition is a proper linear subspace,
and a finite union of these cannot cover a complex vector space.

For $i,j\ge0$ use the quotient
$$
 Q_{i,j}=S_{u+i,v+j}/(f S_{i,j}+g S_{i,j}).
$$
For $t\ge\max(u,v)$ its diagonal dimension is
$$
 \dim Q_{t,t}=(u+t+1)(v+t+1)-2(t+1)^2+(t-u+1)(t-v+1)=2uv.
$$
Indeed $fA+gB=0$ with $A,B\in S_{t,t}$ means
$(A,B)=(gT,-fT)$ with $T\in S_{t-u,t-v}$ by coprimality.
For large $t$, evaluation on the finite set $Z(W)$ maps $Q_{t,t}$
onto all functions there. Interpolate in a linear coordinate taking
distinct values on these points.

We show that the $h-2$ independent classes of $W$ in $Q_{0,0}$
still give $h-2$ independent vanishing classes in $Q_{t,t}$.
Choose $L=z-\alpha$, $M=w-\beta$ such that the specializations of
$f,g$ at $z=\alpha$ are coprime of full degree $v$, and likewise
at $w=\beta$ of full degree $u$. Avoid the finite projections of
their common zeros and the zeros of their leading coefficients.

Multiplication by $L$ from $Q_{i,j}$ to $Q_{i+1,j}$ is injective
if $j<v$ or $i+1\ge u$. In fact if $LP=fA+gB$ with
$A,B\in S_{i+1,j}$, at $z=\alpha$ the pair $(A,B)$ specializes to
$(g,-f)$ there times a polynomial $T(w)$ of degree at most $j-v$.
For $j<v$ this is zero. Otherwise $i+1\ge u$ allows us to subtract
$(g,-f)T$ within $S_{i+1,j}^2$. Now both coefficients are divisible
by $L$ and cancellation proves the claim. Similarly multiplication
by $M$ is injective if $i<u$ or $j+1\ge v$.

Thus one can move by injective multiplications from $(0,0)$ to
$(u-1,v-1)$ inside that rectangle, then to $(t,v-1)$ and finally
to $(t,t)$. The classes still vanish on $Z(W)$. This proves the
bound by the dimension of the evaluation kernel.

**Strictness for $u,v\ge2$.** Put $E=W/\langle f,g\rangle\subset
Q_{0,0}$. In $Q_{1,1}$ the space $LM E$ has dimension $h-2$ and
the spaces $M E,L E$ also vanish on $Z(W)$. Here representatives
of smaller degrees enter the larger space by inclusion. We claim
that together they have strictly larger dimension. This suffices
since $(1,1)$ still lies in the rectangle of injective multiplications.

Otherwise for each $[P]\in E$ there are unique $A[P],B[P]\in E$
with
$$
 M[P]=LM A[P],\qquad L[P]=LM B[P]\qquad\text{in }Q_{1,1}.
$$
These define linear maps. Cancel $M$ and $L$ by the injections just
proved to get $[P]=L A[P]$ in $Q_{1,0}$ and $[P]=M B[P]$ in
$Q_{0,1}$. Substituting one into the other in either order gives
$LM AB[P]=LM BA[P]$ in $Q_{1,1}$. Hence $A,B$ commute. On the
nonzero complex space $E$ they have a common eigenvector $[P]\ne0$,
by taking an eigenvector of $B$ in an eigenspace of $A$.

With eigenvalues $a,b$ the corresponding polynomial identities are
$$
 (1-aL)P=fR(z)+gS(z),\qquad
 (1-bM)P=fU(w)+gV(w)
$$
with the four coefficients of degree at most one. Cross multiplication
gives a relation between $f,g$ with coefficients in $S_{1,1}$, which
must be zero termwise by coprimality and the degree bounds. In
particular $R(z)/(1-aL)=U(w)/(1-bM)$ is constant, as is the analogous
ratio for $S,V$. Thus $P$ lies in the span of $f,g$, a contradiction.

## The remaining orders

Unless the curve argument applies, the greatest common divisor of
$\mathcal V$ has only isotropic line factors. Write its degrees as
$p,q$. These lines contain at most $p+q$ real sites since $w=\bar z$
there. Divide out this common divisor. The resulting space $W$ has
dimension $h\ge h_0$, no common factor and maximal degrees
$u\le k-p$, $v\le k-q$. All other sites are common zeros of $W$.

If either degree is zero then $N\le2k$. Otherwise
$$
 N\le p+q+2uv-h_0+2\le 2k^2-h_0+2.
$$
The last inequality is strict if $p+q>0$, since
$k^2-(k-p)(k-q)=k(p+q)-pq\ge k(p+q)/2$.
It is also strict if both $p,q$ vanish but a degree drops below $k$.
At full degrees the strict intersection bound applies. Thus in every
case, including the zero-degree case,
$$
 N\le 2k^2-h_0+1.
$$

| First missing odd prime $k$ | $h_0$ | Upper bound on $N$ | Required divisor of $N$ | Orders left |
|---|---:|---:|---:|---|
| 3 | 6 | 13 | 2 | 4, 8, 10 |
| 5 | 16 | 35 | 6 | 6, 12, 18, 24 |
| 7 | 30 | 69 | 30 | 30, 60 |
| 11 | 70 | 173 | 210 | none |

For completeness let $P$ be the product of the $m$ primes smaller
than $k$, including two. Then $P\mid N$. For $k=13,17$ the products
$2310,30030$ already exceed $2k^2$. For $m\ge7$, inclusion and
exclusion counts at least
$$
 \sqrt{P/2}\,\frac{\varphi(P)}P-2^{m-1}
$$
positive integers up to $\sqrt{P/2}$ coprime to $P$. Indeed only the
$2^{m-1}$ positive terms can lose in replacing the real arguments
by their floors. At $m=7$ we have $P=510510$, $\varphi(P)=92160$ and
the first term exceeds $2^{m-1}+1$. It grows by a factor
$(r-1)/\sqrt r>2$ on adjoining the next prime $r$, so the count
exceeds one thereafter as well. A prime factor of a counted integer
greater than one is at least $k$, proving $P\ge2k^2$. This excludes
all larger cases.

The [anchored finite graphs](walls-chord-grid-finite.md) settle the
nine orders in the table. Their test uses the same folded labels and
the same ordered mean as the theorem. A surviving regular label matrix
fixes all real squared distances up to permutation, so the real sites
are congruent to the reference polygon by the Gram matrix based at
any one vertex.
