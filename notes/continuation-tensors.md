# A tensor test for disk continuation

Eric Vergo and OpenAI GPT-6.3 Astra

**Exploratory note.** Assign one independent bit to each orbit seen in a
finite sample. The planar weight of this tensor detects the fivefold exit
even from two observations. Over a whole orbit its supremum distinguishes
a hexagon from a stadium. These are mathematical deductions from the linked
Lean results and OpenAI's [*Arithmetic tensor geometry*](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
The tensor construction and perimeter calculations have no Lean proof here.

## One bit per observed orbit

Use the [fivefold system](algebraic-continuation.md) at radius $r>0$.
Choose strict moves, closed moves or the analytic hull. On a finite
nonempty set $F$ of points, take the partition $\mathcal C$ obtained by
intersecting full orbits with $F$ and discarding empty intersections.
Paths may leave $F$. Include the identity at every point.

At $x$ use the two holomorphic germs $1,(z-x)^5$ as basis vectors
$e_{x,0},e_{x,1}$. An affine arrow $z\mapsto y+u(z-x)$ has $u^5=1$.
Pullback by its inverse preserves the bit, since $u^{-5}=1$.
This is [Taylor transport](../TDCSG/Continuation/GermTaylor.lean).
At closed contacts we use the global affine formula of the active word.
No legal neighborhood of the contact is assumed. The bits describe
transport between marked points. They need not glue to a single
holomorphic invariant on the union.

Sum over all assignments constant on each class. Regrouping factors gives

$$
 Y_F=\sum_{\sigma:F\to\{0,1\}\ \mathrm{compatible}}
       \bigotimes_{x\in F}e_{x,\sigma(x)}
 =\bigotimes_{C\in\mathcal C}
       \left(\bigotimes_{x\in C}e_{x,0}+\bigotimes_{x\in C}e_{x,1}\right).
$$

Each parenthesis is a binary diagonal tensor. Write $\Delta(C)$ for
half the perimeter of its convex hull, taking zero for a point and
length for a segment. By [Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L219-L252)
the planar spectral functionals in the preprint agree here, with value

$$
 w_F=\sum_{C\in\mathcal C}\Delta(C).
$$

**Two errors.** Fix $F$ and its partition. Use the indicated coordinate
bases. Suppose $Y_F^{\otimes m}=Z_m+G_m+L_m$, where entrywise
$Z_m\in2^{-b_m}\mathbb Z$, $G_m\in2^{q_m}\mathbb Z$, with integer
$b_m\ge0$, $q_m\ge1$, $b_m/q_m\to0$ and
$\|L_m\|_F/\|Y_F\|_F^m\to0$ in Frobenius norm. If $Z_m$ is a sum of
$2^{o(m)}$ images of wire products on $F$ by pointwise linear maps,
some product has weighted length at least $mw_F-o(m)$ by
[Corollary 1.2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L261-L270).
Each wire contributes its Euclidean length times the binary logarithm
of its index size. This is an asymptotic lower bound for a specified
tensor approximation problem. It gives no physical wire count or bound
on the number of disk turns.

## Two points recover the endpoint threshold

For distinct $x,y$ the weight is zero in separate classes and $|x-y|$
in one class. Thus for strict moves

$$
 d(x,y)=\inf\{r>0:w^{\rm strict}_{\{x,y\}}(r)>0\},
$$

with infinite value for an empty set. This is the
[endpoint ultrametric](../TDCSG/Continuation/RadiusEndpoint.lean).
At a finite threshold the closed weight tests attainment. The construction
forgets the slope, so it cannot distinguish words with the same endpoints
or give the minimum cost for a prescribed affine map. At fixed $F$ the
two-point tests already determine the whole partition.

Put $\theta=\pi/5$, $Q=i\tan\theta$, $S=2\sqrt{4-\sqrt5}$,
$c=B(Q)$ and $y=A(c)$, with $A,B$ clockwise about $-1,1$ respectively.
At $S$ both points are [interior](../TDCSG/Continuation/GermFiveExit.lean).
The [closed exit](../TDCSG/Continuation/FiveExit.lean) leaves the strict
orbit of $c$, and the [hull criterion](../TDCSG/Continuation/AnalyticHullExact.lean)
admits $A$ there. Since $|c+1|=S$, the chord gives

$$
 w^{\rm strict}_{\{c,y\}}=0,\qquad
 w^{\rm closed}_{\{c,y\}}=w^{\rm hull}_{\{c,y\}}
 =2S\sin\theta\approx3.12262 .
$$

## A geometric observable of one orbit

For an orbit $O$ define $W(O)=\sup_{\varnothing\ne F\subseteq O,\ F\ \mathrm{finite}}w_F$.
Each sample now has one class. The supremum uses separate finite tensors.
No infinite tensor or uniform approximation estimate in $F$ is required.

At $S$ the [strict orbit of $Q$](../TDCSG/Continuation/Five.lean)
is $N=\{\pm A^j Q:0\le j<5\}$. Its two shared vertices $\pm Q$
are interior to the convex hull. Indeed the other six are
$\pm\sqrt5$ and $\pm(5-\sqrt5)/2\pm 2i\sin\theta$ with independent
signs. They give two horizontal sides of length $5-\sqrt5$ and four
pentagon edges of length $2\tan\theta$. Hence

$$
 W(O_{\rm strict}(Q))=\Delta(N)=5-\sqrt5+4\tan\theta\approx5.67010.
$$

The [closed orbit](../TDCSG/Supercritical/FiveEndpoint.lean) is dense in
$K_S$. The hull orbit contains $y$ via $B,A$, hence contains the
[dense strict orbit of $y$](../TDCSG/Continuation/FiveExit.lean).
Both have convex hull closure equal to the stadium formed by adding a
closed radius-$S$ disk to $[-1,1]$. Consequently

$$
 W(O_{\rm closed}(Q))=W(O_{\rm hull}(Q))=2+\pi S\approx10.34489.
$$

For detail, twice the width of a convex polygon in a direction equals
the sum of absolute edge projections in that direction, by traversing
its two boundary chains. Integrating over angles $[0,\pi]$ gives perimeter
as the integral of width, also for a doubled segment. This proves
monotonicity and justifies taking all eight points above. Finite
$\varepsilon$-nets of $K_S$ from either dense orbit approximate its
width $2S+2|\cos t|$ uniformly to within $2\varepsilon$. Integrating
and halving proves the stadium formula.

## A phase-sensitive question

Label the germs $\zeta^a(z-x)$ by $a\in\mathbb Z/5$, where
$\zeta=e^{2\pi i/5}$. These germs span one dimension. For the code tensor
use the free vector space on the five phase labels, with independent
formal basis vectors $e_a$. A selected arrow of slope $\zeta^k$ imposes
$a_y-a_x=-k$. Consistent equations give an affine coset of a finite
abelian code. The [Gaussian cut formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6481-L6525)
gives the spectral value

$$
 \frac{\sqrt{2\pi}}{2}\,\mathbb E_{g\sim N(0,I_2)}
 \int_{\mathbb R}\log_2 r(\{x:g\cdot x>t\})\,dt,
$$

where $r(U)$ is the matrix rank across the cut $U,F\setminus U$. Here a
particular solution merely relabels the bases, leaving one common
five-valued index per connected component. A [primitive corner loop](../TDCSG/Continuation/Holonomy.lean)
makes the equations inconsistent, giving the zero tensor. A richer
experiment would retain arrow phases as additional variables and
impose cycle constraints before taking cuts. The placement of those
variables and the geometric information their cut ranks retain are open
design questions.
