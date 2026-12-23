# Closed cycles and expansion of critical interval windows

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

This is a written proof outside Lean. It uses the forest, independence and
determinant results in [Cycle rank and critical interval windows](interval-cycle-rank.md).
Two consequences are that **cycles fitting at a single translation count
towards the algebraicity test**, and that the periods of the intervals
supporting infinite components give a separate upper bound on the available
cycle rank. A further inequality compares this bound with the speeds of
the window endpoints.

## Setting and results

Let $I$ be the label set of a finite directed multigraph with a real
algebraic shift $s_e$ on each edge type. An occurrence of $e:i\to j$
joins $(i,x)$ to $(j,x+s_e)$ when both vertices are in their label
windows. Either traversal direction is allowed. For real algebraic
$h_i$ use the windows $[-B_i,B_i]$ with
$$
B_i(r,y)=\sqrt{r^2-(y+h_i)^2},
$$
empty when $|y+h_i|>r$. Suppose some component is infinite at $(R,Y)$
and every component is finite at every $(r,y)$ with $0\le r<R$.
Discard labels with empty or singleton windows at $(R,Y)$ before
computing the quantities below. An injective ray has a tail avoiding
all these labels. Write $b_i=B_i(R,Y)>0$.

Let $d$ be the dimension over $\mathbb Q$ of the kernel of the shift sum
on the rational circulation space of the finite label graph. A simple
cycle of occurrences has an integer vector of signed traversal counts by
type. Use two dimensions for the spans of these vectors at $(R,Y)$.

* $c$ counts the rank from cycles whose allowed translations form an
  interval of positive length.
* $c_0$ counts the rank from **all** cycles in the closed windows,
  including cycles with just one allowed translation.

Thus $c\le c_0\le d$.

**Theorem.** If $d-c_0\le1$, then $R$ is algebraic over $\mathbb Q$.

Here is a stronger test. For arbitrary nearby vectors $w$ of half-widths,
write $V(w)$ for total window length, $E_0(w)$ for total length of all
edge occurrence intervals, and $\chi(w)$ for the integral of reciprocal
component size, using zero on infinite components. Let $M\ge1$ bound the
sizes of the finite components at $b$, as in
[the fixed-window bound](interval-slices.md#finite-components-at-fixed-windows).
Use $\chi_M$ for the integral restricted to components of size at most $M$.
Set
$$
F=V-E_0-\chi_M,\qquad
J=-\tfrac12\left.\frac{d}{ds}\right|_{s=0+}F(b+s\mathbf1).
$$
This one-sided derivative is given by finite interval tests.

On each label at $b$, split the set of roots in infinite components
into its disjoint maximal closed intervals, keeping singletons. This
is a finite list by the ball test proved below. Form a finite diagram
with these intervals as labels, and keep one copy of each original
edge type for every pair of such intervals it connects, even at a single
translation. For each connected component $C$ of this diagram, let
$\rho_C$ be the rational rank of the shift sums of its circulations.
Define
$$
P=\sum_C(\rho_C-1),\qquad U=\min(d,J-P).
$$

**Stronger theorem.** If $R$ is transcendental, then
$$
P\ge1,\qquad U\ge c_0+2.
$$
There is also a necessary inequality for every vector $v$ preserving
the following relations over the field $K$ of real algebraic numbers.
$$
q\in\mathbb Q^{I},\quad q\cdot b\in K
\quad\Longrightarrow\quad q\cdot v=0. \tag{1}
$$
Suppose $\beta>0$ and $a\in\mathbb R$ satisfy
$$
v_i+\beta<-\frac{Y+h_i}{b_i}a\quad\text{for all }i. \tag{2}
$$
Then, writing $W=\max(0,\max_i v_i)$, one has
$$
\boxed{\ (J-U+1)\beta\ \le\ (U-c-1)W.\ } \tag{3}
$$
In particular, for any choices in (1)–(2) a strict violation proves
algebraicity, even when $d-c_0$ is large. The quantities $J$ and $P$
depend on finite tests once a valid $M$ is known. The argument does
not supply that bound from the input alone.

## Permitted changes of the windows

Fix $v,\beta,a$ as in (1)–(2) and put
$$
u(t)=b+t v,\qquad w(t,s)=u(t)+s\mathbf1,\qquad 0\le s\le\beta t .
$$
For sufficiently small $t>0$ these graphs have all components finite.
Indeed, choose $\lambda>0$ small enough that (2) still holds with
$\lambda R/b_i$ subtracted on the right. The right derivative of
$B_i(R-\lambda t,Y+at)$ is $(-\lambda R-a(Y+h_i))/b_i$ at zero.
Thus $w(t,s)$ fits in those strictly subcritical windows.

If $R$ is transcendental, at least one choice satisfying (1)–(2)
exists. Use the arc through $(R,Y)$ from
[the critical limit argument](interval-cycle-rank.md#the-critical-limit-and-the-rank-defect),
parametrized by $r=R-t$. Its second coordinate $y(t)$ is constant
or given by an implicit function with nonzero partial derivative in
the second variable. The arc preserves each fixed $K$-semialgebraic
predicate true at the point for all sufficiently small $t>0$.
Take $a=y'(0)$ and $v_i$ the derivative at zero of
$B_i(R-t,y(t))$. Differentiating each preserved equality gives (1),
and any $0<\beta<\min_i R/b_i$ gives (2).

For arbitrary $v$ as in (1), every fixed finite list of rational-affine
comparisons of the half-widths with constants in $K$ has the same answers
at $u(t)$ and at $b$ for small enough $t$. Indeed, equality persists
by (1) and strict inequality by continuity. In particular a function
obtained by selecting among finitely many such affine formulas using
such comparisons keeps any zero value at $b$ along $u(t)$. The allowed
neighborhood can depend on the finite list.

## A lower bound on the decrease of the reciprocal-size integral

A root belongs to a component larger than $M$ exactly when its ball
of graph radius $M$ contains at least $M+1$ vertices. A shortest path
leaving that ball already supplies $M+1$ vertices inside it. For each
root label one can enumerate tuples of $M+1$ paths of length at most $M$
with distinct reached vertices. Distinctness depends only on labels
and offsets. The root coordinates for each tuple form the
intersection of finitely many translated closed windows, including the
root window. The large-component set is the finite union of these
closed intervals. At $b$ this is precisely the set used in the diagram.

The same test, with the reciprocal size on small components, shows that
$\chi_M$ is given by finitely many rational-affine formulas as above.
Sort all translated endpoints and use the constant rational weight on
each open cell. The values on singletons do not affect the integral.
Both $\chi_M$ and $\chi$ are continuous by
[the reciprocal-size argument](interval-cycle-rank.md#the-reciprocal-size-integral).
Each test endpoint moves by $+s$ or $-s$ under uniform expansion.
All endpoint ties at $b$ persist at $u(t)$ and all strict comparisons
are preserved for small $t$ and $0\le s\le\beta t$. A tie that separates
under positive expansion separates in the same direction at $u(t)$
as at $b$. This proves
$$
F(w(t,s))=F(u(t))-2Js. \tag{4}
$$

For a nonempty test interval at $u(t)$, expansion moves its two ends
outward by exactly $s$. Originally empty intersections have a strict
gap, so they stay empty. The order and coincidences defining the maximal
intervals of the union persist at $u(t)$, and the positive gaps between
them remain open under the small expansion. Thus the new maximal intervals
are exactly the expansions of those at $u(t)$. The diagram keeps the same
labels and edge list. Each nonempty edge occurrence interval expands by
$s$ at each end, since it is the intersection of two intervals moving
in this way. This includes intervals that were singletons at $u(t)$.

At $b$, every diagram component $C$ supports an infinite occurrence
component. Indeed every one of its vertices in the windows belongs to
an infinite component in the original graph, all of whose vertices and
edges survive in the diagram. If $\rho_C\le1$, the shifts along paths
to each fixed label differ by elements of a finitely generated additive
group of rational rank at most one. Such a group is discrete, since
finitely many rational multiples of a common number have a common
denominator. Only finitely many positions per label could occur inside
the bounded windows. This proves $\rho_C\ge2$, and $P\ge1$.

For $0<s\le\beta t$, write $k$ for the positive-width signed count
rank of the original graph at $w(t,s)$. Set
$$
H=\chi-\chi_M.
$$
The forest identity at this point gives $H=F+D$, with $D$ the total
discarded width. The
[erosion rule and signed-count independence](interval-cycle-rank.md#fundamental-cycles-in-a-uniformly-finite-graph)
give exactly $k$ positive discarded widths. Under sufficiently small
erosion by $\delta$, each loses $2\delta$, while the others remain zero.
Combining this with (4) gives the left derivative in $s$
$$
\partial_{s-}H(w(t,s))=-2(J-k).
$$

The diagram with its moved intervals is exactly the restriction to
components of size greater than $M$, so its full reciprocal-size integral
is $H$. Write $N_C,E_C,k_C$ for its numbers of labels and edge types
and its positive-width cycle rank in component $C$. Applying the same
forest and erosion rule within each diagram component gives
$$
J-k=\sum_C(E_C-N_C-k_C).
$$
The finite connected label graph of $C$ has circulation dimension
$E_C-N_C+1$. Therefore $k_C\le E_C-N_C+1-\rho_C$, and
$$
J-k\ge P,\qquad k\le U. \tag{5}
$$
In particular $J$ is an integer whenever there is a motion (1)–(2).
Also $H(w(t,s))>0$ for $s>0$. At least one diagram interval has positive
length there and every component is finite.

## The extra rank forced by cycles fitting at a single translation

Here and below $k(t)$ denotes the original rank at $w(t,\beta t)$.
For fixed closed critical cycles a nonempty interval of allowed translations
remains nonempty at $u(t)$ by (1), since a fixed cycle uses only finitely
many comparisons. Uniform expansion then gives strictly positive width.
Applying this to a finite count basis gives $k(t)\ge c_0$ for small $t$.

We show that equality is impossible along any sequence $t\downarrow0$.
Let $\Gamma$ be the additive group generated by the shifts. Encode a
cycle by a column over $\mathbb R[\Gamma]$ with a signed monomial
$X^\delta$ for each traversal, on the row of its edge type, where $\delta$
is the source offset in the fixed orientation. Normalize one source to
zero. Form the matrix $T$ of our $c_0$ fixed columns. Evaluation at
$X^\delta=1$ gives the count vectors, so $T$ has a nonzero maximal minor.

For a fixed matrix $T$ of full column rank let
$$
D_T(w)=-\mathcal R(T,b^{\rm edge}(w))-\mathcal L(T,a^{\rm edge}(w))
$$
use the upper and lower occurrence endpoints and
[the determinant formulas](interval-cycle-rank.md#a-fixed-module-and-its-width).
Equivalently take the minimum, over nonzero maximal minors $T_I$, of
$\sum_{e\in I}b^{\rm edge}_e-\max\deg\det T_I$, plus the minimum of
$\min\deg\det T_I-\sum_{e\in I}a^{\rm edge}_e$ over the same index sets.
For a matrix with zero columns the empty minor is one. The formula uses
the formal endpoint extrema even for absent types. It is continuous,
piecewise rational-affine with algebraic constants, and for $l$ columns
it satisfies
$$
D_T(w+s\mathbf1)=D_T(w)+2ls. \tag{6}
$$

At any of the putative equality points, let $Q$ be the matrix of the
fundamental positive cycles there. The module basis result gives
$D=D_Q$ there and $T=QZ$ for a square matrix $Z$ over $\mathbb R[\Gamma]$.
Every maximal minor of $T$ equals the corresponding minor of $Q$ times
$\det Z$. Consequently
$$
D=D_T+\gamma,\qquad
\gamma=\max\deg\det Z-\min\deg\det Z .
$$
Only finitely many $\gamma$ are possible. The finitely generated
torsion-free group $\Gamma$ is free abelian, so its group ring over
$\mathbb R$ is a Laurent polynomial ring in finitely many variables.
It has unique factorization by localization of a polynomial ring over
a field. The determinant $\det Z$ divides one fixed nonzero minor of
$T$, hence has finitely many possibilities up to units. Units have
zero exponent width, since greatest and least exponents are additive
under multiplication. Also $\gamma\in K$, since all shifts are algebraic.

Pass to a subsequence with a single $\gamma$. Then
$F+D_T+\gamma$ equals $H$ along the subsequence, so vanishes at $b$
by continuity and $H(b)=0$. By (1) it vanishes at $u(t)$ for small $t$.
Equations (4) and (6) now give
$$
H(w(t,\beta t))=-2(J-c_0)\beta t<0
$$
on the subsequence, contrary to positivity and (5). Thus $k(t)\ge c_0+1$
eventually.

Nor can $k(t)$ be constant on any entire interval $0<t<t_0$. If so,
the [fixed-rank module result](interval-cycle-rank.md#a-fixed-module-and-its-width)
gives one basis matrix $T$ with $D=D_T$ on that connected arc.
Repeat the argument with $\gamma=0$ and the constant rank in place
of $c_0$ to get the same contradiction. By (5), this proves
$$
U\ge c_0+2,\qquad k(t)\le U-1\ \text{for arbitrarily small }t>0. \tag{7}
$$

One can strengthen (7) by replacing $c_0$ with the dimension of the
span of the closed critical cycle columns over the fraction field of
$\mathbb R[\Gamma]$. This dimension is at least $c_0$ by evaluation at
one. Choose a finite basis of columns from the cycles. These cycles
all have positive width at the expanded parameters, so their columns
lie in the span of the fundamental columns there, giving the initial
rank bound. The proof of strictness only used that a maximal minor of
the chosen columns was nonzero, so it applies unchanged.

## Bounding how fast new widths can grow

Choose a sufficiently small rational $\varepsilon>0$ so that $c$
independent positive critical cycles survive erosion by $2\varepsilon$
and all labels still have positive length. For nearby $w$ the graphs
at $w-\varepsilon\mathbf1$ are contained in the critical graph and
also in a single strictly subcritical graph at height $Y$. Their rank
is exactly $c$, and their component sizes have a common bound.
Put
$$
B(w)=D(w-\varepsilon\mathbf1)+2\varepsilon c .
$$
The finite path enumeration in
[the critical limit argument](interval-cycle-rank.md#the-critical-limit-and-the-rank-defect)
shows that $B$ uses finitely many rational-affine tests and formulas
with algebraic constants, and that $F(b)+B(b)=0$. In fact the latter
identity follows by eroding $b$ by $0<\delta\le\varepsilon$, when
the rank is still $c$ and the discarded measure is $B(b)-2\delta c$,
then taking $\delta\downarrow0$. Hence by (1),
$F(u(t))+B(u(t))=0$. Under the uniform expansion,
$B(w(t,\beta t))=B(u(t))+2c\beta t$ by comparison of the two
$\varepsilon$-eroded graphs of rank $c$.

At $w(t,\beta t)$ the $c$ widths greater than $2\varepsilon$ sum to
$B(w(t,\beta t))$ by the erosion rule. Each remaining positive width
is at most $2(\beta+W)t$. Indeed, erosion by $(\beta+W)t$ takes the
windows inside the critical ones, where the positive-width rank is at
most $c$. For small $t$ this erosion is less than $\varepsilon$, so
the $c$ large widths already account for that entire allowance.
Consequently
$$
0<H(w(t,\beta t))
\le -2(J-c)\beta t+2(k(t)-c)(\beta+W)t .
$$
Using the arbitrarily small parameters from (7) yields (3).
In fact the comparison is strict under (2). The weak version also
applies to limits of admissible choices.

## When two endpoint coordinates differ by an algebraic number

Suppose $R$ is transcendental. Then $Y$ is transcendental as well,
by the [algebraic-height theorem](interval-slices.md#application-to-normalized-two-disk-switches)
or its underlying interval persistence argument. Group coincident
heights together and assign equal velocities to them.

No single $b_i$ can be algebraic. If it were, the squares of the other
half-widths would be the linear polynomials
$$
b_\ell^2=b_i^2+2(h_i-h_\ell)Y+h_i^2-h_\ell^2 .
$$
For $\ell\ne i$ their roots as polynomials in $Y$ are distinct. Indeed,
writing $d_\ell=h_i-h_\ell$, the root is
$-h_i+d_\ell/2-b_i^2/(2d_\ell)$. Equality for distinct heights would
require $d_\ell d_m=-b_i^2$. The two linear polynomials would then
have opposite slopes and the same root, impossible since both take
positive values at the given $Y$.
Thus their square roots are linearly independent together with $1$ over
$K(Y)$. To justify this here and below, distinct nonsquare classes give
distinct nontrivial sign characters of the Galois group obtained by
adjoining the square roots. Equality of characters would make their ratio
fixed, hence in the base field. Eigenvectors for distinct characters are
linearly independent, as one sees by applying a group element distinguishing
two terms to a shortest dependence and subtracting a multiple of the
dependence. Therefore (1) allows $v_i=0$ and arbitrarily negative velocities
elsewhere. Choose $a$ of sign opposite to $Y+h_i$ and $\beta>0$ small.
This satisfies (2) with $W=0$, contradicting (3) since $J-U\ge1$.

Next suppose $b_i\pm b_j$ is algebraic for distinct heights.
The value is nonzero, since $b_i=b_j$ would make $Y$ algebraic.
Subtracting their squared values shows $b_i=\alpha Y+\eta$
for $\alpha,\eta\in K$, $\alpha\ne0$, and $b_j$ is affine as well.
For $\ell\ne i,j$ the other squared values are
$$
(\alpha Y+\eta)^2+2(h_i-h_\ell)Y+h_i^2-h_\ell^2 .
$$
A quarter of the discriminant is
$$
(h_i-h_\ell)
\bigl(2\alpha\eta+h_i-h_\ell-\alpha^2(h_i+h_\ell)\bigr).
$$
The two zeros as a function of $h_\ell$ are $h_i$ and $h_j$,
since both corresponding polynomials are squares and the second
factor has nonzero slope. Thus the other quadratics are squarefree.
They are pairwise nonproportional by their leading and linear
coefficients, so their classes modulo squares in $K(Y)$ are distinct
and nontrivial. The same character argument leaves their velocities
free. The sole relation on the selected pair is $v_i\pm v_j=0$.

For a difference, take all velocities equal and negative, $a=0$ and
small $\beta>0$. For a sum with $Y+h_i$ and $Y+h_j$ of the same sign,
take both selected velocities zero, the others sufficiently negative,
and choose $a$ and $\beta$ as in the single-width case. Both choices
contradict (3). Thus only a **sum with the two heights on opposite
sides of the center** can remain.

In that case put $p_i=|Y+h_i|/b_i$ and $p_j=|Y+h_j|/b_j$ and order
the pair so $p_i>p_j$. Equality would imply $|Y+h_i|=|Y+h_j|$,
impossible for transcendental $Y$. Take $a$ of unit magnitude with
sign opposite to $Y+h_i$, and set $v_i=-v_j=(p_i+p_j)/2$.
The other velocities can be sufficiently negative. Letting $\beta$
increase to $(p_i-p_j)/2$ in (3) gives
$$
(J-U+1)(p_i-p_j)\le (U-c-1)(p_i+p_j).
$$

## Application and remaining question

For a critical switch ray on finitely many parallel lines, the direction
can be normalized using an algebraic displacement between distinct
positions on the same line. The differences of transverse offsets are
algebraic, so the heights have the form $Y+h_i$ above. Labels record
the line and physical center, and the observed displacements supply
the shifts. An infinite component at any smaller radius and any common
height would realize an infinite orbit there, as in
[the switch application](interval-slices.md#application-to-normalized-two-disk-switches).
A finite cover by lines of several directions reduces to a parallel
tail because there are only finitely many possible steps between
nonparallel lines on an injective ray.

These tests therefore apply even if the common transverse offset is
unknown. They do not establish that every critical ray covered by
finitely many lines passes an algebraicity test. In particular the
argument allows infinitely many changes of rank between $c_0+1$ and
$U$ when (3) holds. Nor does it prove that a critical ray on finitely
many lines exists at each unresolved matching order.
