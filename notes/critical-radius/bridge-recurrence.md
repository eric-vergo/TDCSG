# Moving the endpoints of recurrent line walks

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

This is a written proof outside Lean. It refines the
[boundary branch condition](boundary-branches.md) and the
[cycle rank bound](interval-closed-cycles.md) for a critical switch
walk on finitely many lines. In particular it accounts separately
for the speeds of the endpoints on either side. The estimate comes
from counting how many new cycle widths can grow simultaneously
when individual windows are enlarged.

## Result

Use a parallel injective tail and the restricted interval graph of
[Boundary branches](boundary-branches.md#restricting-the-graph-to-steps-seen-near-a-boundary-point).
Assume the boundary condition there. It holds in particular at order seven.
Write $R$ for the critical radius, $Y+h_i$ for the distinct heights,
$h_i$ algebraic, and $b_i=\sqrt{R^2-(Y+h_i)^2}>0$. Use outward endpoint
coordinates, the negative of a left endpoint and the value of a right
endpoint. Write $x$ for their vector, with each retained coordinate
equal to the corresponding $b_i$ and all other coordinates free as in
the linked construction. Choose the subdivision windows close enough
to the limiting edge ranges to exclude a neighborhood of every free
physical endpoint too. This is possible by moving those physical
endpoints first, leaving a strict gap from the limiting ranges.
Thus the degree near *every* endpoint is at most two since a
subdivision label has only two incident edge types.

Suppose $R$ is transcendental. In the relation from the boundary
branch proof, mark each endpoint with coefficient $-1$ in the affine
formula for $A$ there. Every mark is a retained endpoint.
There are equally many marks on both sides, say $m$ on each.
The sum of their outward coordinates is algebraic. Use $P$ from the
[diagram of intervals in infinite components](interval-closed-cycles.md#setting-and-results),
the sum of the period ranks minus one per connected component.
Then $m\ge P+2$ and $P\ge2$.

**Theorem.** There is a choice of sign $\sigma\in\{-1,1\}$ for which
the marked endpoint speeds
$$
u_i=-\sigma\frac{Y+h_i}{b_i}
$$
have positive sum. These are the outward speeds for transverse motion
$Y\mapsto Y+\sigma t$ at fixed radius. Sort them in decreasing order
separately on the right and on the left, writing the two lists as
$r_1,\ldots,r_m$ and $l_1,\ldots,l_m$. Then
$$
\boxed{\qquad
 \sum_{j=1}^m(r_j+l_j)>0,\qquad
 \sum_{j=m-P}^m(r_j+l_j)<0 .
 \qquad} \tag{1}
$$
No nonempty sum of the speeds with positive algebraic weights can
vanish, even when unmarked heights are included.
In particular, after removing the $m-P-1$ fastest endpoints on each
side, the remaining total must have the opposite sign. When $m=P+2$
the fastest pair alone must contribute more than the original total.

## The large components and their moving endpoints

Here are the facts about interval forests used below. We include
details on endpoint coefficients since these are needed away from
the relation-preserving motion.

By the [endpoint exclusions](boundary-branches.md#result) and
[single-width exclusion](interval-closed-cycles.md#when-two-endpoint-coordinates-differ-by-an-algebraic-number),
no two distinct left or right endpoint **positions**, with either
choice of side, differ by an algebraic number. Indeed each physical
endpoint position appears on at most one retained label, and all
free coordinates are independent over the span of the $b_i$ and the
real algebraic numbers. Two ends of the same height on opposite sides
would have difference $2b_i$. Thus every comparison of finitely many
translated endpoints at $x$ is stable locally. A tie means that the
same endpoint with the same offset occurs twice.

Let $w$ denote a nearby endpoint vector. Write $c$ for the rank of
the signed counts of positive-width cycles at $x$ and $k(w)$ for that
rank at $w$. Let $M$ bound the sizes of the finite critical components,
with the gap from $M+1$ to $2M+1$ for all sufficiently nearby systems
as in the [size gap argument](boundary-branches.md#the-coefficient-of-one-endpoint).
Write $V,E_0$ for total vertex and edge lengths, $\chi$ for the
integral of reciprocal component size and $\chi_M$ for the part from
components of size at most $M$. Set
$$
 H=\chi-\chi_M,\qquad F=V-E_0-\chi_M.
$$
The interval labels for roots in components larger than $M$ and their
edges are found by finitely many translated endpoint comparisons,
using balls of graph radius $M$. Thus the diagram used to define $P$
is stable near $x$. Its periods are unchanged. At a nearby vector
whose windows fit in strictly subcritical slices, $H>0$ since a
strict critical ray segment with over $M$ distinct vertices persists
on an open interval, and all components are now finite.

For a uniformly finite graph write $D$ for total discarded edge length
in the upper-clearance forest. Fix a sufficiently small rational
$\varepsilon>0$ so that $c$ independent critical cycles survive twice
that erosion. Put
$$
 B(w)=D(w-\varepsilon\mathbf 1)+2\varepsilon c,\qquad A=F+B.
$$
The eroded graph near $x$ lies in a fixed subcritical graph and has
rank $c$. The [erosion formula](interval-cycle-rank.md#the-critical-limit-and-the-rank-defect)
gives $A(x)=0$. The finite tests for $F$ and for the eroded discarded
widths only compare translated endpoints, with rational erosion
absorbed in the algebraic offsets. Hence $A$ is affine near $x$ with
rational coefficients and algebraic constant. By the
[coefficient argument](boundary-branches.md#the-coefficient-of-one-endpoint)
it is
$$
 A(w)=-\sum_{i\ \mathrm{marked}}(w_i-x_i).
$$
Here and below an index in a sum over endpoints refers to that
endpoint, with the height of its physical label when applicable.

At nearby subcritical windows let
$$
 G(w)=H(w)-A(w)=D(w)-B(w).
$$
This is the sum of all positive discarded widths beyond the $c$
large ones. In particular $G(w)=0$ when $k(w)=c$. Under a sufficiently
small uniform erosion of amount $s$, it decreases by $2(k(w)-c)s$.
The same erosion decreases every positive discarded width by $2s$
until it vanishes. The [diagram bound](interval-closed-cycles.md#a-lower-bound-on-the-decrease-of-the-reciprocal-size-integral)
gives
$$
 0\le k(w)-c\le m-P. \tag{2}
$$
Indeed the left derivative under uniform expansion of $F$ is $-2(m+c)$ by
the formulas for $A$ and $B$. In the diagram the corresponding
derivative of $H$ is minus twice the sum of edge counts minus label
counts minus cycle ranks over its connected components. Each
summand inside this sum is at least the period rank minus one,
by applying the period map to the graph circulation space.
The comparison is valid throughout this neighborhood at subcritical
windows, since the finite tests defining the diagram are stable.

At a generic such $w$ the components have a common size bound
throughout a neighborhood and all comparisons needed for those
graphs are strict except for identities. The functions are affine
on a smaller neighborhood. Increasing one outward coordinate by a
small amount adds one vertex to each affected component, with all
other new vertices in separate affected components. Write $d$ for
its degree, $q$ for the number of distinct old components it joins,
$q_s$ for the number of small ones, $q_l=q-q_s$, and $e_s$ for the
indicator that the result is small. By the same counting of
translated intervals as for the coefficients of $A$, the derivative
of $H$ is
$$
 1-e_s-q_l.
$$
If $q_l=0$ the new component has at most $2M+1$ vertices and so is
small by the gap. Otherwise $e_s=0$, and $q_l$ is one or two.
Thus this derivative is $0$ or $-1$. The derivative of $D$ is
$d-q$. In the eroded graph the corresponding number $d'-q'$ is at
most $d-q$, by translating the eroded graph toward this endpoint
by $\varepsilon$ and retaining all connections between its neighbors.
It follows that the derivative of $G$ is nonnegative.

Consequently the gradient of $G$ has entries zero or one, supported
on the marks. It has exactly $k(w)-c$ ones on each side, by the
uniform erosion derivative and invariance under common horizontal
translation. Equivalently the gradient of $H$ is minus the indicator
of the remaining marks, with at least $P$ on each side.

## A bound in a single box of windows

Consider a sufficiently short straight motion $w=x+td$ with $t>0$
whose windows fit in strictly subcritical slices. Write $a_j$ and
$b'_j$ for the decreasing lists of the entries of $d$ on the
right and left marks, respectively. With $p=k(w)-c$ we claim
$$
 G(w)\ \le\ t\sum_{j=1}^p(a_j+b'_j)_+,\qquad z_+=\max(z,0). \tag{3}
$$

First add a horizontal translation $t\tau$ to all windows at $w$.
Call the translated endpoint vector $w'$. The outward velocities
increase by $\tau$ on the right and decrease by $\tau$ on the left.
All components and widths are preserved. Work with a fixed $\tau$
and take $t$ small enough that the translated windows are still in
the neighborhood of the finite tests above. Every graph in the
coordinate box
$$
 [x\wedge w',w']
$$
is contained in the translated upper graph. Here $\wedge$ is
coordinatewise minimum. Such graphs need not lie inside the original
disk slices, but after undoing the common translation they do.
They share a finite size bound, and their ranks are at most $k(w)$.
The bottom graph also lies in the critical graph and so has rank
exactly $c$. Its $G$ vanishes.

Integrate the gradient of $G$ along the segment from bottom to top.
Every increment is nonnegative, and at most $p$ marked coordinates
on each side can contribute at a time. This gives the bound
$$
 G(w)\le t\sum_{j=1}^p\big((a_j+\tau)_++(b'_j-\tau)_+\big).
$$
For a segment on a comparison wall, translate the segment slightly
in a generic strictly inward direction and pass to the limit by
continuity. The approximating graphs still lie below the upper
graph and have the same uniform finite bound, hence only finitely
many comparison walls occur.

For each $j$, the minimum of the summand in parentheses is
$(a_j+b'_j)_+$, attained on the interval with ends $-a_j,b'_j$.
All these intervals intersect. For $j<k$ we have $-a_j\le-a_k$
and $b'_j\ge b'_k$, giving pairwise intersection. A single fixed
$\tau$ therefore works for all $p$, proving (3).

## Using the actual transverse speeds

Use the [algebraic arc](interval-cycle-rank.md#the-critical-limit-and-the-rank-defect)
through $(R,Y)$ with radius $R-t$ and transverse velocity $a$.
It preserves each fixed semialgebraic predicate over the real
algebraic numbers true at the base point, for all sufficiently small
$t>0$. Differentiating the marked relation gives
$$
 \sum_{i\ \mathrm{marked}}
 \frac{-R-a(Y+h_i)}{b_i}=0.
$$
Thus $|a|>1$. Put $\sigma=\operatorname{sign}(a)$.
In fact every nonempty subset $S$ of the marks whose sum of
outward coordinates is algebraic satisfies
$$
 \sum_{i\in S} u_i=
 \frac{1}{|a|}\sum_{i\in S}\frac{R}{b_i}>0. \tag{4}
$$
This gives the first part of (1). No positive algebraic combination
of any of the speeds can be zero. Otherwise this zero relation
would persist on the arc, whereas the derivatives there at $t=0$
of the ratios $(Y+h_i)/b_i$ are
$$
 \frac{R^2a+R(Y+h_i)}{b_i^3},
$$
all strictly of the same sign.

Choose $0<\delta<1/|a|$. Move every retained coordinate with
velocity $d_i=u_i-\delta$, keeping free coordinates fixed.
For $t>0$ small these windows fit strictly into the physical slices
at height parameter $Y+\sigma t$ and radius $R-\lambda t$ for a
sufficiently small $\lambda>0$. Indeed the physical half-width
velocities are $u_i-\lambda R/b_i$, and the free physical endpoints
have slack. Formula (4) remains strictly positive with $d_i$ replacing
$u_i$, since $R/b_i\ge1$.

The rank $k(x+td)$ cannot be constant on any terminal interval
$0<t<t_0$. If constant there, the
[fixed module formula](interval-cycle-rank.md#a-fixed-module-and-its-width)
expresses $D$ using one matrix throughout, hence by finitely many
rational-affine formulas with algebraic constants. Near a generic
point on the motion, the graph also has locally constant rank, so
that same matrix works on a neighborhood by local constancy of the
module. There are generic points arbitrarily close to $t=0$.
Indeed no comparison between distinct translated endpoints is tied
at $x$, and each affine comparison can have at most one tie along
the motion. There are only countably many such comparisons.

At each of these generic points the local affine formula for $H$
has gradient minus the indicator of a nonempty subset $S$ of marks.
It is one of a fixed finite list by the matrix formula and the
fixed formula for $F$. In case of ties in that formula, take one
of its full-dimensional cells meeting the neighborhood. Pass to a
sequence tending to zero with a single formula. Since $H$ tends to
zero, its intercept at $x$ is zero, so the sum of the coordinates
of $S$ at $x$ is algebraic. By (4) the formula is strictly negative
along the sequence, contradicting $H>0$.

By (2) we may therefore take arbitrarily small positive $t$ with
$p\le m-P-1$. At those points $H>0$ means
$$
 t\sum_{j=1}^m (r_j+l_j-2\delta)<G(x+td).
$$
Apply (3). If the sum of the last $P+1$ terms
$r_j+l_j-2\delta$ were nonnegative, each of the preceding terms
would be nonnegative by the ordering. The full sum would be at
least the sum of the first $p$ positive parts, a contradiction.
Letting $\delta$ decrease to zero gives the second inequality in
(1) weakly, and the nonvanishing already proved makes it strict.

The proof needs the line cover and the boundary branch condition.
It does not rule out velocity lists with both signs as in (1),
or prove that a critical walk at every order admits a line cover.

## Restrictions on other width relations

Write $K$ for the real algebraic numbers. Call a nonzero vector
of nonnegative elements of $K$ a **positive relation** if the
corresponding sum of half-widths lies in $K$. Heights need not be
marked for this definition. We continue under the assumptions of
the theorem, so there is a positive relation on at least four distinct
heights, namely the one from the marks.

**Every two positive relations have the same least and greatest
heights in their supports.** To see this, take their sum and let
$u,v$ be the widths at its least and greatest heights $h_-,h_+$.
For $h=(1-\lambda)h_-+\lambda h_+$ the width is
$$
 b_h=\sqrt{(1-\lambda)u^2+\lambda v^2+
              \lambda(1-\lambda)(h_+-h_-)^2}. \tag{5}
$$
This follows by interpolation of the squared widths as a quadratic
in $h$. More generally (5) holds with any two distinct reference
heights and the corresponding real $\lambda$.

In the positive quadrant the equation for the sum of the relations
gives a connected decreasing analytic graph $v=v(u)$ from a positive
$v$ at $u=0$ to $v=0$ at a positive $u$. Indeed its left side is
strictly increasing and unbounded in either variable, and its value
at the origin is strictly below the required constant. Each
individual relation persists on this graph. The algebraic arc used
above stays on the graph and gives a nontrivial arc there, since
$|a|>1$ gives distinct-height derivatives of the squared widths
that cannot both vanish. The analytic identity theorem applies.

At $u=0$ the partial derivative in $u$ of the combined left side
is exactly the positive coefficient of $u$, since all intermediate
widths have zero partial derivative there. The partial derivative in
$v$ is positive. Hence $v'(0)<0$. Any relation omitting $u$ would
have zero partial derivative in $u$ and positive partial derivative
in $v$, so could not be constant along this graph. Interchanging
$u,v$ proves the other assertion.

**Any three distinct half-widths are linearly independent modulo
$K$ over $K$.** We give the argument since it also applies to heights
outside the support of the marked relation. The single-width exclusion
used above shows every half-width is transcendental.

We use an observation about any real field $L$ containing $K$ and
all squared widths. Each marked width then belongs to $L$. Indeed
adjoin all marked square roots. Any automorphism over $L$ changes
only their signs, and changing even one would strictly decrease
the positive marked sum at our real point. Thus all are fixed in
this finite Galois extension.

First suppose two widths at distinct heights are $u$ and
$v=\alpha u+\beta$, with $\alpha,\beta\in K$ and $\alpha\ne0$.
Take $L=K(u)$. By (5) all squared widths are in $L$, so any marked
width at a third height belongs to $L$. Its square is the polynomial
$$
 C u^2+2\lambda\alpha\beta u+
 \lambda\beta^2+\lambda(1-\lambda)D^2,
 \qquad C=1-\lambda+\lambda\alpha^2,
$$
where $D$ is the distance between the two reference heights and
$\lambda\ne0,1$. This polynomial cannot be a square in $K(u)$.
Indeed a rational square root of a polynomial is polynomial by
unique factorization. If $C\ne0$ a square requires $C>0$ and zero
discriminant, but one quarter of the discriminant is
$-\lambda(1-\lambda)(\beta^2+CD^2)$. If $C=0$, a square requires
$\beta=0$, and $\lambda$ is outside $[0,1]$, giving a negative
constant. This proves the pairwise claim.

Now suppose three widths satisfy a relation over $K$ modulo $K$.
Use the first two as $u,v$ and write the third as
$L_3=du+ev+f$, with $d,e\ne0$ by the pairwise claim. Squaring and
applying (5) gives a conic
$$
 Q_3=L_3^2-(1-\lambda_3)u^2-\lambda_3v^2-
                    \lambda_3(1-\lambda_3)D^2=0. \tag{6}
$$
The mixed coefficient is nonzero. This conic is irreducible even
over the complex algebraic numbers, since a linear factor vanishing
at the real point would give a real algebraic affine relation by
taking its real or imaginary part. Its projective closure is smooth.
The field $K(u,v)$ is its function field, because $u$ is
transcendental and (6) is irreducible. By (5) and the sign argument
every marked width belongs to this field.

Each of those widths must be affine in $u,v$. To verify this, pass
to complex algebraic coefficients and parametrize the smooth conic
by $[U:V:W]$, three independent homogeneous binary quadratics,
with $u=U/W$ and $v=V/W$. Such a parametrization follows by putting
the nonsingular quadratic form in the form $XZ-Y^2$ by a linear
change of coordinates and using $[s^2:st:t^2]$. The square of a width
is a homogeneous quartic divided by $W^2$ by (5). A rational square
root gives a polynomial square root of the numerator, again by
unique factorization, hence a binary quadratic. This is a linear
combination of $U,V,W$. The affine coefficients are real by
conjugation and the absence of a linear equation on the conic.

For every further marked height, distinct from the first three,
write its width as $L_j=d_j u+e_jv+f_j$, again with $d_j e_j\ne0$.
The corresponding conic $Q_j$ vanishes on (6) and is thus $s_j Q_3$
for a nonzero scalar $s_j$. Comparing the mixed and linear terms gives
$$
 d_j e_j=s_jde,\qquad d_j f_j=s_jdf,\qquad e_j f_j=s_jef.
$$
If $f\ne0$ these identities make $L_j$ proportional to $L_3$,
contrary to the pairwise result. There is at least one such further
marked height. Thus $f=0$, and then $f_j=0$ for every such $j$.
Now every marked width is homogeneous linear in $u,v$, including
any of the reference widths that are marked. Their positive marked
sum is a nonzero element of $K$, contradicting the pairwise result.
This proves the assertion for triples.

In particular, two positive relations involving at most four distinct
heights in total are proportional. Otherwise eliminate one coordinate
to get a nontrivial relation on at most three heights. If the marks
involve at most five distinct heights, any nonempty proper submultiset
of them with algebraic sum must take exactly half the multiplicity
at every height. Indeed both this submultiset and its complement
give positive relations. They must share the two extreme heights,
where each therefore has multiplicity one since the original
multiplicities are at most two. Subtracting the two relations leaves
at most three heights, so all remaining coefficients cancel as well.
