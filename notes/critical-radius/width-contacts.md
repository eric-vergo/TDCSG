# Boundary widths and their fields at the critical radius

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $K$ be the field of real algebraic numbers and $R$ the equal-disk
critical radius at an order $n\ne 0$. Consider a switch walk that visits
infinitely many distinct positions in the closed disk of radius $R$ about
its phase $p$. Suppose its centres $a_i$ lie on finitely many lines parallel
to a unit direction $V$. Set
$$
 y_i=\operatorname{Im}((a_i-p)/V),\qquad
 b(y)=\sqrt{R^2-y^2}\quad (|y|\le R).
$$
A boundary height is a height visited arbitrarily close to the disk boundary
on every tail of the walk. The direction $V$ is algebraic, and the
differences $y_i-y_j$ lie in $K$. Thus the choice of reference height $Y$
among the visited heights or their algebraic translates gives the same fields
$K(Y)$ and $K(R^2,Y)$. If $R$ is transcendental, all those choices of $Y$ are
transcendental.
[Slice relation](../../TDCSG/CriticalRadius/SliceRelation.lean) ·
[Height field](../../TDCSG/CriticalRadius/HeightField.lean) ·
[Slice width field](../../TDCSG/CriticalRadius/SliceWidthField.lean)

## Positive sums and individual contacts

Suppose finitely many nonnegative real numbers $w_i$ have $w_i^2\in F$ for
a real subfield $F$, and $\sum_i q_i w_i\in F$ with nonnegative rational
coefficients $q_i$. The extension obtained by adjoining the $w_i$ is the
splitting field of their square-root polynomials, hence finite Galois. Each
automorphism sends each $w_i$ to $w_i$ or $-w_i$. The terms of the sum
can only decrease in the real embedding, and the sum is fixed. Consequently
every $w_i$ with $q_i>0$ is fixed by every automorphism and belongs to $F$.
[Positive radical descent](../../TDCSG/ForMathlib/PositiveRadicals.lean) ·
[Degree bounds](height-degree.md#the-polynomial-of-the-relation)

At the critical radius, there is a finite rational convex combination of
positive widths at boundary heights with value $C\in K$, $C>0$.
With $F=K(R^2,Y)$, every squared width lies in $F$. Descent puts every
positively weighted width in $F$ individually.
[Positive width relation](../../TDCSG/CriticalRadius/SliceRelation.lean) ·
[Inward velocities](inward-velocities.md#positive-width-relation)

For any boundary height, take a sequence on that height along which the
physical disk label is constant and the boundary is approached. A convergent
subsequence has an offset $z$ of norm $R$ and a label $d$ equal to one of
the two disk centres. The physical point $d+z$ lies in the closure of the
original orbit and has infinite orbit. In the slice coordinates, the
negative offset $-z$ has height $y$ and horizontal coordinate of absolute
value $b(y)$. If $b(y)\in F$, algebraicity of $d$, $V$, and $y-Y$ puts
both physical coordinates in $F$. Conversely the coordinates recover
$R^2=|z|^2$ and the height $y$, hence $Y$, over $K$. Thus each positively
weighted height has a physical contact whose two coordinates generate
exactly $K(R^2,Y)$ over $K$.
[Physical contacts and their fields](../../TDCSG/CriticalRadius/WidthContacts.lean)

## Stationary widths in both directions

The weak inward persistence theorem allows a rational-linear velocity $D$
that vanishes on $K$ and satisfies $D b(y)\le 0$ on each positive boundary
width. For every transverse multiplier $\sigma$, some positive boundary
width satisfies $D b(y)=0$ and $\sigma y\ge 0$. Otherwise the stationary
full-width slices all have $\sigma y<0$. Moving the disk centre slightly
towards those slices decreases their distance to the centre. The shrinking
widths already provide clearance, and the slices away from boundary contact
have a uniform margin on a tail. With finitely many slices, one common
transverse shift and a small radius decrease preserve an infinite component,
contradicting criticality.
[Weak inward persistence](../../TDCSG/CriticalRadius/IntervalInwardPersistence.lean) ·
[Radius cutoff](../../TDCSG/CriticalRadius/IntervalInwardCutoff.lean) ·
[Boundary slice forcing](../../TDCSG/CriticalRadius/SliceRelation.lean) ·
[Inward velocities](inward-velocities.md)

Take any real subfield $F$ containing $K$ and the squared widths of
the positive boundary slices. Radical descent rules out a nonzero
nonnegative rational combination of widths outside $F$ landing in $F$.
Finite separation then gives a rational-linear $D$ vanishing on $F$ and
strictly negative on all those outside widths. Thus each stationary width
given by the geometric theorem lies in $F$. When $R$ is transcendental,
each visited height is transcendental and in particular nonzero. Taking
$\sigma=1$ and $-1$ therefore gives one positive boundary width in $F$
at a strictly positive height and one at a strictly negative height.
[Linear radical velocities](../../TDCSG/CriticalRadius/LinearRadicals.lean) ·
[Width membership by transverse sign](../../TDCSG/CriticalRadius/SliceWidthField.lean)

## An algebraic squared width at any translated height

For any real $Y$ differing algebraically from a visited height, if
$R^2-Y^2\in K$, then $R\in K$. The result allows any sign of $R^2-Y^2$.
To see this, suppose $R$ is transcendental. Then $Y$ is transcendental, and
for each visited $Y+h$ the square of the width is
$$
 R^2-(Y+h)^2=(R^2-Y^2)-2hY-h^2\in K(Y),\qquad h\in K.
$$
For $h\ne 0$ this is a nonconstant affine polynomial in $Y$, which
cannot be a square of an element of $K(Y)$. A rational function with
polynomial square is a polynomial, and a polynomial square has even degree.
But with $F=K(Y)$, a boundary width in $F$ on the side opposite to $Y$
gives such a square with $h\ne 0$. Consequently $R$ is algebraic exactly
when the half-width at any given visited height is algebraic.
[Square criterion](../../TDCSG/ForMathlib/PairRadicals.lean) ·
[Algebraic translated squared widths](../../TDCSG/CriticalRadius/SliceWidthField.lean)

## Pairs of circle points and an orbit-closure application

Suppose $R$ is transcendental. Let two distinct points $(u,y)$ and
$(v,z)$ on the circle $x^2+t^2=R^2$ have algebraic displacement, and
suppose $y$ differs algebraically from a visited height. Their
longitudinal and transverse displacements are both nonzero. Subtracting
their circle equations expresses $u$ as an affine polynomial in $y$
over $K$, so $R^2\in K(y)$. The discriminant of the quadratic for the
squared width at a translate $y+h$ vanishes only at $h=0$ or $h=z-y$.
Thus the two opposite-sign boundary heights with widths in $K(y)$ must
be $y,z$, and each has a physical contact generating the slice field.
The positive width relation also forces $u,v$ to have opposite signs.
If their signs agreed, the two possible widths in the relation would differ
algebraically, making each algebraic. Hence the given points are in opposite
open quadrants and their squared distance exceeds $2R^2$.
[Pair radicals](../../TDCSG/ForMathlib/PairRadicals.lean) ·
[Boundary pairs](../../TDCSG/CriticalRadius/PairWidths.lean)

For the family application, start from a seed with infinite orbit at $R$.
At a radius $s\ge R$, suppose the seed lacks a small frame basis, meaning
that independent frame displacements do not occur at arbitrarily small
scales. The orbit closure at $s$ then lies on finitely many frame lines.
At any one of its limit points, two distinct algebraic centres at distance
$R$ determine a pair in the transverse and longitudinal coordinates of
an algebraic line direction. Their separation exceeds $\sqrt{2}R$ if
$R$ is transcendental. Thus a pair at separation at most $\sqrt{2}R$
forces algebraicity under these hypotheses. For the two physical centres,
this gives the conditional common-boundary result when $R\ge\sqrt{2}$.
At order seven, the [crossing exclusion](../order-seven/seven-tip.md) forces $s>1.71$
for any such common-boundary witness, even without a frame hypothesis.
[Frame-line reduction](../../TDCSG/Family/FrameReturnTube.lean) ·
[Orbit-closure pair criterion](../../TDCSG/Family/PairContacts.lean)

### When the squared radius belongs to the field of one height

Suppose $R$ is transcendental. For a visited height $Y$, the following
three conditions are equivalent.

1. $R^2\in K(Y)$.
2. Two distinct points on the circle have algebraic displacement and
   heights in $Y+K$.
3. There are boundary heights $y>0>z$ with $y^2,z^2<R^2$ and
   $b(y)+b(z)\in K$.

The third condition gives the second by taking $(-b(y),y)$ and
$(b(z),z)$. The subtraction argument above gives the first from the
second. To prove the remaining implication, take $y\in Y+K$ with $|y|\le R$.
We show that if $b(y)\in K(Y)$, then $b(y)$ is affine in $Y$.

Write the positive relation as $\sum_i q_i w_i=C\ne0$ with
$w_i=b(Y+a_i)$ and $a_i,q_i,C\in K$. Let $u=b(y)$ and $a=y-Y\in K$.
Take a valuation subring $A$ of $\mathbb R$ containing $K$, with maximal
ideal $\mathfrak m$. We claim that $t,tY\in A$ implies $tu\in A$.
Otherwise $(tu)^{-1}\in\mathfrak m$, so
$$
 \frac{(w_i-u)(w_i+u)}{u}
 = t(a-a_i)(2Y+a+a_i)(tu)^{-1}\in\mathfrak m.
$$
If both factors $w_i\pm u$ were outside $\mathfrak m$, both inverses
would lie in $A$. Cancelling each factor in turn would put both
$(w_i\pm u)/u$ in $\mathfrak m$, although their difference is $2$.
Thus $w_i-\varepsilon_i u\in\mathfrak m$ for some signs
$\varepsilon_i$. Summing gives
$C-(\sum_i q_i\varepsilon_i)u\in\mathfrak m$. The coefficient of $u$
cannot vanish because $C$ is a nonzero constant. Hence $u\in A$,
contradicting $tu\notin A$.

Now let $u=P(Y)/Q(Y)$ in lowest terms. If $Q$ is nonconstant, there is
a valuation subring containing $K[Y]$ with $Q(Y)$ in its maximal ideal.
Taking $t=1$ puts $u$ in this subring, so $P(Y)$ also lies in the maximal
ideal, contradicting Bézout's identity. Thus $u$ is polynomial. Write
$u=f+Y D(Y)$ with $f\in K$. When $Y\in A$ we have $D(Y)\in A$
directly, and otherwise the bound with $t=1/Y$ gives the same result.
A nonconstant $D$ would make $D(Y)$ transcendental, so some valuation
subring containing $K$ would exclude $D(Y)$ by putting its inverse in
the maximal ideal. This proves the affine claim.
[Valuation subrings](../../TDCSG/ForMathlib/CirclePlace.lean) ·
[Width bound and affine form](../../TDCSG/ForMathlib/WidthValuation.lean)

If $R^2\in K(Y)$, the stationary widths in both directions give positive
half-widths $b(y),b(z)\in K(Y)$ at boundary heights $y>0>z$. Write
these widths as affine polynomials in $Y$. Comparing the quadratic
coefficients in $b(y)^2+y^2=b(z)^2+z^2$ shows that their slopes have
equal squares. Equal slopes would give an algebraic difference, contrary
to the opposite-sign conclusion for the two points with positive
horizontal coordinates. Thus the slopes cancel and $b(y)+b(z)\in K$.
[Both equivalences](../../TDCSG/CriticalRadius/HeightPair.lean)

## The radius in the common field of slice widths

Let $r$ be any real radius and set $s=r^2$. Take all reference heights $Y$
for which a finite rational combination of admissible half-widths at
heights $Y+h_i$, with $h_i\in K$, has a positive algebraic value $C$.
Adjoin $s$, every such $Y$, and every half-width at an algebraic
translate of each such $Y$ with nonnegative squared width, over the
complex algebraic numbers $K_{\mathbb C}$. The resulting field contains
$r$ exactly when $r$ is algebraic. At $r=R$, the positive width relation
makes every signed height of every infinite critical parallel slice
walk eligible. A half-width with coefficient zero can be added to a
relation, including a half-width that vanishes.
[Common field of slice widths](../../TDCSG/CriticalRadius/CommonRadiusField.lean)

For transcendental $r$, fix a valuation subring of $\mathbb C$
containing $K_{\mathbb C}$ in which $s^{-1}$ is absent. For each
relation, write the circle equations in the form
$$
 (w_i-e_i(Y+h_i))(w_i+e_i(Y+h_i))=s,\qquad e_i\in\{\mathrm i,-\mathrm i\}.
$$
Choose the sign at each index so the first factor is in the maximal
ideal. The relation determines the residue of $Y$, since the signed
sum $\sum_i q_i e_i h_i$ is purely imaginary and differs from $C$.
Each complementary factor is a unit. If it also lay in the maximal
ideal, the residue of $Y$ would equal $-h_i$ and the translated purely
imaginary sum $\sum_j q_j e_j(h_j-h_i)$ would equal $C$.

Adjoin the coordinates and the inverses of the complementary factors
as an algebra, inside the same valuation subring. The quotient by
$(s)$ is a copy of $K_{\mathbb C}$. The first factors vanish there,
and the linear relation then makes $Y$, the widths and the inverses
constants. This remains true for any finite union of the generators
from different relations. The ideal is proper since $s^{-1}$ is
absent, so $s$ is prime in each such algebra. A square in its fraction
field has even multiplicity at $s$. Every field element uses a finite
set of generators, so $s$ has no square root in the common field.
[Choice of valuation and signs](../../TDCSG/ForMathlib/CirclePlace.lean) ·
[Primality and the common field at a fixed valuation](../../TDCSG/ForMathlib/CirclePrime.lean)

In particular $R\in K(R^2,Y)$ exactly when $R$ is algebraic. For a
transcendental $R$, the quadratic $X^2-R^2$ gives degree two over
$K(R^2,Y)$, so the tower law makes the degree of $R$ over $K(Y)$ even.
Thus an odd degree of the radius over the field of a signed height
forces algebraicity.
[Individual slice field](../../TDCSG/CriticalRadius/RadiusField.lean) ·
[Odd degree of the radius](../../TDCSG/CriticalRadius/RadiusDegree.lean)

### Equal-radius circle intersections and their orbits

Take any two distinct algebraic centres $c,d\in\mathbb C$ and a point
$p$ at distance $r$ from both. The common radius field contains $p$
and both its real coordinates. Indeed, put $D=|d-c|$ and
$u=(d-c)/D$. Both are algebraic. In the coordinate $z=(p-c)/u$ the
centres are $0,D$, so $|z|=|z-D|=r$ gives
$$
 \operatorname{Re}z=D/2,\qquad (\operatorname{Im}z)^2+(D/2)^2=r^2.
$$
The single half-width $D/2$ is positive and algebraic, so the field
contains $\operatorname{Im}z$ even in the tangent case. Returning to
$p=uz+c$ preserves coordinate membership. Every point of an equal-disk
orbit of $p$ at any positive order is also an affine image of $p$ with
algebraic coefficients. The field therefore contains both coordinates
of every such orbit point, even when the orbit uses a different disk radius.
[Circle intersections and orbit coordinates](../../TDCSG/CriticalRadius/CommonCirclePoints.lean)
