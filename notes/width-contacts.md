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
[Slice relation](../TDCSG/CriticalRadius/SliceRelation.lean) ·
[Height field](../TDCSG/CriticalRadius/HeightField.lean) ·
[Slice width field](../TDCSG/CriticalRadius/SliceWidthField.lean)

## Positive sums and individual contacts

Suppose finitely many nonnegative real numbers $w_i$ have $w_i^2\in F$ for
a real subfield $F$, and $\sum_i q_i w_i\in F$ with nonnegative rational
coefficients $q_i$. The extension obtained by adjoining the $w_i$ is the
splitting field of their square-root polynomials, hence finite Galois. Each
automorphism sends each $w_i$ to $w_i$ or $-w_i$. The terms of the sum
can only decrease in the real embedding, and the sum is fixed. Consequently
every $w_i$ with $q_i>0$ is fixed by every automorphism and belongs to $F$.
[Positive radical descent](../TDCSG/ForMathlib/PositiveRadicals.lean) ·
[Degree bounds](height-degree.md#the-polynomial-of-the-relation)

At the critical radius, there is a finite rational convex combination of
positive widths at boundary heights with value $C\in K$, $C>0$.
With $F=K(R^2,Y)$, every squared width lies in $F$. Descent puts every
positively weighted width in $F$ individually.
[Positive width relation](../TDCSG/CriticalRadius/SliceRelation.lean) ·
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
[Physical contacts and their fields](../TDCSG/CriticalRadius/WidthContacts.lean)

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
[Weak inward persistence](../TDCSG/CriticalRadius/IntervalInwardPersistence.lean) ·
[Radius cutoff](../TDCSG/CriticalRadius/IntervalInwardCutoff.lean) ·
[Boundary slice forcing](../TDCSG/CriticalRadius/SliceRelation.lean) ·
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
[Linear radical velocities](../TDCSG/CriticalRadius/LinearRadicals.lean) ·
[Width membership by transverse sign](../TDCSG/CriticalRadius/SliceWidthField.lean)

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
[Square criterion](../TDCSG/ForMathlib/PairRadicals.lean) ·
[Algebraic translated squared widths](../TDCSG/CriticalRadius/SliceWidthField.lean)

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
[Pair radicals](../TDCSG/ForMathlib/PairRadicals.lean) ·
[Boundary pairs](../TDCSG/CriticalRadius/PairWidths.lean)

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
At order seven, the [crossing exclusion](seven-tip.md) forces $s>1.71$
for any such common-boundary witness, even without a frame hypothesis.
[Frame-line reduction](../TDCSG/Family/FrameReturnTube.lean) ·
[Orbit-closure pair criterion](../TDCSG/Family/PairContacts.lean)

### A written criterion for the one-height field

Under the same transcendental-radius hypotheses, $R^2\in K(Y)$ holds
exactly when there is a pair of distinct circle points with algebraic
displacement at heights in $Y+K$. The direction from the pair to field
membership is the subtraction argument above. The following reverse
direction is a written proof.

Assume $R^2\in K(Y)$, take one positive boundary width in $K(Y)$, and
write it as $P(Y)/Q(Y)$ in lowest terms. For each positively weighted
width $w_i$ in the positive relation, the difference
$w_i^2-(P/Q)^2=f_i(Y)$ is affine. Since $w_i\in K(Y)$ by descent and
$(Qw_i)^2=P^2+Q^2 f_i$, integral closedness of $K[Y]$ gives
$P_i=Qw_i\in K[Y]$. The positive relation becomes
$\sum_i q_i P_i=CQ$, with $C\in K$ and $C>0$.

If an irreducible polynomial $g$ divides $Q$, it is coprime to $2P$.
From $P_i^2-P^2=Q^2 f_i$, choose $\varepsilon_i\in\{-1,1\}$ so that
$g$ divides $P_i-\varepsilon_i P$ and is coprime to
$P_i+\varepsilon_i P$. Reducing the relation modulo $g$ gives
$\sum_i q_i\varepsilon_i=0$. It follows that
$$
 C=Q\sum_i \frac{q_i f_i}{P_i+\varepsilon_i P}.
$$
Clearing the denominators and reducing modulo $g$ gives a contradiction,
since $C$ is a nonzero constant and the denominators are coprime to $g$.
Therefore $Q$ is constant. Every other field-valued width at an algebraic
translate of $Y$ also has polynomial square, hence is polynomial.

Take the field-valued widths $w_+,w_-$ at the positive and negative
boundary heights. Their squared difference is a nonconstant affine
polynomial, so one of $w_++w_-$ and $w_+-w_-$ is constant. Choosing the
horizontal signs accordingly gives the claimed circle pair with algebraic
displacement. The pair theorem forces the sum to be the constant factor.
