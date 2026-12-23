# Independence of translated circle widths

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $K$ be the real algebraic numbers and $A=K(\mathrm i)$ the complex
algebraic numbers. Suppose $R>0$ is transcendental, $Y$ is real, and
$h_1,\ldots,h_m\in K$ are distinct. Write
$$
 y_i=Y+h_i,\qquad w_i=\sqrt{R^2-y_i^2}>0 .
$$
Assume there is a nonzero vector $n\in K^m$ with nonnegative entries and
$$
                         \sum_i n_i w_i=C\in K.                 \tag{1}
$$
In particular $C>0$. The list may include heights with $n_i=0$.

**Theorem.** The numbers $w_1,\ldots,w_m$ are linearly independent over
$K$. Consequently, for every $b\in K^m$ and $B\in K$,
$$
               \sum_i b_i w_i=B
               \quad\Longleftrightarrow\quad b=(B/C)n.          \tag{2}
$$
In particular every positive relation on any finite collection of
positive widths at heights in $Y+K$ has the same support and the same
coefficients after division by its value. Apply the theorem to the
union of the lists, extending each coefficient vector by zeros.

[Linear independence and proportionality in Lean](../../TDCSG/CriticalRadius/WidthIndependence.lean)

The proof uses the
[valuation argument for circle equations](height-degree.md#a-single-valuation-for-all-the-slice-fields)
and a [derivation of the real field](../../TDCSG/Family/RealDerivation.lean).
The key step turns a linear dependence among widths into a constant
product of unit complex numbers. Differentiating both identities gives
two independent equations in the reciprocal widths.
[Circle products](../../TDCSG/CriticalRadius/WidthProduct.lean) ·
[Derivatives](../../TDCSG/CriticalRadius/WidthDerivative.lean) ·
[Reciprocal widths](../../TDCSG/ForMathlib/InverseWidths.lean)

## Signs at the zeros of the radius

Suppose $c\in K^m$ satisfies
$$
                           \sum_i c_iw_i=0.                     \tag{3}
$$
For a valuation subring $V$ of $\mathbb C$ containing $A$, let
$\mathfrak m$ be its maximal ideal. We identify $A$ with its image in
the residue field, since every nonzero element of $A$ is a unit of $V$.
A complex number belonging to every such $V$ lies in $A$. Indeed,
if it were transcendental over $A$, a
[valuation vanishing on its inverse](../../TDCSG/ForMathlib/CirclePlace.lean)
would exclude the number. Here we use that $A$ is algebraically closed.

First suppose $R\in\mathfrak m$. By
$(w_i-\mathrm i y_i)(w_i+\mathrm i y_i)=R^2$, choose
$\varepsilon_i\in\{1,-1\}$ with
$$
                 w_i-\mathrm i\varepsilon_i y_i\in\mathfrak m .
$$
Such a factor exists even before we know that the two factors lie
in $V$. Otherwise both inverses would belong to $V$.
Now (1) gives
$$
 C-\mathrm i\sum_i n_i\varepsilon_i h_i
        -\mathrm iY\sum_i n_i\varepsilon_i\in\mathfrak m .
$$
The constant term has positive real part, so $\sum_i n_i\varepsilon_i$
is nonzero. Thus $Y\in V$ and its residue
$$
                  z=\frac{-\mathrm iC-\sum_i n_i\varepsilon_i h_i}
                                {\sum_i n_i\varepsilon_i}
$$
is a nonreal element of $A$. Every $y_i$ is a unit, $w_i$ lies in $V$,
and the complementary factor $w_i+\mathrm i\varepsilon_i y_i$ has
nonzero residue $2\mathrm i\varepsilon_i(z+h_i)$. Reducing (3) now gives
$$
             z\sum_i c_i\varepsilon_i+\sum_i c_i\varepsilon_i h_i=0 .
$$
Both sums are real, hence
$$
                         \sum_i c_i\varepsilon_i=0.             \tag{4}
$$
This holds for the signs at every such $V$.

## Constant products on the unit circle

Set
$$
                   u_i=\frac{w_i+\mathrm i y_i}{R},\qquad
                   u_i^{-1}=\frac{w_i-\mathrm i y_i}{R}.
$$
When $R\in\mathfrak m$, the preceding computation says exactly that
$u_i R^{\varepsilon_i}$ is a unit of $V$.

We claim that whenever $R\notin\mathfrak m$, all $u_i$ are units of $V$.
In this case $R^{-1}\in V$. It suffices to prove $Y/R\in V$, for then
$y_i/R\in V$ and $(w_i/R)^2=1-(y_i/R)^2\in V$, so $w_i/R\in V$ as well.
In a valuation subring an element whose square belongs to the subring
belongs to it, by multiplying by the inverse if necessary.

Suppose instead $Y/R\notin V$. Then $R/Y$ and $1/Y$ are in
$\mathfrak m$. Each $y_i/Y$ has residue one and each $w_i/Y$ has
square of residue $-1$, hence residue $\pm\mathrm i$. Fix an index $k$
and put $a=w_k/y_k$. It has residue $\pm\mathrm i$. We have
$$
 \frac{(w_i-a y_i)(w_i+a y_i)}{Y}
      =\left(\frac{R}{y_k}\right)^2\frac{y_k^2-y_i^2}{Y}
      \in\mathfrak m,
$$
since $R/y_k\in\mathfrak m$ and
$(y_k^2-y_i^2)/Y=(h_k-h_i)(y_k+y_i)/Y\in V$.
One of $(w_i\pm a y_i)/Y$ is a unit by its residue. Cancelling it puts
the other **undivided** factor in $\mathfrak m$, say
$w_i-\delta_i a y_i\in\mathfrak m$ with $\delta_i\in\{1,-1\}$.
By (1),
$$
 C-a\sum_i n_i\delta_i h_i-aY\sum_i n_i\delta_i\in\mathfrak m .
$$
The last sum must be zero, since otherwise $Y\in V$ despite
$1/Y\in\mathfrak m$. The remaining congruence makes $C$ purely
imaginary, a contradiction. This proves the claim.

For any integer vector $p$ satisfying $\sum_i p_i\varepsilon_i=0$
at every valuation above $R=0$, the product $\prod_i u_i^{p_i}$
is therefore a unit in every $V$ containing $A$. At a zero of $R$
the powers of $R$ cancel, and elsewhere each factor is a unit.
Consequently
$$
                         \prod_i u_i^{p_i}\in A^\times .         \tag{5}
$$
To use this for (3), express $c_i=\sum_j a_j p_{ji}$ with
$p_{ji}\in\mathbb Z$ and $a_j\in K$ linearly independent over
$\mathbb Q$. Take a rational basis of the span of the coefficients
and divide its elements by a common denominator. By (4) each row
$p_j$ satisfies the sign condition and gives a product (5).

## Two equations for the reciprocal widths

Take a rational derivation $D$ of $\mathbb R$ with $D R=1$, which
exists by transcendence. Extend it to $\mathbb C$ by applying it to
real and imaginary parts. This is a derivation by complex multiplication
and it vanishes on $A$. Write $v=D Y$. Differentiating the circle
equations gives
$$
                       D w_i=\frac{R-vy_i}{w_i}.
$$
We have $|v|>1$. Otherwise $R-vy_i>0$ for every $i$ by $|y_i|<R$,
contradicting $\sum_i n_i D w_i=0$ from (1).

The logarithmic derivative of $u_i$, meaning the quotient of its
derivative by itself, is
$$
 \frac{D u_i}{u_i}
 =\frac{D w_i+\mathrm i v}{w_i+\mathrm i y_i}-\frac1R
 =\frac{\mathrm i(Rv-y_i)}{R w_i}.
$$
Differentiate (5) for each row $p_j$ and divide by the nonzero product.
The resulting equation is $\sum_i p_{ji}D u_i/u_i=0$, also for
negative exponents by the rule for inverses. Multiply by $a_j$ and
sum over $j$. Together with the derivative of (3) this gives
$$
 \sum_i c_i\frac{Rv-y_i}{w_i}=0,\qquad
 \sum_i c_i\frac{R-vy_i}{w_i}=0 .
$$
The two affine polynomials in $y_i$ are independent since
$R(1-v^2)\ne0$. Thus
$$
             \sum_i\frac{c_i}{w_i}=0,\qquad
             \sum_i\frac{c_i h_i}{w_i}=0.                       \tag{6}
$$

## Excluding a pole of a reciprocal width

Fix $i$ with $c_i\ne0$. We show that $1/w_i$ belongs to every $V$
as above. Otherwise $w_i\in\mathfrak m$. The first equation in (6)
forces another $j\ne i$ with $c_j\ne0$ and $w_j\in\mathfrak m$.
But then
$$
            (h_j-h_i)(2Y+h_i+h_j)=w_i^2-w_j^2\in\mathfrak m .
$$
It follows that $Y$ has residue $-(h_i+h_j)/2$. No other width can
belong to $\mathfrak m$, by the same identity and distinctness of
the offsets. Subtracting $h_i$ times the first equation in (6) from
the second leaves exactly one summand outside $V$, namely
$c_j(h_j-h_i)/w_j$. This is impossible.

Thus $1/w_i\in A$, so $w_i\in K$ and $R-vy_i=0$. Two distinct indices
with nonzero coefficients are impossible since $v\ne0$. A single
nonzero coefficient is excluded by (3) and positivity of the width.
This proves independence. Subtracting $(B/C)$ times (1) proves (2).

## Consequences for a critical line walk

At a transcendental critical radius the
[positive boundary width relation](inward-velocities.md#restriction-to-heights-approaching-the-boundary)
of an infinite parallel slice walk gives (1), after grouping equal
heights. Every other such relation using the same coset $Y+K$ is
proportional to it, including relations from different walks or from
subsets recurrent on a tail. In particular every such boundary list
must contain the entire support of (1). Dividing the rational coefficients by
their sum makes the resulting weights unique on that support.
[Mandatory boundary heights in Lean](../../TDCSG/CriticalRadius/MandatoryHeights.lean)

Under the [boundary branch hypotheses](boundary-branches.md#result),
the marked relation has total multiplicity at least eight and each
height has multiplicity at most two. Every proper nonempty submultiset
of its marks with algebraic sum must contain exactly half the marks at
each height, by (2). Thus a single height of multiplicity one precludes
any such submultiset. Also every proper subset of the distinct
supported widths is independent modulo $K$, since an algebraic sum
supported on it would violate (2).

These conclusions concern exact relations. They do not exclude a
sequence of changing algebraic constants converging to a transcendental
partial sum of widths.

## Algebraic thresholds at a jump of any size in cycle rank

The following application is a written proof outside Lean. Use the
[finite interval graph and threshold function](interval-deformation.md#local-minima-of-the-radius-as-the-offset-varies)
there. The shifts and the offsets $h_i$ of the labels are real algebraic.
Write $f(u)$ for the least radius permitting an infinite component at
transverse offset $u$. Assume this radius is finite at some offset, so
it is finite, positive and attained at every offset. Write $x_u$ for the
outward endpoint vector at $(f(u),u)$. The two entries on an active label
$i$ are both $\sqrt{f(u)^2-(u+h_i)^2}$. Let $c_u$ be the rational rank of
the signed traversal counts of cycles admitting a positive interval of
translations at $x_u$.

**Theorem.** Suppose $c_u=c_a+k$ on an open interval immediately to
one side of $a$, for any integer $k>0$. Then $a$ and $f(a)$ are both
algebraic. More generally the conclusion holds if there is a sequence
$u\to a$ with $c_u>c_a$ for which only finitely many modules of
positive-width cycles occur. Here the module is the span of the
cycle columns over the group ring of the shifts, computed at a
sufficiently small positive erosion of $x_u$.

This extends the
[argument for a jump of one](interval-deformation.md#algebraic-offsets-at-a-change-of-one-in-cycle-rank).
The point $a$ need not be a local minimum, and ties between translated
endpoints are allowed.

### Selecting two relations

If there is a singleton label at $a$, then $a=\sigma f(a)-h_j$ for
some $j$ and $\sigma=\pm1$. Delete all singleton labels. A tail of
an injective ray survives, and the threshold at $a$ stays the same.
The remaining graph gives a positive algebraic sum of widths by the
[endpoint count](interval-deformation.md#the-integer-that-decreases),
which uses only finiteness below the threshold at that offset. Along
$u=\sigma r-h_j$ each squared width in this sum is
$-2\sigma(h_i-h_j)r-(h_i-h_j)^2$. Every such affine function has
positive slope since it is positive at $r=f(a)$. Thus the equation
isolates $f(a)$ in a semialgebraic set over $K$, proving $f(a)\in K$
and then $a\in K$.

Otherwise the list of positive labels stays fixed near $a$ by
continuity of $f$. Omit empty labels. On an adjacent interval of
constant rank, after shortening it, a
[single cycle module](interval-deformation.md#one-formula-for-the-cycles)
works throughout. That argument uses just constancy of rank, since
the module at each threshold can be computed in a fixed small erosion
throughout a neighborhood of that threshold on the interval. In the
sequence version, pass to a subsequence with a single module and a
single rank $c_a+k$, $k>0$.

Choose a cutoff $M$ bounding all finite component sizes at $x_a$ for
every choice of open and closed endpoints. Let $H_M$ integrate the
reciprocal of component size on components larger than $M$, using zero
on infinite ones. Let $F_M$ be total vertex length minus total edge
length minus the reciprocal-size integral on components of size at
most $M$. Use the
[functions of moving endpoints](interval-deformation.md#moving-endpoints-and-two-component-cutoffs)
$$
 B^-(w)=D(w-\varepsilon\mathbf1)+2\varepsilon c_a,\qquad
 A(w)=F_M(w)+B^-(w),
$$
where $D$ is total discarded length and $\varepsilon>0$ is a fixed
small rational erosion preserving rank $c_a$ near $x_a$. Let $B^+$
be the [determinant formula](interval-cycle-rank.md#a-fixed-module-and-its-width)
for the single module along the sequence, and set $G=B^+-B^-$.

For each selected $u$ sufficiently close to $a$, take generic finite
systems tending to $x_u$ of rank exactly $c_a+k$. These exist by
small strict erosion and a still smaller generic perturbation keeping
a basis of positive cycles. Near $x_u$ the function $B^+$ gives $D$
on these approximations. Indeed a fixed sufficiently small erosion
at $x_u$ computes that module locally, and on the approximations
the entire erosion down to it has the same rank. The determinant
formula undoes the erosion by adding twice its size times the rank.
Thus on the approximations, locally,
$$
                 G=D-B^-,\qquad H_M=A+G .                       \tag{7}
$$
The second identity passes to $x_u$ and then $x_a$ by continuity.
We have $H_M(x_a)=A(x_a)=0$, hence $G(x_a)=0$.

On the approximations the coordinate derivatives of $G$ are
nonnegative integers by the comparison of discarded lengths at two
erosions. They sum to $2k$ by uniform erosion. Those of $H_M$ are
nonpositive integers with sum at most $-2$ by
[the endpoint and diagram counts](interval-deformation.md#period-ranks-in-the-diagram-of-large-components),
using equations (2) and (5) there. Thus $-\partial A$ dominates
$\partial G$ coordinatewise and has strictly larger total.

Both $A$ and $G$ use fixed finite lists of affine formulas with
algebraic constants. Select the same pair of formulas along a
subsequence of approximations for each $u$, then along a subsequence
of offsets. The formulas give the values at the selected $x_u$ and
at $x_a$ by continuity. Group the two ends of every label and all
labels of the same height together. Writing $b_i(u)$ for the
distinct-height widths, we obtain
$$
 \begin{aligned}
    G(x_u)&=\sum_i p_i\bigl(b_i(u)-b_i(a)\bigr),\\
    A(x_u)&=-\sum_i n_i\bigl(b_i(u)-b_i(a)\bigr),
 \end{aligned}
$$
where $0\le p_i\le n_i$ are integers, $\sum_i p_i=2k$ and
$\sum_i n_i\ge 2k+2$. The vanishing of the formulas at $x_a$ gives
both $\sum_i p_i b_i(a)\in K$ and $\sum_i n_i b_i(a)\in K$.

### Proportionality forces a negative count

At each selected $x_u$ the extra discarded length $G(x_u)$ is strictly
positive. Fix $u$ and choose $0<\delta<\varepsilon$ so that $c_a+k$
independent cycles survive erosion of $x_u$ by $2\delta$. Erosion by
$\delta$ preserves that rank on sufficiently close approximations.
All $c_a+k$ positive discarded widths there exceed $2\delta$, by the
[erosion rule](interval-cycle-rank.md#fundamental-cycles-in-a-uniformly-finite-graph).
The function $B^-$ counts just the $c_a$ widths exceeding
$2\varepsilon$, so $G(x_u)\ge 2k\delta$ by continuity.

Suppose $f(a)$ is transcendental. Applying (2) at $x_a$ gives
$n_i=\lambda p_i$ for every $i$, with
$\lambda=(\sum_i n_i)/(2k)>1$. Consequently (7) yields
$$
                 H_M(x_u)=(1-\lambda)G(x_u)<0 ,
$$
contradicting nonnegativity. Thus $f(a)$ is algebraic. With this
radius fixed, $\sum_i p_i\sqrt{f(a)^2-(u+h_i)^2}$ is strictly concave
near $a$, since every width has negative second derivative and some
$p_i>0$. Its value at $a$ is algebraic, so its level set near $a$
has at most two points and is semialgebraic over $K$ on a sufficiently
small interval with algebraic endpoints. Hence $a$ is algebraic.

## Accumulation near a transcendental local minimum

Let $z$ be a local minimum of $f$ with $f(z)$ transcendental. On every
[descending side](interval-deformation.md#the-cycle-rank-must-change-on-the-descending-side)
there are offsets $a$ arbitrarily close to $z$ with **both $a$ and
$f(a)$ algebraic**. This follows without a bound on the excess of
multiplicity over period rank.

Indeed, near $z$ on that side the ranks are strictly greater than $c_z$
and are constant on no whole adjacent interval, by the linked result.
There are finitely many possible ranks, bounded by the number of edge
types. Take the largest rank occurring arbitrarily close to $z$ on
the side and shorten the interval so that no larger rank occurs.
Its locus is open there by persistence of positive-width cycles.
Choose offsets in this locus tending to $z$. The nearer endpoint of
each corresponding maximal open interval lies strictly between the
chosen offset and $z$, since the locus contains no entire interval
adjacent to $z$. At that endpoint the rank is strictly lower. Apply
the jump theorem to these endpoints, which tend to $z$.

The theorem allows infinitely many different modules to occur along
the selected intervals. Algebraicity of the accumulating thresholds
does not imply algebraicity of their limit.
