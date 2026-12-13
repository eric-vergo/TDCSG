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

[Linear independence and proportionality in Lean](../TDCSG/CriticalRadius/WidthIndependence.lean)

The proof uses the
[valuation argument for circle equations](height-degree.md#a-single-valuation-for-all-the-slice-fields)
and a [derivation of the real field](../TDCSG/Family/RealDerivation.lean).
The key step turns a linear dependence among widths into a constant
product of unit complex numbers. Differentiating both identities gives
two independent equations in the reciprocal widths.
[Circle products](../TDCSG/CriticalRadius/WidthProduct.lean) ·
[Derivatives](../TDCSG/CriticalRadius/WidthDerivative.lean) ·
[Reciprocal widths](../TDCSG/ForMathlib/InverseWidths.lean)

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
[valuation vanishing on its inverse](../TDCSG/ForMathlib/CirclePlace.lean)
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
[Mandatory boundary heights in Lean](../TDCSG/CriticalRadius/MandatoryHeights.lean)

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
