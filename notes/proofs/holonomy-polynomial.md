# A polynomial criterion for continuation

Eric Vergo and OpenAI GPT-6.3 Astra

[Polynomial.lean](../../TDCSG/Continuation/Polynomial.lean) proves
`AnalyticPath.lift_iff_polynomialTransport` for any complex path and
any two prescribed endpoint germs. Its right side has no analyticity
or lifting hypotheses.

A certificate consists of finitely many patches. A patch has an open
set of times, an open disk containing the corresponding path values,
and a sequence of polynomials. At each accuracy level a polynomial
is encoded by a finite list of rational pairs, the real and imaginary
parts of its coefficients. The time sets cover the unit interval.

* On each disk, all pairs of polynomials with indices at least $k$ differ
  by at most $2^{-k}$ everywhere.
* If two time sets meet, their polynomials at index $k$ differ by at most
  $2^{-k}$ on the entire intersection of their disks.
* In each patch containing an endpoint time, the pointwise limit represents
  the specified germ there. This checks equality on a neighborhood.

The overlap test uses **time** because a loop can return to the same
disk on another branch. Demanding agreement whenever the disks meet
would lose exactly this possibility.

Given a lift, choose around each time a sheet given by one analytic
representative. Shrink the disk inside the radius of a power series for
that representative. Taylor sums then converge uniformly there, so choose
a sum with error at most $2^{-k}/4$ for each $k$.
[PolynomialCode.lean](../../TDCSG/Continuation/PolynomialCode.lean)
proves that a polynomial with rational pairs of coefficients can
approximate this sum within another $2^{-k}/4$. Indeed evaluation is
jointly continuous in the coefficients and the point. Compactness of
the closed disk gives one open neighborhood of the coefficient vector
working for every point, and rational pairs are dense.
The triangle inequality
gives the first bound. On a shared time the two representatives have
equal germs. The disk intersection is convex, so the identity theorem
gives equality throughout it and hence the second bound. Compactness
supplies a finite subcover.

Conversely the first bound gives a uniform limit on each disk. The
Weierstrass theorem makes it holomorphic. The second bound identifies the
limits throughout every required intersection. Choosing any active patch
at each time thus gives the same germ, locally represented by one fixed
limit function. This is a continuous path of germs with the required ends.

There are infinitely many accuracy levels, and each bound ranges over a
disk or an intersection. The equivalence gives no finite decision procedure
and places no computability requirement on the coefficients or the path.

## When do loop changes come from rotations?

[PolynomialHolonomy.lean](../../TDCSG/Continuation/PolynomialHolonomy.lean)
proves `Cyclic.power_eq_iff`. For any $n>0$, two analytic germs $f,g$
above the same point satisfy

$$
  (g-c)^n=(f-c)^n
  \quad\Longleftrightarrow\quad
  g=c+\zeta_n^k(f-c)\quad\text{for some }0\le k<n,
$$

where $\zeta_n$ is the clockwise primitive root of unity. At each nearby
point some exponent works, including at zeros of $f-c$. There are
finitely many exponents, so one works arbitrarily close to the base
point in the punctured neighborhood. The identity theorem gives equality
of germs. By `turn_unique` two distinct exponents can work only when
$f$ is identically $c$. A zero at the marked point alone does not break
uniqueness. For a generating disk centered at $c$ with the initial
value inside, `strict_of_power_eq` realizes this **postcomposition**
of the germ by a strict disk word.

The theorem `Cyclic.finiteAffine_iff_powerReturns` also characterizes
when some $n,c$ work simultaneously. Take the set of all germs reached
from $f$ by continuation back to the same point, over all loops that
admit such a lift. The following conditions are equivalent.

1. This set is finite and each member has the form $uf+b$ with $u\ne0$.
2. For some $n>0$ and $c$, the germ $(f-c)^n$ returns unchanged along
   every such lift.

For the forward direction any such affine map sends the return set to
itself. First follow the path to $uf+b$, then apply the affine map to
a lifted path from $f$ to any return germ. Injectivity and finiteness
make this a permutation. Consequently the average $c$ of the marked
values of all return germs is fixed by every such map, counting each
germ once even when values coincide. Write $m$ for the number of distinct return germs.
If any is identically $c$, continuation back along the reverse path
and uniqueness force $f$ itself to be identically $c$. Otherwise,
take a common nearby point $z$ where none of the finitely many return
germs $g$ takes the value $c$. Such points exist by isolation of zeros,
including when all the marked values coincide. Take $z$ close enough
for the permutation identities to hold for every representative. Then

$$
  0\ne\prod_g (g(z)-c)=\prod_g (ug(z)+b-c)
     =u^m\prod_g(g(z)-c).
$$

Thus $u^m=1$ and $n=m$ works. Conversely the power test confines all
returns to at most $n$ rotations of $f$.

### Sharp order and full orbit

* `FiniteAffine.least` gives the minimum positive exponent $m$, allowing
  the center to vary.
* `PowerReturns.card` gives the same minimum at any working center.
  Indeed rotations about it already fix that center, so the same
  product proof applies. The $m$ return germs therefore fill the
  entire orbit under $m$ rotations by counting (`PowerReturns.orbit`).
* `FiniteAffine.exponent_iff` says exactly the positive multiples of $m$
  work. Raising the power proves sufficiency. For necessity, equal
  $n$th and $m$th centered powers imply equal powers at the remainder
  of $n$ modulo $m$, by cancellation at nonzero values and directly
  at zeros. A positive remainder would contradict minimality.

The center obtained by averaging need not be a generating disk center.
The strict realization theorem requires the extra geometric hypotheses
above. The test concerns loops along which $f$ itself continues, without
claiming that every lift of its power lifts through the power map.
