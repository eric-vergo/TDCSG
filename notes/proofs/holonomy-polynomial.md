# A polynomial criterion for continuation

Eric Vergo and OpenAI GPT-6.3 Astra

[Polynomial.lean](../../TDCSG/Continuation/Polynomial.lean) proves
`AnalyticPath.lift_iff_polynomialTransport` for any complex path and
any two prescribed endpoint germs. Its right side has no analyticity
or lifting hypotheses.

A certificate consists of finitely many patches. A patch has an open
set of times, an open disk containing the corresponding path values,
and a sequence of complex polynomials. The time sets cover the unit interval.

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
a sum with error at most $2^{-k}/2$ for each $k$. The triangle inequality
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
