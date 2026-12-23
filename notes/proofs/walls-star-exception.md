# The exceptional radii of fivefold internal charts

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Use the closed fivefold action with centres at $-1,1$. Write $R$ for
the first infinite-orbit radius and $T$ for the seed threshold. At
$r>R$ call the radius exceptional if some seed with $T(x)\le r$
has a nonrepetitive internal chart. Repetition tests exact patches,
including absent points.

**The exceptional radii are countable and their closure is $[R,\infty)$.**
Even the pairs $(r,x)$ witnessing failure are countable. For every
$r>R$ there is also a seed with $T(x)<r$ whose five charts repeat at
every radius $s\ge r$.

## Which radii fail

For a nonempty finite set $A$ of weight-zero labels, let
$$
m(A)=\min_{p\in\mathbb C}\max_{a\in A} T(p+2P(a)).
$$
Here $P$ is physical projection. The corresponding requested internal
points are $P^*(a)$. No absences are prescribed in this test.
[StarExceptionPattern](../../TDCSG/Walls/StarExceptionPattern.lean)
proves attainment by compactness after bounding one of the sites.

* Above $m(A)$, a strict placement gives an open set of physical shifts.
  The internal translations placing all requested points in any eligible
  chart have bounded gaps.
* At $m(A)>R$, each occurrence uses a contact. There are only finitely
  many contact labels in a fixed chart, so there are only finitely many
  occurrences, possibly none.
* Conversely a failed chart has a finite positive pattern occurring
  only once by [unique_positive_pattern](../../TDCSG/Walls/StarModelRepetition.lean).
  It therefore realizes the minimum for that pattern. This gives
  `exceptional_iff_minimum` in both directions.

## Field and density

[StarExceptionField](../../TDCSG/Walls/StarExceptionField.lean) chooses
a cutoff $R<t<r$ and a passing finite word test for each site at a
minimizing placement. Pull the prefix centres back by $2P(a)$.
A disk of radius $s<r$ enclosing these centres would pass all the same
tests at $\max(s,t)<r$. The minimum enclosing disk theorem puts the
base and $r^2$ in $\mathbb Q(\zeta_5)$. Undoing the chart rotation
puts $x$ there too. Thus every seed outside that field works
simultaneously at every eligible radius.

[StarException](../../TDCSG/Walls/StarException.lean) uses the
[diameter growth bound](../../TDCSG/Walls/OrbitMeterWidth.lean).
For $R\le r<u<s$, the closed $u$-sublevel contains two points farther
apart than the diameter at $r$. At $s$ both tests are strict, so the
displacement may be perturbed to $2P(a)$ for a weight-zero label while
preserving the gap. The minimum for $\{0,a\}$ then lies in $(r,s)$.
Its minimizing seed in chart zero exhibits the pair. The pair is
absent from every repetitive chart at that radius.

Run `lake env lean scripts/walls/StarException.lean` for the
[controls](../../scripts/walls/StarException.lean), including the opposite
tips at radius four, and the axiom checks. The argument for recurring
patterns requires $r>R$. It makes no claim about repetition at $R$.
