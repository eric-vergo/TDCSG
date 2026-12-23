# Independent review of interval minima, erasure and arrival cost

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** All three claims hold with their stated hypotheses. I checked
the seven source files, built the public library and ran [fresh Lean tests](../../scripts/reviews/GeometryCostReview.lean)
through `import TDCSG` before comparing the authors' tests and accounts.
Direct elaboration of all seven files and all four scripts passed. The 15
review and 57 author axiom checks used only `propext`, `Classical.choice`
and `Quot.sound`. This review covers the Lean arguments and their
interpretation. It does not independently audit external references or
repeat a separate kernel replay.

## Interval minima

In the [interval criterion](interval-trap.md), endpoint validity extends
over each closed cell by convexity. Mixed blocks act rightmost first.
Expanding at the common order preserves even a full turn's disk test.
Orbit membership uses the original disk permutations. A zero sum is
necessary for a repeated return site, but a formal list need not be a
legal itinerary.

In `mixed_minimum` the two steps at orders $(3,5)$ are $a$ and $a-1$,
where $a=1/\varphi$. A zero sum would make a positive integer multiple
of $a$ integral. Coverage forces length at least one, even with movable
cuts. At the attained algebraic minimum for these fixed words, steps
and direction, every point of the first unit interval has infinite
orbit. A nonzero algebraic displacement fixes the line, while the
coordinate scale may vary. In `cancelling_pair` both steps are nonzero
at orders $(2,2)$ and **every** full orbit is finite. These tests and
the [sevenfold example](../../scripts/critical-radius/IntervalTrap.lean) leave the
existence of an escaping family at sevenfold onset open.

## One known erasure

The [quantitative bound](factor-quantitative.md) assumes one slope and
contiguous words. A site and a basis in the chosen plane give probability
gap at least $2/[n(n+1)]$ before the decoder is chosen. The
[author controls](../../scripts/tiling/FactorQuantitative.lean) show why the
original columns can hide the gap and why sampling four scattered
times changes the question.

The Bell projection adds both logical amplitudes **before** squaring,
then sums over the erased bit and the discarded environment. A failure
output contributes zero success. In `basis_independent`, orthogonality
of the two coefficient columns cancels the cross terms separately in
each branch. Thus `fixed_test` gives failure at least $1/[n(n+1)]^2$
for the original maximally entangled pair and every allowed decoder.
This is a probability for that input. For the one-qubit identity code
at slope $1/2$, `bit_optimal` and `one_site` give exact minimum failure
$3/4$ where the general lower bound gives $1/4$. Returning the fixed
state $|0\rangle$ attains the minimum. Sharp rates for long Fibonacci
words remain open.

## Arrival cost and bounded observations

In [the placed-side experiment](priced-edge.md), `shortest_route` gives
the exact least signed length from zero. The shared active word instead
starts at one endpoint. At radius $5/2$, let $a,b$ be distinct zero-orbit
points and $L$ the least length to $a$. The independent check `near_cost`
gives

$$
550(L+N+1)^2\operatorname{dist}(a,b)<1
\quad\Longrightarrow\quad
\text{equal records through } N
\quad\text{and}\quad
\operatorname{zeroCost}(b)>274(L+N+1)^2.
$$

This needs physical proximity. Equal records alone do not supply that
hypothesis. The [idle-letter test](../../scripts/walls/PricedEdge.lean) checks
a false bit explicitly. In `costly_collision`, fix a placed side and
its transport, then any depth and any cost cap. Every sufficiently deep
golden shift gives matching records at both endpoints outside the scaled
vertex set, with the same legal transport and both arrival costs above
the cap. The matching upper order in the source requires a fixed smaller
central patch. Neither optimal query depth nor a general rule for selecting
edges follows.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for check in GeometryCostReview IntervalTrap FactorQuantitative PricedEdge
do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    scripts/*/"$check.lean" || exit 1
done
```
