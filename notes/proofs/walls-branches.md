# Branches of the completed exterior action

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a word $w$ and a Boolean list $m$ of the same length, keep exactly the letters
marked true to obtain $u_m$. At each test pull its centre back by the inverse of
the **kept** prefix. The cell $C_m$ requires distance strictly greater than $r$
at true bits and at most $r$ at false bits.

The continuity criterion for every $x$, including multiple contacts, is

$$
\operatorname{ContinuousAt}(\operatorname{run}(w),x)
\iff
\forall m,\quad x\in\overline{C_m}\implies
\operatorname{globalWord}(u_m,x)=\operatorname{run}(w,x).
$$

The closure is taken after intersecting the tests. Closing each inequality
separately could count impossible histories.

## Why the criterion is exact

In `TDCSG.Exterior.Branch`, `partition` proves that exactly one mask applies at
each point. By `run_eq` the action on that cell is the unrestricted motion of
the kept letters. If the action is continuous, approaching along a cell gives
its affine value at the limit. Conversely, finitely many masks suffice.
One neighbourhood excludes all nonincident cells (`eventually_incident`).
If all the remaining motions agree at the point, intersect their continuity
neighbourhoods to get continuity of the action (`continuousAt_iff`).

In fact, `continuousAt_iff_dist` gives the equivalent test
$|F(z)-F(x)|=|z-x|$ for all sufficiently close $z$, where $F$ is the completed
action. Each incident motion preserves distances and takes $x$ to $F(x)$.
This tests distances from $x$ only.

## Reading a regular arc

Take $r>0$. Collect all possible pulled centres over all masks, including
infeasible ones. Two distinct circles meet in at most two points
(`finite_crossing`). On a connected portion of one circle avoiding these
crossings, all other distance tests have constant strict sign.
Give every visit to that circle a negative answer for the inner history,
and a positive answer for the outer history. Subsequent tests use the
corresponding kept prefixes, so even the remaining centres can differ.

By `arc_masks` and `Sides.incident`, these two histories exhaust the incident
masks. The boundary follows the inner history. The histories may coincide.
By `Sides.continuousAt_iff`, continuity at a point means the two affine
values agree there. Two complex affine maps agreeing twice are identical.
Thus either the whole arc is continuous or at most one point is continuous
(`arc_dichotomy`). Removing the finite set of possible isolated coincidences
gives a uniform decision by equality of the two maps (`arc_criterion`).

The possible coincidence points depend only on the order and word. Their
distances to all possible centres form a finite set (`finite_exceptionalRadii`).
Outside that set, even at crossings, continuity is equivalent to agreement
with one affine motion on a neighbourhood (`continuousAt_iff_locallyAffine`).
These exceptional sets are upper bounds. Membership alone says nothing about
whether a history occurs.

## A single exposed block

Suppose the unrestricted prefix and suffix are strictly active at their
respective inputs, and the intervening block of $k$ identical letters tests
at equality. For $n>0$, a multiple of $n$ turns fixes the entire plane
(`run_block_eq_self`). Otherwise, at positive radius, the completed word jumps
(`discontinuous_block_of_not_dvd`). Approaching from outside gives the
unrestricted value. At equality the block stays fixed, so its output differs
from that limit before applying the suffix. The physical suffix is injective
by `Exterior.run_inverse` and agrees with the unrestricted suffix at the
limiting input. Its itinerary on the boundary is immaterial.
