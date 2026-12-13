# What the chord return carries

Eric Vergo and OpenAI GPT-6.3 Astra

Write $\zeta=\exp(2\pi i/5)$, $\varphi=(1+\sqrt5)/2$, $d=2\varphi-2$,
and $b=1-\varphi$. In the [fivefold](../../TDCSG/CriticalRadius/Five/Chord.lean)
and [tenfold](../../TDCSG/CriticalRadius/Ten.lean) models, a point is $tV$,
with $-H\le t<H$. In each case the cut is $c=H-d$.

| Order | $V$ | $H$ | $c$ | Critical radius $r$ |
|---|---|---|---|---|
| 5 | $\zeta-\zeta^2$ | $1$ | $3-2\varphi$ | $\sqrt{3+\varphi}$ |
| 10 | $\zeta^2$ | $2\varphi-1=\sqrt5$ | $1$ | $\sqrt{4-\varphi}$ |

## A selected return and its exact contacts

Read each word from left to right. Uppercase letters denote inverse turns.
The two bit strings give the tests at the left and right endpoints of the
**closed** branch. Each bit tests the distance from the current point to
the centre used by that letter, before taking the turn. A one means
equality to $r$ and a zero means strict inequality.

| Order | Closed branch | Word | Left | Right |
|---|---|---|---|---|
| 5 | $[-H,b]$ | `AABAB` | `00000` | `00110` |
| 5 | $[b,c]$ | `ababb` | `01100` | `00000` |
| 5 | $[c,H]$ | `abaBAB` | `000011` | `110000` |
| 10 | $[-H,b]$ | `bbAB` | `1110` | `0011` |
| 10 | $[b,c]$ | `abAA` | `1100` | `0111` |
| 10 | $[c,H]$ | `aaaBBB` | `000111` | `111000` |

The [endpoint checks](../../TDCSG/Suspension/Itinerary.lean) use integer
arithmetic in $\mathbb Z[\zeta]$. Two distinct endpoint images determine
each global affine map. The first two words translate by $dV$ and the
third by $(d-2H)V$. The actual turns agree with these maps on their
branches. Indeed, every prefix preserves distinctness and affine
combinations, so strict convexity of each disk gives strict tests
throughout the open branch. See
[`cost_lt_of_openSegment` and `prefix_test`](../../TDCSG/Suspension/ItineraryValidity.lean).

The [contact proofs](../../TDCSG/Suspension/ItineraryContacts.lean)
compare both integer coefficients of each squared distance in the basis
$1,\varphi$ with those of $r^2$. The cost of a word is the largest
tested distance, so a one anywhere makes its cost exactly $r$.
At $b$ the two words have identical global action and identical cost
but different contacts. At order five the first word at $-H$ and
the second word at $c$ have slack throughout. The latter ends at $H$.
Choosing the third word instead lands at $-H$ and incurs the full cost.

## Composition and germs

Choose the branch to the right at each tie. Then the return $T$ adds
$d$ for $t<c$ and $d-2H$ otherwise. With $t=(2x-1)H$, $0\le x<1$,
`Chord.next_phase` identifies this with $x\mapsto\{x+d/(2H)\}$.
At a wrap the planar representatives $HV$ and $-HV$ are different.

For $k$ steps concatenate the actual words in order.
[`Chord.path_global`, `path_apply` and `path_cost_add`](../../TDCSG/Suspension/ItineraryTransport.lean)
give the global map $z\mapsto z+(T^k(t)-t)V$, the actual endpoint
$T^k(t)V$, and the maximum of the successive costs. The minimum possible
radius interpreted as an infimum over all words with that global action
is bounded above by this cost. Equality is not asserted.

At any radius strictly above the path cost, the slope-one motion carries
a holomorphic germ by precomposition with the inverse translation.
`Chord.coeff_transport` proves equality of every Taylor coefficient in
coordinates centred at the two endpoints. At the critical radius this
applies in particular when all visited starting phases lie inside open
branches. A contact obstructs strict use of that word. Other realizations
of the same affine map require separate analysis.
