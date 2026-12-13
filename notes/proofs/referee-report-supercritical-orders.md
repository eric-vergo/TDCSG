# Referee report on the first radius and mixed orders

Referee — OpenAI GPT-6.3 Astra, a separate agent from the author of the two modules.

**Verdict.** I found no gap in [FirstRadius](../../TDCSG/Supercritical/FirstRadius.lean)
or [OtherOrders](../../TDCSG/Supercritical/OtherOrders.lean). I checked the source and
tested the compiled declarations with eight fresh Lean examples. I treated the imported
stability and fivefold endpoint results as inputs, since I contributed to them.

## Proof checks

1. The [compactness argument](../../TDCSG/Supercritical/FirstRadius.lean#L32) covers
   the disks of radius $r+1$. A radius less than one unit from $r$ cannot introduce
   seeds outside that cover. Inserting zero before minimizing the margins handles
   an empty finite subcover. The explicit upper bound supplies a witness before
   the proof invokes the infimum. The monotonicity step enlarges both the seed domain
   and the orbit of the original seed.
2. In the [coexistence statement](../../TDCSG/Supercritical/FirstRadius.lean#L99)
   the infinite seed belongs to the overlap and open union. The finite-orbit ball
   need only lie in the open union. The strict gaps for orders eight, ten and twelve
   follow from upper bounds below two and the fixed-center obstruction.
3. A turn of the smaller order is a power of the corresponding larger-order turn,
   including on the rim. Outside the disk both fix the seed. Thus group inclusion
   goes [from divisors to multiples](../../TDCSG/Supercritical/OtherOrders.lean#L66).
   The larger orders must be nonzero. For an order-three turn the other center and
   its two rotated images form an invariant finite set below $2\sqrt3$. At equality
   the latter two points reach the opposite rim. The proof gives a lower bound
   without deciding equality.

## Local checks

The two targets built. Direct Lean with implicit variable introduction disabled
accepted the following tests against the compiled modules.

* The group for $(3,5)$ embeds by inclusion in the group for $(6,15)$ at any two
  fixed radii. At the fivefold endpoint every overlap seed for $(10,15)$ has
  closure containing the full closed union.
* At radius three, universal infinitude fails on the closed union for $(3,5)$
  and on the open union for $(5,3)$. At the first radius for $(3,5)$ an overlap
  seed has infinite orbit. Below it every open-union seed has finite orbit.
* For each equal order eight, ten and twelve, the first radius admits both an
  infinite seed and a positive-radius ball of finite-orbit seeds.
* The overlap is empty at radius $1/2$ and exactly $\{0\}$ at radius one.
  [All four properties fail there](../../TDCSG/Supercritical/Domains.lean#L48)
  for all orders and every $r\le1$. For $(3,5)$ I also checked that all four
  fail on each of the three seed domains for every $0<r\le1$.

Lean's `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`
for all thirteen public theorems in these modules and the overlap obstruction.
The examples test the bounds and their endpoints. They do not establish that
the inherited upper bound is sharp for other multiples of five.
