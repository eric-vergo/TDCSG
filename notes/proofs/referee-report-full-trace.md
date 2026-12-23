# Independent review of real character recovery

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Pass.** [FullTrace.rational_eq_iff and rational_series_eq_iff](../../TDCSG/Continuation/FullTrace.lean)
classify equality of one exact real reading at any rational $0<r<1$
for arbitrary positive levels. The entire natural-index rows agree
directly or after one global conjugation, including zeros.
[ThermalCover.hasSum_kernel](../../TDCSG/Continuation/ThermalCoverSeries.lean)
proves convergence with weights $r^j$ starting at $j=1$.

## Proof checks

[OddTrace.odd_order_iff](../../TDCSG/Continuation/OddTrace.lean)
allows unrelated odd orders. Primitive powers transfer the cleared
period identity to bounded tests. A non-cubic witness recovers the
cubic traces by products. The integral case uses `Half.kernel_eq_iff`.

For arbitrary orders, `Twelfth.cast_sign` and `Twelfth.prefixAux`
give signed carries with strict forward bound two for projected rows.
With equal signs, `Same.of_power` uses both $i$ and $i^q$, where $q$
is the power of two in the common exponent. The
[fifth-root example](../../scripts/continuation/FullTrace.lean) shows why one
projected digit can fail. With opposite signs, `integral_two` uses
the unprojected reversed period. This supplies the congruence for
`mixed_four` without assuming test agreement at four.
`Carries.vanish` and `mixed_small` reduce both rows to zero and
twelfth roots. [Product traces](../../TDCSG/Continuation/RealThermalBlock.lean)
force a common orientation. Other rational weights use the
[denominator theorem](../../TDCSG/Continuation/RealThermal.lean).

## Independent tests

Before reading the scripts and guides I checked both directions through
`import TDCSG.Continuation` in fresh Lean files.

- A tie forces equal character orders. Orders 5 and 9 at levels 11 and 19
  separate. Every lift from $N$ to $N^2$ preserves the row. An order-16
  character at 17 gives a tie between its lift at 289 and its distinct inverse.
- The level-one half reading equals one. Levels one and two separate at
  every allowed weight and tie at zero. Opposite signs separate at level 17.
- The periodic tables $(1,1,-1,0)$ and $(1,0,1,0)$ tie at one half.
  The first fails multiplicativity since $x_2^2=1$ and $x_4=0$.
  The second is the principal row modulo four. For actual characters, the
  [cubic collision](../../TDCSG/Continuation/RationalRowCollision.lean)
  at levels 8 and 3 occurs at an irrational weight.

I also checked a quartic character modulo 5 and its lift modulo 10.
Their signs agree. At two an imaginary unit and zero have equal traces.
Their traces differ at four and their half readings separate.

`FullTrace.reading_gap` uses the degree of the reading difference
at one half. [Principal rows](../../TDCSG/Continuation/TwelfthGap.lean)
exclude a uniform positive gap. A next test for algebraicity is to
isolate the exceptional real weights for the principal rows at 5 and 77.

## Replay

All ten affected source files and both scripts passed. Independent
axiom checks on 35 declarations found only `propext`, `Classical.choice`
and `Quot.sound`. The guides correctly cite
[Łaba and Londner, Proposition 5.5](https://arxiv.org/pdf/2106.14042#page=22)
and [principal Fekete polynomials](https://arxiv.org/abs/2307.14896)
as comparisons. Lean proves the recovery claims directly.

```bash
set -e
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Continuation
for file in TDCSG/Continuation/{TwelfthCarry,OddTrace*,FullTrace*}.lean \
    scripts/*/{OddTrace,FullTrace}.lean; do
  lake env lean "$file"
done
```
