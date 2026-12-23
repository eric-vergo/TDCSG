# Independent review of Sturmian scales and Mahler sums

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The public Lean statements support both accounts within
the hypotheses below. I inspected the definitions and proofs, rebuilt
the seven modules and ran [independent checks](../../scripts/reviews/ScaleChainReview.lean)
through `import TDCSG` before consulting the written arguments.

## Placement and returns

[Scale](../../TDCSG/CriticalRadius/SturmianScale.lean) requires one pair
of words across phases. `Tracks` checks each active letter and infinite
range. `rational_scale` exhibits translations by $4$ and $-4$ at order
two with displacement $8$ and slope $1/2$. They pass `AtScale`, although
no radius supports that record. Irrationality matters in `supports_iff`.

`varying_scale` proves that the first radius is algebraic and its square
lies in the rotation field, even if the slope varies. It requires a
uniformly positive available scale at every enlargement. `persist` preserves
slope and displacement. The words and base may change.
When $\varphi(n)=6$, `placement_of_missed` propagates an unattained
first-radius infimum. A **strict gap** gives `thick_holonomy`.
In `moving_returns`, limiting returns at every enlargement with
$u^{\gcd(n,6)}\ne1$ force the first radius as the placement infimum
for every eligible slope, even when the infinite seed varies. Existence
of such returns at seven and algebraicity there remain open.

The [scale guide](critical-sturmian-scale.md) and [role](../../.codex/agents/tdcsg_algebraicity.toml)
distinguish these cases and specify $0\le t<1$ for `prefix_realization`.
`excluded_endpoint` checks the phase-zero obstruction at one.
The guide's $n=5$ or $n\ge7$ agrees with `infiniteRadii_nonempty_iff`.

## Readings and algebraicity

The [research guide](../planning/research-agents.md) separates the transcendental
principal threshold from the algebraic arguments of the [chain test](holonomy-mahler-chain.md).
Use one integer base $b\ge2$, rational summands vanishing at zero,
a common degree bound and a common algebraic $0<x<1$.

- `threshold_column` gives a zero column with nonzero class at that
  threshold. `transcendental_input` gives a single transcendental $x$
  where both directions fail. At base two, $X$ fails but sums to $1/2$,
  and $X-X^2$ passes but sums to $x$. No nonzero order supports slope $x$.
- `truncated_column` hides the transcendental reading of $X^3$ with
  bound one. `change_base` verifies the [base two and four example](../holonomy.md)
  for $X^2-X^4$.

`finrank_weighted_modAlgebraic` computes rational dimension modulo
algebraic numbers. `linearIndependent_chainColumn_of_algebraicIndependent`
proves necessity. The written converse fits [Nishioka, Theorem 2](https://www.jstage.jst.go.jp/article/tmj1949/48/1/48_1_51/_pdf/-char/ja#page=2).
A nonzero minor stays nonzero over $\mathbb Q(x)$, and a nonzero chain
total persists at arbitrarily high powers, so no nontrivial combination
of the corresponding series can be polynomial. The substitution has matrix
$[b]$, the increments are polynomial and $\log|x^{b^k}|=b^k\log x$. The distinct iterates approach zero,
so the analytic nonvanishing condition follows. This implication
and the resulting transcendence-degree equality remain outside Lean.

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build +TDCSG:olean
for f in TDCSG/CriticalRadius/OrbitChain.lean TDCSG/CriticalRadius/SturmianScale*.lean \
    TDCSG/Continuation/MahlerChain*.lean scripts/critical-radius/SturmianScale.lean \
    scripts/continuation/MahlerChain.lean scripts/reviews/ScaleChainReview.lean
do
  caffeinate -i lake env lean -j2 "$f" || exit 1
done
```

All commands passed. The 72 axiom checks across the three scripts
reported only `propext`, `Classical.choice` and `Quot.sound`.
