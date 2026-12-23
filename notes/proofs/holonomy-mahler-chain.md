# Exact coefficient tests for Mahler readings

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For an integer base $b\ge2$ and $r\in\mathbb Q[X]$ with $r(0)=0$, write
$S_r(x)=\sum_{j\ge0}r(x^{b^j})$. If $x$ is algebraic and $0<x<1$,
`isAlgebraic_weighted_iff_chainTest` decides algebraicity using only
rational coefficients. Put $D=\deg r$ with $D=0$ for $r=0$. For each
$1\le m\le D$ with $b\nmid m$, check whether
$\sum_{j=0}^D [X^{mb^j}]r=0$. The executable `chainTestUpTo` accepts a
zero-padded coefficient table and any certified upper bound on $D$.
Every candidate head in the bound is checked, including heads outside
the support. The test uses divisibility by the whole base, including
for composite $b$. [Lean proof](../../TDCSG/Continuation/MahlerChain.lean)

The normalized telescoping polynomial $q$ has coefficient at $m$ equal
to $-\sum_{j=0}^D [X^{mb^{j+1}}]r$. The residual $r-q+q(X^b)$ is zero
at multiples of $b$ and has the chain totals at the positive heads.
If the test passes, $S_r(x)=q(x)$ throughout $(0,1)$. At an algebraic
argument the reading is zero exactly when the test passes and the
minimal polynomial of $x$ divides $q$.

For a finite family, take a common degree bound and form the rational
matrix with chain heads as rows and summands as columns.
`isAlgebraic_sum_weighted_iff_chainColumn` identifies its kernel with
the rational combinations giving algebraic values. A kernel vector
also yields a polynomial identity on the whole positive interval.
`finrank_weighted_modAlgebraic` gives the matrix rank as the rational
dimension of the span of the readings modulo algebraic reals. Distinct
head monomials give independent classes, including every finite subset
of an infinite family. A nonzero kernel vector gives an actual
polynomial dependence over $\mathbb Q$ at each allowed algebraic
argument. Compose the minimal polynomial of its combined value with
the linear form given by the vector. [Lean proof](../../TDCSG/Continuation/MahlerChainFamily.lean)

At $x=1/2$, the base-two reading of $X^2$ is transcendental even though
the head $1$ is absent. At base six, $X^2$ and $X^3$ give independent
classes modulo algebraic reals. The readings of $X^2$ and $X^{12}$
have the algebraic difference $1/4$. Taking $q=X^2-X/2$ instead gives
a nonzero summand $q-q(X^6)$ with zero reading at $1/2$. Evaluating at
zero can give zero even when the finite test fails. The checks import
`TDCSG` and audit the axiom dependencies. [Lean checks](../../scripts/continuation/MahlerChain.lean)

The converse from column independence to algebraic independence of
values remains a formalization gap. For the written argument use a
maximal independent subfamily of columns and a number field containing
$x$. The coefficient at $mb^j$ of each series stabilizes at its chain
total, so the independent columns stay independent over that field
modulo polynomial functions. The system has identity linear part,
polynomial increments and the one-variable map $z\mapsto z^b$. The
nonzero orbit tends to zero, giving the analytic nonvanishing condition
by the one-variable identity theorem. Nishioka's Theorem 2 then gives
algebraic independence of the selected values. The remaining columns
are rational combinations of these up to polynomials in $x$, giving
the same rank as transcendence degree in the written argument. A
first test for a Lean proof is the pair of base-two readings of $X$
and $X^3$ at $1/2$. [Nishioka, Theorem 2](https://www.jstage.jst.go.jp/article/tmj1949/48/1/48_1_51/_pdf/-char/ja#page=2)
