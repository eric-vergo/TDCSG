# Tensor powers of the four-site crossing example

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The two affine cuts of the four-site orbit example act on all registers
at a site. For $t$ independent copies, the best single word in the
fixed expansion retains $4^{-\lceil t/2\rceil}$ of the target rank on
both cuts. Multiplying by the $2^t$ terms gives recovery factor $1$
for even $t$ and $1/2$ for odd $t$. An observer who can choose
between the two cuts separately in each register lowers the best raw
fraction to $4^{-t}$ and the recovery factor to $2^{-t}$.

## Flattenings and the sharp fraction

Write $Y=A_0+A_1$ for the existing crossing identity. The coefficient
of the product target at an assignment is the product of the $t$
single-copy coefficients. Distributing this product gives
$Y^{\otimes t}=\sum_{w\in\{0,1\}^t}\bigotimes_i A_{w_i}$.
Across a cut word $v$, a row and a column of the flattening are each
tuples of assignments to the corresponding sides of the individual
cuts. In these coordinates the matrix is a Kronecker product. Lean
checks the reindexing in `rank_tensorProduct` and proves the rank
identity by iterating `rank_product`. The mixed-product identity and
factorization rule appear in Van Loan's account. [The ubiquitous Kronecker product, §1](https://doi.org/10.1016/S0377-0427(00)00393-9)

The target has rank four on either cut. On its own cut a term has rank one
because both pairs are internal and there is a nonzero entry. On the
opposite cut both pairs cross, and a permutation of the column assignments
gives a diagonal matrix with four nonzero entries.
Thus `target_rank` gives $4^t$, and `term_rank` gives $4^{d(w,v)}$,
where $d(w,v)$ counts positions with different choices.
[CrossingPowerRank](../../TDCSG/Tensor/CrossingPowerRank.lean)

For the two constant cut words, the mismatch counts are the number of
ones and the number of zeros. Their minimum is at most $\lfloor t/2\rfloor$,
attained by a word with that many ones. With independent cuts the observer
can use $v=w$, giving rank one, and all word ranks are at least one.
[CrossingPowerRecovery](../../TDCSG/Tensor/CrossingPowerRecovery.lean)

| Copies | Target rank | Ranks of one balanced word on the two shared cuts | Best shared raw fraction | Best independent raw fraction |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 16 | 4, 4 | $1/4$ | $1/16$ |
| 3 | 64 | 4, 16 | $1/16$ | $1/64$ |

## Which cuts and term counts the formulas use

Each register has its own two row bits. Its copy label distinguishes
registers, while its four physical positions are the same as in the
single-copy realization. The two supplied lines lift to the two constant
words. Within the mask family, a single affine plane cut is possible
exactly for constant words. In a nonconstant word the two choices
disagree at the same physical site in two copies. Bundling the $t$
bits at each physical site into one local alphabet preserves the
flattening rank. The result applies to both the closed and strict
realizations from `OrbitCrossing.exists_realization` and to the
fivefold dense example. [CrossingPowerGeometry](../../TDCSG/Tensor/CrossingPowerGeometry.lean)
[OrbitCrossingControl](../../TDCSG/Tensor/OrbitCrossingControl.lean)

With any nonnegative rank multiplier $m$, the exact thresholds are
$m/4^{\lceil t/2\rceil}$ and $m/4^t$, respectively. A subexponential
multiplier therefore gives a vanishing threshold. In the fixed word
family, each word has a coefficient assignment where it evaluates to
one and every other word evaluates to zero. The resulting
`coefficients_eq_one` theorem forces all $2^t$ words in any exact
scalar combination of this family. The threshold calculations concern
these specified words. Other decompositions or grouping operations would
require separate rank calculations.

The [public-import checks](../../scripts/tensor/CrossingPower.lean) evaluate
the two- and three-copy controls, test a nonconstant mask on coincident
sites, and print the theorem axioms.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build +TDCSG.Tensor
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false scripts/tensor/CrossingPower.lean
```
