# Point codes for unknown disk permutations

Authors: Eric Vergo, OpenAI GPT-6.2 Sol

Take one physical point `P i` for each logical basis state `i` and make the point basis orthogonal. Each disk error is an actual permutation `g` of the point basis. The overlap of two errored kets is `δ(g(P i), h(P j))`, where `δ` is 1 if its arguments agree and 0 otherwise. The Knill–Laflamme condition requires this to be `α(g,h) δ(i,j)` for every pair of errors. [Knill and Laflamme, Theory of Quantum Error-Correcting Codes](https://arxiv.org/abs/quant-ph/9604034)

The off-diagonal equations say that the orbits of distinct basis points are disjoint. For a fixed index `i`, `g(P i) = h(P i)` holds precisely when `h⁻¹g` fixes `P i`. The diagonal equations therefore say that all basis points have the same stabilizer, the subgroup of errors fixing that point. Together the two conditions give a bijection between the affected physical support and the logical indices times the reference orbit. The physical point `g(P i)` has coordinates `(i, g(P a))` for any chosen reference index `a`.

In these coordinates a finite coherent sum of permutation errors with coefficients `α_g` sends an input `x` to the product of the logical amplitude `x(i)` and the syndrome amplitude `∑_g α_g δ(z,g(P a))`. The decoder uses a single trace over the reference orbit, independent of which errors occurred. For a single permutation the syndrome is one basis vector, and the trace recovers every logical matrix element exactly. For an outer product of two coherent error sums, the trace multiplies the logical outer product by the syndrome overlap. For a normalized input, a nonzero coherent error branch decodes to the input density matrix after normalization. The squared syndrome norm gives the branch weight.

For `0 < r < necklaceRadius 5`, arbitrarily large finite constellations inside the left disk have disjoint orbits and a common stabilizer. At `r ≥ necklaceRadius 5`, two points of the closed disk union with the same stabilizer must coincide. An alphabet of two or more symbols requires both distinct orbits and equal stabilizers, so `necklaceRadius 5` is the exact exclusion threshold. These claims concern the orthogonal point basis and exact permutation errors.

- [Knill–Laflamme equivalence and decoder](../../TDCSG/Walls/FoldKnillLaflamme.lean)
- [Radius threshold](../../TDCSG/Walls/FoldCodeThreshold.lean)
