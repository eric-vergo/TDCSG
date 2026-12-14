# Gaps below the mixed-order first radius

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $F=\operatorname{firstRadius}(m,n)$ for an admissible pair and let $R_k$ be the least common radius whose closed-disk action admits $k+2$ distinct affine frames at one seed. Write $N=\operatorname{lcm}(m,n)$, $e=\varphi(N)/2-1$ and $C=2(4N+1)$. For any $B\ge F$, Lean proves

$$
1\le 24 B^2(F^2-R_k^2)\bigl(6[C(k+1)]^4\bigr)^e,
\qquad
F-R_k\ge\frac{1}{48 B^3(6C^4)^e(k+1)^{4e}}.
$$

Thus every attained finite threshold lies strictly below $F$. The thresholds increase weakly to $F$ by the [mixed approximation theorem](critical-projection-height.md), and the gap rules out convergence faster than every inverse power of the original frame index, even along a subsequence. The bound uses one common closed radius and covers even orders, including the turns whose powers are half turns. Admissibility means that both orders are at least three and their least common multiple is five or at least seven.

At $F$ the reachable active affine frames form a finitely branching graph with an infinite reachable set. Choose an injective ray and record the pulled-back disk centre at each edge. In any $k+1$ consecutive turns, restarting at the first frame gives $k+2$ distinct relative frames. If all their tests have distance less than $R_k$ from the seed, the maximum of those distances replays the block and contradicts minimality. Consequently every such block supplies an annular test. Its coordinates together with the slope and the chosen disk centre determine the source frame, so a given test occurs at most $2N$ times.

Write $L=(4N+1)(k+1)$. The inclusive windows $[s,s+L]$ and $[s+1,s+L+1]$ share $L$ indices. Partition these into $4N+1$ disjoint blocks of $k+1$ turns. The multiplicity bound forces at least three distinct shared annular tests. Adjacent tests differ by a difference of physical disk centres divided by an $N$th root of unity, so test differences across a window are cyclotomic integers with conjugate bound $C(k+1)$. An annulus thin enough to violate the squared estimate forces each window's annular tests to lie on a circle by the [thin-annulus determinant estimate](../../TDCSG/CriticalRadius/AnnulusSize.lean). Three common points identify one circle for all windows. After subtracting the initial test, this circle would contain infinitely many cyclotomic integers, contrary to finiteness on circles.

The public estimates are `one_le_mul_sq_threshold_gap_of_le`, `threshold_lt_firstRadius` and `inv_pow_mul_le_threshold_gap_of_le` in [MixedFrameGap.lean](../../TDCSG/CriticalRadius/MixedFrameGap.lean). The [ray construction](../../TDCSG/CriticalRadius/MixedFrameGapRay.lean) also exposes block replay and the conjugate bound for test differences. The argument leaves algebraicity of $F$ open. In the boundary direction, block replay gives recurring tests close to $F$ along an active frame ray for each prescribed threshold index. See the [independent review](referee-report-tuples-mixed-gap.md).
