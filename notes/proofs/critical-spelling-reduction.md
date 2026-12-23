# Short mixed spellings with prescribed signed totals

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Lean result.** For disk orders $m,n>1$, put $g=\gcd(m,n)$,
$N=\operatorname{lcm}(m,n)$ and
$$
D=\frac{g}{\Phi_N(1)}
=\begin{cases} g/p & N\text{ a positive power of a prime }p,\\
g & \text{otherwise}.\end{cases}
$$
Exactly $D$ left turn residues are possible at any prescribed attainable
affine frame, allowing unrestricted rotations. Each fixes the right residue.
Every spelling of a nonzero translation visiting $B$ different prefix frames
can be reduced to **fewer than $BD$ signed blocks**, retaining its global map,
both literal exponent sums and every input where the old spelling was active.
The same reduction works at all radii.

| Orders | $D$ | Consequence |
|---|---:|---|
| $(2,5)$ | 1 | A full left turn can be erased and its two turns restored elsewhere. |
| $(7,7)$ | 1 | A shortest nonzero translation never revisits a frame. |
| $(4,8)$ | 2 | An identity word can have left total two modulo four. |
| $(7,14)$ | 7 | Every left residue occurs at each frame. |

## Which loops can be erased

Use [signed words](../../TDCSG/Walls/MixedSpellingWord.lean) in multiplication
order. A prefix in execution order is a list suffix. Count the identity
and the final frame, identifying affine maps that agree everywhere.
Write $u_j=\exp(-2\pi i/j)$ and $L,R$ for the two signed totals.
The linear part is $u_m^L u_n^R$. Hence at equal frames the ratio of
left factors equals the inverse ratio of right factors, a $g$th root
of unity.

When this ratio is one, erase the intervening loop. Every surviving
test sees exactly its former input. A nonzero translation moves both
centres, so a block of each name survives. Adjust one exponent per disk
by full turns to restore its literal total. A zero exponent still tests
the disk. This proves
[`rebalance`, `erase` and `Shortest.simple`](../../TDCSG/CriticalRadius/SpellingReduction.lean).
`Reduces.spin` gives equality of the actual lifted actions on every
originally active input fibre at positive radius. The identity target
needs care. Deleting the lone block $(\mathrm{left},2)$ at $(2,5)$
loses its total. No block remains to adjust.

For the general path operation compare
[Lawler and Limic, §11.3.1](https://math.uchicago.edu/~lawler/srwbook10.pdf#page=250).
Here the repeated state includes a residue. With no repetition there
are at most $BD$ suffixes including the empty one. The formal
`Shortest` condition minimizes block length among reductions that keep
all old placements and use only old frames.

## Why the residue count is exact

Suppose $N$ is a prime power. For a chosen disk with centre $c$ and order
$j$, evaluate the affine map $f$ at the opposite centre $c'$. Then
$$
\frac{f(c')-c'}{(c'-c)(u_j-1)}=P(u_N),\qquad P\in\mathbb Z[X].
$$
An opposite-disk block multiplies this expression by a power of $u_N$.
A chosen-disk block of exponent $k$ also adds the geometric sum for
$k$ reduced modulo $j$. Thus $P(1)$ equals the chosen total modulo $j$.
For two words agreeing at $c'$, the polynomial difference is divisible by
$\Phi_N$. Evaluating at one gives equality of totals modulo $p$ on
the chosen side. Applying this on both sides bounds the order of the
left ratio by $\gcd(m/p,n/p)=g/p$. See [`prime_power_residue` and
`ratio_prime_power`](../../TDCSG/CriticalRadius/SpellingReductionPrime.lean).
[Jordan Bell, Theorem 9](https://jordanbell.info/LaTeX/mathematics/cyclotomic/)
gives the classical value at one. Lean uses Mathlib’s two evaluation lemmas.

Conversely take any $z^g=1$ and prime $q\mid N$. The two disks can realize
factors $z,z^{-1}$. Multiply one factor by $u_q$ on a disk whose order is
divisible by $q$. The resulting affine map has slope $u_q\ne1$, hence a
fixed point. Its $q$th power fixes the plane and contributes left factor
$z^q$. For a prime power these give every $(g/p)$th root. Otherwise use
two distinct prime divisors and Bézout to obtain $z$ itself. Appending
such identity words to any spelling gives a full coset.
[`kernel_prime_loop`, `kernel_iff`, `ncard_residues` and
`Shortest.length_lt_exact`](../../TDCSG/CriticalRadius/SpellingReductionKernel.lean)
concern unrestricted multiplicity and an upper bound on active length.
At a prescribed radius and input, fewer residues may be active.

## When the mechanical optimum is attained

Fix irrational $0<a<1$ and a feasible family of pairs closed under
reduction. Examples include all pairs and pairs with prescribed maps
and signed totals. The [minimum theorems](../../TDCSG/CriticalRadius/SpellingReductionMinimum.lean)
use the following quantifiers. For every feasible radius $r$ and
every $s>r$, suppose some pair works at $s$ with at most $B$ frames
in each word. The frames, phase and pair may vary with $s$.

`minimum_exact` gives one pair below the $BD$ block cap attaining the
least radius at every phase. Its radius is algebraic. Its squared
radius and a minimizing base belong to $\mathbb Q(u_N)$.
Indeed any feasible pair spells nonzero translations, so try its
reductions. Under a block cap only finitely many combinations of
global maps and active domains occur. The finite choices per block
are the disk and its rotation factor. Apply the [fixed-pair minimum](critical-sturmian-placement.md)
to a representative of each feasible combination. The least of those
minima is bounded by every $s>r$ and hence by $r$.
`minimum_prescribed` handles a fixed finite frame set.

For $N\ge3$, `attained_iff_bounded_size` gives an equivalent condition
for attainment. In the same quantifiers, require one uniform bound on
all conjugates of the prefix offsets $f(0)$. These are cyclotomic integers.
[Bounded conjugates](../../TDCSG/CriticalRadius/ProjectionHeightBasic.lean)
give finitely many offsets, each with at most $N$ slopes. Conversely
an attaining pair supplies its own bound, twice the maximum block length.

**Open.** For unrestricted spellings the needed bound remains unknown.
An ordinary planar radius controls only the physical embedding.
At seven, take competitors with no repeated frames and costs approaching
the infimum. Test for escape of the offsets in at least one of the two
other conjugate planes.
For the full family at an irrational field slope and admissible
orders with a degree-four rotation field, [the infimum](critical-quartic-tracks.md)
equals the first infinite-orbit radius. A fixed pair of
[selected returns](critical-sturmian-two-rims.md) can still cost more.

[Checks](../../scripts/critical-radius/SpellingReduction.lean) include the four rows
above, spin replay, the identity obstruction, a golden placement with
both left totals equal to two and the unrestricted golden criterion.
The library namespace is `TDCSG.CriticalRadius.Sturmian.SpellingReduction`.

```sh
lake build TDCSG.CriticalRadius.SpellingReductionMinimum
lake env lean scripts/critical-radius/SpellingReduction.lean
```
