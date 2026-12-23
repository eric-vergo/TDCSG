# Which slopes attain the maximum number of readings?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Choose $m>0$ natural tap times $n_j$. A phase $x$ gives one row
with bit $j$ true when
$\lfloor x+(n_j+1)\alpha\rfloor-\lfloor x+n_j\alpha\rfloor=1$.
Phases are independent across rows. A fixed mask may complement any
columns. For comparison, [Kamae and Zamboni](https://doi.org/10.1017/S014338570200055X)
maximize the number of readings over tap sets for translates of one
infinite word. Here we allow every real phase and ask when a prescribed
rational slope attains the bound of $2m$.

**Theorem.** For reduced $0<p<q$, put $a=\min(p,q-p)$. Some list
of $m$ taps at slope $p/q$ gives $2m$ distinct rows exactly under
the following conditions at the two smallest possible denominators.

| Denominator | Condition |
|---|---|
| $2m$ | $m=1$ or $a>1$ |
| $2m+1$ | $a=m$ or both $a\nmid m$ and $a\nmid(m+1)$ |

Whenever a particular table of $2m$ distinct rows is feasible at
either denominator with a fixed mask, its least span is $2m-2$.
[Lean](../../TDCSG/Tiling/TapDomino.lean) · `full_iff_language` ·
`full_iff_divisibility` · [`full_even_iff`](../../TDCSG/Tiling/TapDominoEven.lean)

## Disjoint pairs

For any real slope each word occurs at a cut $-t\alpha\bmod 1$,
where $t$ is a tap or its successor. Center at one cut and take
the last cut at or before the phase. Both floors of every bit
are unchanged from this cut, including at a tie.
Thus $2m$ distinct rows force all $2m$ indexed cuts to be distinct.
Their times lie between the first tap and one beyond the last, so
the span is at least $2m-2$.
[Lean](../../TDCSG/Tiling/TapDominoBasic.lean) · `read_at_cut` ·
`cuts_injective` · `span_ge` · `residues_injective`

At slope $p/q$ the pairs $(n_j,n_j+1)$ are disjoint modulo $q$.
Cut the cycle immediately after the unique unused residue for
$q=2m+1$, or immediately before any tap for $q=2m$. The pairs tile
the first $2m$ positions. The taps are therefore $0,2,\ldots,2m-2$
up to shift and permutation. Absorb the shift into each phase and
retain the permutation of the taps, preserving all named columns.
[Lean](../../TDCSG/Tiling/TapDominoCanonical.lean) · `canonical` ·
`reads_iff` · `span_iff`

## Counting the canonical words

Use the [grid cells](arc-grid.md#exact-phase-cells). Reflecting cell
$k$ to $q-1-k$ complements all bits when replacing $p$ by $q-p$.
Take $p=a$. Only the zero word can occur at two different cuts.
Indeed, if their forward separation is at most $p$, the bit changing
at the later cut distinguishes the two. The same holds in reverse.
If both separations exceed $p$, no true block covers both cuts.
A successor cut starts a true block, so only tap cuts can read zero.
[Lean](../../TDCSG/Tiling/TapDominoCuts.lean) · `full_complement` ·
`collision_zero` · `successor_true`

At tap cut $2i$, column $j$ is true precisely when its offset
$x=(2j-2i)\bmod q$ occurs among
$f_k=\lfloor kq/p\rfloor$, $1\le k<p$. Indeed $x\ne q-1$ here,
and $xp\bmod q+p\ge q$ means a multiple of $q$ lies between
$xp$ and $(x+1)p$. Coprimality excludes a tie at the upper end.
Also $f_k+f_{p-k}=q-1$. For even $q$, all even offsets occur at
every tap cut. When $p>1$ a complementary pair supplies an even
quotient. At $p=1$ every tap cut reads zero.
[Lean](../../TDCSG/Tiling/TapDominoParity.lean) · `hit_iff` · `complementary`

For $q=2m+1$, the offsets are the even numbers through $2m-2-2i$
and the odd numbers from $q-2i$ to $q-2$. A zero requires each
even quotient to be at least $2m-2i$ and each odd one to be below
$q-2i$. Complementary quotients now have equal parity and sum to
$2m$. An even pair forces $2i\ge m$, an odd pair $2i<m$.
Thus a zero forces constant parity $r$. For $p>1$ the increments
$f_{k+1}-f_k$ are $f_1$ or $f_1+1$, so constant parity gives
$f_k+r=k(f_1+r)$. At $k=p-1$ this yields
$p(f_1+r)=2(m+r)$ and hence $p\mid m+r$.

If $m=pd$, the quotients are $2kd$ and precisely the last $d$
tap cuts read zero, also for $p=1$. If $m+1=pd$ with $p>1$,
the quotients are $2kd-1$ and precisely the first $d$ read zero.
In either case the canonical progression gives $2m+1-d$ distinct
words. Otherwise it gives $2m$. This proves the odd criterion.
[Zero locations](../../TDCSG/Tiling/TapDominoZeros.lean) ·
`zero_dvd` · `zero_last` · `zero_first` ·
[Exact count](../../TDCSG/Tiling/TapDominoCount.lean) · `count`

## Prescribed rows and smaller languages

For the [twice-through walk](growth-synthesis.md#one-menu-three-different-costs)
at $q=2m+1$, feasibility requires and suffices that $p=m$ or $m+1$
**and** the mask itself occurs as a row. Each column contains $m$
ones. The extra cell duplicates one masked row, which must therefore
be constant. The walk is closed under complementation, and the
[integer mass test](arc-grid.md) gives sufficiency. At $p=m$
with zero mask, cell $m+i\bmod q$ reads row $i$ on the even taps.
At $4/11$ some ten-row table works but this walk fails under every
mask. [Lean](../../TDCSG/Tiling/TapDominoTwice.lean) · `mass_iff` ·
`twice_grid` · `twice_iff`

At $3/17$ with eight taps, the even progression gives 14 words.
The taps $0,2,4,7,9,11,12,14$ give 15, optimal since the odd
criterion rules out 16. [Public checks](../../scripts/tiling/TapDomino.lean) ·
`boundaries` · `prescribed` · `bad_mask` · `twice_span` · `submaximal`

The general optimum below $2m$ remains open here, as does the span
with prescribed increasing phases and a fixed seam. The public checks
use only `propext`, `Classical.choice` and `Quot.sound`.
