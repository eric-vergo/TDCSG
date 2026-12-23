# Rational mechanical sensors and exact tap span

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Fix a reduced slope $p/q$ with $0<p<q$, a table $T$ of $2m$
distinct rows on $m>0$ bits, and a mechanical mask $v$. The mechanical
word must read $U_{ij}=v_j\mathbin{\mathrm{xor}}T_{ij}$ using one
natural tap $n_j$ per column and a phase chosen independently for each row.
The feasible sector masses are exactly the positive integers satisfying

$$
  w_i\ge1,\qquad \sum_i w_i=q,\qquad
  \sum_{i:U_{ij}=1}w_i=p\quad\text{for every }j.
$$

* With increasing phases in $(0,1)$, the masses must exist and the given
  row order must be a cyclic walk with one bit change per edge and both
  directed changes of each bit occurring once.
* With independent phases, the masses must exist and some permutation
  must be such a walk.
* On an already installed disk sensor table, the masses alone suffice
  and the given order admits increasing phases. At any radius at least
  the fivefold necklace radius, a disclosed exclusion with arbitrarily
  large holes allows installation of precisely the compatible orders.
  The independent-phase condition also transfers to a stable affine
  cut menu on any specified orbit at the necklace radius, with the
  seed in the closed disk union. The physical mask and the mechanical mask
  may differ.

[Lean recognition and transfers](../../TDCSG/Tiling/ArcGrid.lean) ·
`ordered_iff` · `unordered_iff` · `ordered_installed_iff` ·
`sensor_iff` · `menu_iff`

## Exact phase cells

For $x\in[0,1)$, write $k=\lfloor qx\rfloor$. At tap $n$ the reading
is true exactly when
$(k+np)\bmod q+p\ge q$. This follows by applying the floor-of-quotient
identity to $qx+np$ and to $qx+(n+1)p$, then comparing the two
integer quotients. Integral phase shifts cancel. Consequently the
cell $[k/q,(k+1)/q)$ has one reading, with the left endpoint included
even at a tie. This is the usual lower mechanical floor convention.
The proof uses the floor identities directly. [Lean](../../TDCSG/Tiling/ArcGridBasic.lean) ·
`bit_eq_gridBit` · `readsAt_iff_gridReads` · [Lothaire, §2.1](https://ii.uni.wroc.pl/~aje/WordEq2017/papers/Lothaire_Algebraic.pdf#page=57)

The maximum $2m$ on distinct readings ensures that the observed
rows exhaust the language. Give each row the number of grid cells
with that reading. Every row is represented, so its mass is positive.
Every column reads true on exactly $p$ cells because adding $np$
permutes the residues and the true residues form the last $p$.
This proves necessity and in particular $q\ge2m$.
[Lean mass count](../../TDCSG/Tiling/ArcGridMass.lean) · `GridReads.atMass`

For sufficiency, concatenate the cells according to a compatible row
order, using $w_i$ cells for row $i$. Each column is true along one arc
of length $p/q$. Its right endpoint is a multiple of $1/q$, including
the seam if the arc ends there. Choose the residue of the column's tap
by placing $-np/q$ at that endpoint modulo one. Multiplication by
$p$ is a permutation modulo $q$ by coprimality, so a tap in
$\{0,\ldots,q-1\}$ exists. Its other endpoint is the prescribed left
endpoint because the column sum is $p$. The construction reads each
row from the midpoint of its last grid cell. Those phases are strictly
increasing and have at least $1/(2q)$ clearance from every grid edge.
[Lean construction](../../TDCSG/Tiling/ArcGridOrder.lean) · `AtMass.witnesses`

## Exact minimum span

The span of a list of taps is its largest tap minus its smallest.
For independent phases, subtracting the smallest tap is allowed by
translating the phase witnesses. Reducing each translated tap modulo $q$
can only decrease the largest tap and preserves every reading.
Thus a budget $B$ is met exactly when a list of residues in
$[0,B]\cap[0,q-1]$, including zero, passes the finite grid test.

Equivalently, for any realizing residue list $s$, let $G(s)$ be the
largest cyclic gap between consecutive occupied residues in tap units,
taking the gap to be $q$ for a singleton. Cut the circle immediately
after a gap and move the first occupied residue to zero. The largest
translated residue is $q$ minus that gap. Hence the minimum span over
all realizing lists is $q-\max_s G(s)$ whenever at least one list
realizes the table. The proof tests all budgets via
$q\le B+G(s)$ for some realizing list $s$. In phase units the true
arc starts are $-(s_j+1)p\bmod q$. Convert back to tap units before
measuring gaps, since multiplication by a unit need not preserve
cyclic spacing. The span result also applies to a partial table.
[Lean span criteria](../../TDCSG/Tiling/ArcGridSpan.lean) · `span_iff` ·
`span_iff_largestGap`

## A square with unbounded span

For the four rows $00,10,11,01$ at slope $2/(2n+1)$, $n\ge2$,
a pair of taps reads all four rows exactly when its separation $d$
satisfies $2d\equiv\pm1\pmod{2n+1}$. Translate the first tap to zero.
Each column is true on two consecutive phase cells. Reading $11$
requires their true sets to intersect, and reading $10$ rules out
coincidence. For either one-cell displacement, each true set has a
private cell and their union has three cells, leaving a cell for $00$.
A mask permutes the four required rows. The least allowable separation
is $n$, attained by taps $0$ and $n$. Thus the required span grows
without bound even on the same two installed disk sensors with
arbitrary independent phases and masks. [Lean family](../../TDCSG/Tiling/ArcGridSquare.lean) ·
`square_grid_iff` · `square_taps_iff` · `square_span_iff`

At slope $2/7$ the masses $(4,1,1,1)$ work with zero mask and the
exact span is three. At slope $1/4$ the square is impossible under every
mask despite having as many grid cells as rows. The rearrangement
$00,11,10,01$ still reads at $2/7$ with independent phases, but its
two-bit first edge prevents increasing phases. Separate tests check a
floor tie and reversed taps beyond a period. [Downstream checks](../../scripts/tiling/ArcGrid.lean) ·
`square_installed_family` · `square_span` · `square_quarter_fails` ·
`scrambled_order` · `endpoint_tie` · `square_nine`

The tap-span classification uses the freedom to translate phases.
A bound with a prescribed phase seam and increasing witnesses in
that order remains open here. The mass necessity argument uses
all $2m$ distinct rows. For partial tables the finite grid test
still works, but unobserved rows can carry positive mass.
