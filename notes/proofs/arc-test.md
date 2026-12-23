# Which sensor tables come from a mechanical word?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take $2m$ distinct rows $T_i$ on $m>0$ bits. Suppose they are already
[installed on fivefold seed packets](switch-table.md) at or above the
necklace radius. **One mechanical word with independent phases supplies
the rows exactly when some column mask allows strictly positive weights
with equal column means.**

Write $U_{ij}=v_j\mathbin{\mathrm{xor}}T_{ij}$. The test for a given mask $v$ is

$$
  w_i>0,\qquad \sum_i w_i=1,\qquad
  \sum_{i:U_{ij}=1}w_i=b\quad\text{for every }j.
$$

A realization chooses one real slope $a$, one natural tap $n_j$ per
column and a real phase $x_i$ per row. The bit is one exactly when

$$
  \lfloor x_i+(n_j+1)a\rfloor-\lfloor x_i+n_j a\rfloor=1.
$$

The mechanical mask is independent of the installation mask. Existence
on the installed table needs no further assumption on its exclusion set.
[Lean](../../TDCSG/Tiling/ArcTest.lean) · `sensor_iff`

## Which order?

For arbitrary distinct rows the full criterion has a second condition.
Choose any radius at least the necklace radius and any disclosed
exclusion with arbitrarily large holes.

* With arbitrary phases and fixed mask, the weights must exist and **some
  permutation** must be installable. Equivalently, the weights must exist
  and the rows must form an exact stable affine cut menu on any prescribed
  orbit at the necklace radius, whose seed is in the closed disk union.
  See `unordered_iff`, `menu_iff` and [switch synthesis](switch-synthesis.md).
* With strictly increasing phases in $(0,1)$, the given order itself
  must be installable. This means exactly a cyclic walk switching each
  bit twice, one bit per edge. Every such order works with the same
  feasible weights attached to the rows. The new taps and phases may
  depend on the order. One can take an irrational slope in $(0,1)$.
  See `ordered_iff` and `installed_of_ordered`.
* For a prescribed irrational $a\in(0,1)$, require $b=a$ in the ordered
  test. See `irrational_iff`.

For instance, $00,11,10,01$ have independent witnesses. Increasing phases
cannot work under any mask because the first edge changes two bits.
In order $00,10,11,01$ the uniform weights work. Every irrational slope
within $1/32$ of $1/2$ realizes that order. At $1/2$ itself, every word
alternates. Two phases agreeing at one tap agree at all taps, precluding
even the unordered square.
[Downstream checks](../../scripts/tiling/ArcTest.lean) · `order_matters` ·
`square` · `half_fails`

## Why the weights and the order are necessary

There are [at most $2m$ phase readings](../../TDCSG/Tiling/PatternSynthesisBasic.lean)
on any list of $m$ taps. Thus distinct witnesses exhaust the language.
Give each row the length of its phase set in one period. At every witness,
including a floor tie, each of the finitely many floors stays constant
for a positive interval to the right. Consequently every weight is
positive. Each column integrates the same periodic function shifted by
$n_j a$. For $0\le a\le1$ that function is
$a+\{x\}-\{x+a\}$, of integral $a$.
[Phase cells](../../TDCSG/Tiling/ArcTestBasic.lean) · `ReadsAt.balanced` ·
`ReadsAt.atMean`

Sort the fractional parts of the witnesses. For each tap, each of the
two floors increases by at most one over this list, so four alternating
samples are impossible. A repeated directed change of a bit would give
four alternating samples, including when one change crosses the seam.
Each cyclic edge changes at least one bit. The $2m$ edges therefore
exhaust all $2m$ directed changes once.
[Order recovery](../../TDCSG/Tiling/ArcTestOrder.lean) · `phase_order` ·
`sorted_order`

## Building taps from sectors

Place the sectors in the given switch order, with right endpoints
$s_i=\sum_{k\le i}w_k$. If a column switches after rows $p<q$, the
length of its true arc is $s_q-s_p$ when the first bit is zero and
$1+s_p-s_q$ when the first bit is one. Both formulas give $b$ by the
weight equations. Write $s_k$ for the end of this true arc and $s_l$
for its start. [Sector arithmetic](../../TDCSG/Tiling/ArcTestLengths.lean)

Let $d>0$ bound every weight from below and take $x_i=s_i-d/2$.
For **every irrational** $a$ with $|a-b|<d/8$, choose the tap of
each column by density of nonnegative multiples of $a$ modulo one,
so $n_j a\equiv -s_k+u$ with $d/8<u<d/4$. The two floor arguments,
up to integer shifts, use offsets $u$ and $u+a-b$ from the two
respective endpoints. Both offsets lie in $(0,d/2)$. For any such
offset $t$, the floor of $x_i-s_k+t$ is zero for $k<i$ and $-1$
otherwise. Subtracting the two floors, including the seam correction,
recovers the required bit. Since both arc lengths $b$ and $1-b$ are
at least $d$, the new slope lies in $(0,1)$.
[Construction](../../TDCSG/Tiling/ArcTestTaps.lean) · `ordered_near`

For comparison, [Soulignac and Terlisky, §1](https://arxiv.org/pdf/1609.01266)
study equal-length circular arcs with constraints on endpoint spacing
and with no covering pair in the proper model. Here the data are
incidence rows with possible column complements. Endpoint positions
must be available from taps of the common slope. The proof uses no
external recognition theorem.

## Twelve rows that pass pair reversal

Label the columns $A_0,A_1,A_2,B_0,B_1,B_2$, with subscripts taken
modulo three. For $i=0,1,2$ read the following four supports in order.

$$
  \{B_{i-1}\},\quad \{B_{i-1},A_i\},\quad
  \{B_{i-1},A_i,B_i\},\quad \{A_i,B_i\}.
$$

The switches in each block are $A_i,B_i,B_{i-1},A_i$. All twelve rows
are distinct and each two-column projection contains the reverse of
every pair it contains. Positive equal means force this reversal property
because the total weights of $01$ and $10$ agree.

Every pair of A columns and each pair $(A_i,B_{i+1})$ contains $00$
and omits $11$. Complementing just one member would break reversal.
These edges connect all six columns, so only constant masks remain.
On every row the number of B entries is at least the number of A
entries, strictly so on the first row. Complementing all bits reverses
the inequality. Neither case allows equal means with positive weights.

[Lean](../../TDCSG/Tiling/ArcTestTwelve.lean) · `twelve_reverses` ·
`twelve_mask` · `twelve_unbalanced` · `twelve_impossible` · `twelve_physical`

The same rows have a stable cut realization and six distinct surviving
sensor sites after any allowed exclusion. Losing $A_0$ after installation
hides the first switch throughout the two packets. For the tensor term
indexed by the starting word the corresponding cuts have ranks one
and four. [Checks](../../scripts/tiling/ArcTest.lean) · `physical_failure` · `hidden_rank`

## Limits and next tests

The necessity argument uses all $2m$ distinct readings. With missing
rows, unobserved phase cells may carry positive mass. The construction
gives a slope tolerance but no upper bound on the largest tap. Test
finite completion for partial observations, quantitative tap bounds
for specified irrational slopes, and a discrete test for fixed rational
slopes where density fails.
