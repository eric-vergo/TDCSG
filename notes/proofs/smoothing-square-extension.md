# The signed extension on two adjacent squares

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

[Lean entry point](../../TDCSG/Smoothing/SquareExtension.lean) · [Replay](../../scripts/smoothing/SquareExtension.lean)

The 120 site permutations each have 1,024 distinct spin lifts, for
122,880 actions on the six registered sites. No section of the
positional projection preserves products. In chronological order
`BABAA` exchanges $(0\,5)(1\,2)(3\,4)$. Its lifts have orders four
and eight, with counts 256 and 768, respectively.

## The phase fibre

Write $t_i\in\mathbb Z/8$ for the input tick and
$c=(0,1,0,1,1,0)$ for the bipartite colouring. For any attained
permutation $p$, the possible vectors are exactly those satisfying
$$
t_i\equiv c_{p(i)}-c_i\pmod 2,\qquad
\sum_i t_i=\begin{cases}0& p\text{ even},\\4& p\text{ odd}.\end{cases}
$$
Every moved letter changes colour. Each letter is an odd permutation
and has total tick four modulo eight in either orientation. The total
is additive because the intermediate site permutation reindexes the
sum. To reach a vector satisfying both conditions, start from any word
for $p$. The difference is even at every site and sums to zero. Apply
pair loops before that word to set the first five differences and use
the sixth site to balance them. Lean proves both directions in
`mem_range_row_iff` and specializes to the identity in `mem_kernel_iff`.
[Signed word definitions](../../TDCSG/Smoothing/SquareLiftWords.lean) ·
[Classification](../../TDCSG/Smoothing/SquareExtensionBasic.lean)

Writing $t_i=c_{p(i)}-c_i+2q_i$ gives unique quarter-turn ticks
$q_i\in\mathbb Z/4$. Their sum is zero for an even permutation and two
for an odd one. Five $q_i$ are free, giving `card_fibre` and
`card_kernel`. The chart order corresponds to $1,2,4,3,0,\infty$ on
the projective line over $\mathbb F_5$. The two positive planar turns
are $x\mapsto2x$ and $x\mapsto2-2/x$. In Lean their four signed turns
preserve the cross-ratio, which distinguishes the three remaining sites
once the first three are fixed. The existing three-transitivity gives
one transporter per ordered triple. Consequently `card_positions`
and `card_rows` give 120 and 122,880. The replay proves that passage to
complex amplitudes preserves all lifts for either smooth profile and
any generator orientations.
[Counts](../../TDCSG/Smoothing/SquareExtensionAction.lean) ·
[Positional proof](../../TDCSG/Smoothing/SquareExtensionPosition.lean) ·
[Cameron, *Classical Groups*, Corollary 2.5](https://cameroncounts.wordpress.com/wp-content/uploads/2013/12/cg.pdf#page=17)

## The obstruction and the order counts

Squaring a lift of `BABAA` leaves the sum of the two input ticks on
both sites of each transposition. The three pair sums cannot all vanish,
since their total is four. A multiplicative section must take the
identity to the identity and the exchange to a lift squaring to the
identity. Lean proves the contradiction in `no_multiplicative_section`.

In quarter-turn coordinates the colour offsets cancel on every pair.
The three pair sums in $\mathbb Z/4$ have total two. There are sixteen
such triples and each has $4^3$ lifts, since the first tick of each pair
is free. Four triples have every entry even. On those four, the fourth
power is the identity, giving order four by the square obstruction.
The other twelve give order eight. `exchange_histogram` certifies both
counts. The replay independently composes the enumerated actions to
check their orders. The prior [sharp-register bridge](../../scripts/reviews/FramesCostReview.lean)
identifies the same lifts on the six strictly registered sharp fibres.

## Orders and squared phases

The cycle formula and the two counts of 32 below are written
arguments. The [squared section](../../scripts/smoothing/SquareExtension.lean)
is proved in Lean.

For any positional cycle $C$, let $s_C$ be its sum of quarter-turn
coordinates. A lift has order $\operatorname{lcm}_C(|C|\operatorname{ord}(s_C))$,
where the additive order of zero is one. Each cycle can realize any sum
by setting one coordinate, subject only to the total across cycles.
If $m$ is the order of $p$, an order-$m$ lift exists exactly when the
prescribed total can be written as a sum of $s_C$ with
$(m/|C|)s_C=0$. For an even permutation choose all sums zero. For an odd
permutation a cycle with even $m/|C|$ can carry the total two by itself.
If all these quotients are odd, every cycle sum must be zero. The
`BABAA` obstruction is the latter case. This is the usual cycle product
calculation for a permutation with one phase per input site.
[Bernhardt, Niemeyer, Rober and Wollenhaupt, *Conjugacy classes and centralisers in wreath products*](https://arxiv.org/abs/2107.04645)

Reducing $q$ modulo two gives precisely the even-sum binary vectors
above each permutation. Any representative can have its total adjusted
by two at one site, and zero is an available binary vector over every
permutation. Thus after retaining only the squares of the phases, the
projection does have a multiplicative section given by the colour
offset. The replay proves its realization and multiplication law.
Each squared lift has 32 full lifts, corresponding to even sign masks.
This freedom to choose a section concerns a selected lift
per permutation. The entire squared action still has a 32-element
kernel.

## A tree of full cycles

The following splitting criterion is a written proof.

Consider at least two cycles of length at least two, with each cycle
after the first attached at exactly one previously registered site.
On its support a generator rotates through one step of its cycle with
one constant spin half-phase. One lap contributes $-1$ and all off-cycle
sites are fixed with unit phase. This is the full-cycle strict disk
model on an invariant register. Normalize each new squared phase
potential to agree with the existing potential at the attachment site.
A sitewise square root of the combined potential then changes the
remaining phases into signs. A full lap has sign mask equal to its
cycle support, so each generator's total sign parity is odd.
[Squared phase field for a hinge](physics-hinge-frames.md#the-squared-phase-field)

The positional group contains the alternating group. For two cycles
$a,b$ meeting at $j$, their commutator is the three-cycle on
$(j,aj,bj)$. Conjugation by each cycle's powers gives three-cycles on
successive pairs of its sites and the fixed third site of the other
cycle. Their supports can be glued successively. Alternating groups on
two sets sharing two sites $s,t$ generate the alternating group on the
union, since the cycles $(s,t,u)$ generate it as $u$ ranges over the
other sites. For a newly attached cycle use this same two-cycle argument
with an old three-cycle through the attachment site, and glue again.
The positional group is alternating if every length is odd and symmetric
if some length is even, by the signs of the generators.

Conjugating one lap mask gives every subset of the same size. The
alternating group on the register is transitive on subsets of that
size, and a cycle support is nonempty and proper. Differences of two
such masks can mark an arbitrary pair, so all even masks occur in the
kernel. An odd cycle supplies an odd mask as well. When all lengths are
even, every letter has odd positional sign and odd total sign-mask
parity, so only even masks can occur in the kernel. Translating by a
reference lift now gives the full fibre over each permutation.

If any length is odd, the gauged extension splits by selecting zero
sign masks. If all lengths are even, a lift must have total mask parity
equal to its permutation parity. At odd register size, assign the
constant all-one mask to each odd permutation and the zero mask to each
even one to obtain a section. At even register size a transposition's
chosen mask would sum to zero on its exchanged pair, because its lift
must square to the identity. Commuting with a transposition of two fixed
sites forces the mask to agree at those sites. Hence its fixed-site
contribution is also even, contradicting the required odd total.
This proves the splitting test for the stated tree model. Its Lean
formalization and the case of cycles with more than one shared site
require separate arguments.

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Smoothing.SquareExtension
lake env lean --run scripts/smoothing/SquareExtension.lean
```

The replay checks the smooth phase transfer, prints the axioms used by
both the transfer and the finite classification, and enumerates the
actions starting from the two positive generators.
