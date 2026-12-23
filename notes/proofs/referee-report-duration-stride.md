# Independent review of pulse duration and stride spectra

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A timed flag record identifies a period in the presence of bit
substitutions. The period determines the delay tables. Restricting
these tables to the units and extending by maximal rank gives a
second experiment, whose normalized spectrum alone can forget a
factor of two. I found no blocking defect in the
[duration proof](walls-pulse-duration.md) or the
[stride proof](holonomy-stable-stride.md). The general integer
formula conjectured at radius two remains open.

## Duration

The [placement](../../TDCSG/Walls/PulseDurationDisk.lean) uses a
calibrated bit. Above two it records nonmembership. Complementing
both candidate records preserves their Hamming distance and swaps
rises with falls. The raw [one-flag experiment](physics-pulse.md)
always records membership. Both conventions have a unique rise. The
hypotheses allow a different seed and a different distance from the
left centre for each candidate. This is a worst case over placements.

At two, strict clearance and $0<\rho<2$ give a right-hand arc length
strictly between $n/3$ and $n/2$ measured in site spacings. An open
arc avoiding all sites at its ends contains either the floor or
ceiling of its length. Every integer from $\lfloor n/3\rfloor$ to
$\lceil n/2\rceil$ lies within distance strictly less than one of a
permitted length. Centring the run then puts both ends strictly
in gaps. This includes the longer choice for odd $n$. A fixed known
circle or a fixed positive clearance margin could restrict the list.

For unrestricted widths, I checked the two directed edge counters
on the internal transitions. A reversal of edge direction costs
two in the counters. Each differing bit is charged at most twice.
Under $n\nmid m$ a hit sent to the next long edge cannot land on
a hit. Returning the final hit to its predecessor could duplicate
another image only at separation $2m$. The proof explicitly reserves
a period when $n\mid 2m$. This gives the odd-cutoff improvement
in [identifies_iff](../../TDCSG/Walls/PulseDuration.lean). For
instance at $K=9,t=2$ the sharp unrestricted length is 40.
Reconstructing the whole phased record can take 45. The second
bound uses two permitted nested widths, also available at radius
two. The two balls meet at distance exactly $2t$.

### Fixed error and endpoint costs

I checked formula (2) using an integer mismatch budget $H$.
For the large-$K$ hypothesis in the proof, the small-period
exclusion also works for odd $H$ by using $\lceil H/2\rceil$
errors in the unrestricted upper bound. If $m\le12(H+1)$, even
$12(H+1)(H+2)$ ticks suffice. For $n\le5(H+1)$ and larger $m$,
the first multiple of $n$ reaching $H+1$ is at most $6(H+1)$,
leaving a full long block in the candidate prefix. The
[shift bound](../../TDCSG/Walls/PulseDurationShift.lean)
excludes that case.

An agreement at each end of the trimmed core is essential.
Between agreements separated by $\ell$ mismatches, all possible
edges span only $\ell$ positions in the sense of last index minus
first. With runs longer than $H$, neither word can change twice.
There must be a change in just one word at each end of a nonempty
mismatch run. Hence the paired edges have the same direction and
their displacement cost counts every mismatch exactly once.

With $j$ pairs of one direction the minimum is
$(m-n)\lfloor j^2/4\rfloor$. For equal counts the unused short run
has length at most $G(n)=\lceil2n/3\rceil$. For counts differing
by one the span is at most a whole multiple of $n$. Reducing the
maximal counts costs at least $\min(G(K-1),K-1-G(K-1))$ ticks,
more than can be recovered by trimming. At full span in the first
branch with $3\mid K$, the short width is one below the least
long width. Odd $q$ forces the same unique median for both edge
types, precluding simultaneous minimal costs. Increasing the short
width sacrifices exactly one tick. For even $q$, adjacent medians
absorb the offset. In both branches the next lag is
$\lceil q/2\rceil=S(q+1)-S(q)$, strictly greater than the
remaining mismatch budget. Thus the constructions include the
trailing partial run. Adding one to their ambiguous length gives
the first identifying length.

### Growing error and drift

For four and eight the shift by four leaves the short word fixed.
Over a full cycle the long word differs from its shift in at least
four bits, forcing two raw mismatches. Every seven consecutive
ticks therefore contain at least one mismatch. Equal width two
places the two discrepancies consecutively and leaves six clean
ticks. For the other large-period cases in the proof,
$p+m\le m(m-1)/3+m\le K^2/2$. The rate bound
$(3/11)(L-K^2/2)$ reaches $L/4$ already at $6K^2$.
For the remaining coprime pairs the minimum of
$\alpha+\beta-2\alpha\beta$ on the stated rectangle is $7/20$.
At six and eight, conditioning on parity gives at least $1/3$.
Discarding fewer than 56 ticks from the latter bounds is harmless
at $L\ge6K^2$, $K\ge8$. This verifies the exact $8t+7$ endpoint
when $t\ge K^2$.

For $Q=L/K\to\infty$ with $Q=o(K)$, an adjacent pair aligned at
the middle gives $o(L)$ cost. A minimizing pair must have
$m\to\infty$ and $n>m/2$. For all $j\le J=\lfloor L/(2n)\rfloor$
the shift inequality uses at least $\lfloor L/(2m)\rfloor$
complete periods. Thus every $j(m-n)$ in this range lies within
$o(m)$ of a multiple of $m$. Starting at zero with step
$a=m-n=o(m)$ prevents crossing even $m/4$, hence $Ja=o(m)$.
The differences used in pairing the full short blocks are at most
$2Ja$. Restricting a comparison from $m$ to $n$ removes at most
$a$ discrepancies per pair. The sum of the block separations is
$\lfloor\lfloor L/n\rfloor^2/4\rfloor$, giving the matching
$Q^2/2$ leading term.

At $L/K^2\to\lambda>0$, an unbounded $m$ with $m/K\to0$ or
$a\to\infty$ admits a first crossing in $o(L)$ ticks. The remaining
case has $m/K\to c>0$ and fixed $a$. On each short block the long
phase differs from a full linear turn by at most $a/m$. Counting
grid points near the two endpoints changes the comparison by
$O(a+1)$ bits per block. The accumulated phase range tends to
$a\lambda/c^2$, including possible complete turns. Two centred
intervals of lengths in $[1/3,1/2]$ give the lower envelope
$\min(2/3,2\|\theta\|)$ at equal lengths $1/3$. Its integral
over one turn is $4/9$. The least residual integral at length $r$
is attained about zero, with $g(r)-r/4\ge-1/32$. Even one full
turn absorbs this deficit. Before the first full turn the bound
follows from the two pieces of $g$. This gives the rate
$\min(\lambda/2,1/4)$ with matching adjacent and four-eight
examples. Inversion at $2t$ gives the stated uniform equivalent.

### Independent finite search

I used common cycles instead of the script's packed prefixes.
For each $3\le n<m\le55$ I enumerated both width ranges, fixed the
short rise at zero and varied the long offset modulo $\gcd(n,m)$.
A common time shift recovers every omitted pair of phases. For
each of 131,129 representatives I formed the ordered mismatch
positions $p_i$ over a cycle of length $P$. With $s$ positions,
write $2t+1=cs+r$ and use
$$
 cP+\max_{0\le i<s}(p_{i+r}-p_i),\qquad p_{j+s}=p_j+P .
$$
The expression counts through the first forbidden mismatch
starting immediately after an earlier mismatch. A safe pruning
bound for the last maximum is $P-s+r$, since at least $s-r$
ticks are needed for the complementary gaps.

Every $8\le K\le55$ and $0\le t\le3025$ agreed with the larger of
$8t+7$ and one plus (2) without its size condition. In particular
$K=8,t=3$ requires 31 ticks, exceeding the adjacent prediction of
29. The sweep includes each transition near $K=4\sqrt t$ in that
range. Extending the conjecture to all cutoffs needs control of
mismatch intervals containing a whole short run. The exact
long-regime theorem already covers larger budgets for those cutoffs.

The deletion example counts received ticks. In $e+1$ short cycles
only $e$ skipped long zeros need to occur before the last reading.
Two explanations split the received indices at at most $2e$ gaps.
A longest shared consecutive piece gives the clean upper bound.
An isolated misindex with the clock restored has a different effect
from a persistent index shift.

## Stable images and extensions

I checked the full chain from the [measured tables](../../TDCSG/Continuation/StableStride.lean).
The reference transpose cancels the unknown rise. The table pushes
columns forward, so the transpose on the unit block acts on
observables. At the first stationary image $n^kR=n^{k+1}R$ the
single endpoint condition $un^k=n^{k+1}$ selects exactly a coset of
units. Before stationarity it selects none. For example at level
twelve and stride two the coset is $\{5,11\}$ at depth two.

For a finite commutative ring let $e_n$ be the common idempotent
power and $H_n$ the units fixing $e_n$. The patched unit
$ue_n+1-e_n$ lies in $H_m$ whenever $u\in H_{nm}$, and dividing
$u$ by that unit gives a member of $H_n$. This proves the reverse
inclusion in $H_{nm}=H_nH_m$, required for the uniform averages to
compose. On each character line a nonzero competitor must equal
the lift phase because it sends $e_n$ to one. A zero at $n$ gives
a zero at the same idempotent. These statements justify both orders
of the factorization by $B_{e_n}$ and the
[pointwise equality criterion](../../TDCSG/Continuation/StableStrideRank.lean).
The [selection theorem](../../TDCSG/Continuation/StableStrideSelection.lean)
requires the retained set for a product to be the intersection
for its factors. Arbitrary independent choices at individual
strides could fail this condition.

The written stochastic classification follows from the support
and maximum-mass tests on each idempotent convolution. The subgroup
chosen for each deleted prime component may include units from
other components. Its product with the other chosen subgroups gives
all further losses. For the maximal channel the output class is a
permutation of the input class, and the conditional output inside
it is uniform. This gives capacity $\log_2|U/H_n|$ in one use.
On amplitudes the same average is a projection followed by phases.
The average of conjugations preserves trace and keeps a matrix
entry precisely when the two characters agree on $H_n$.

### Spectra and registration

The [ordinary matrix reading](../../TDCSG/Continuation/StableStrideReading.lean)
includes the zero stride at index $N$. An extension's nonzero
character coefficients admit a least stable image size $d$.
Multiplying a minimizer by any surviving stride can only divide
$d$, forcing equality. This gives the full Dirichlet row modulo
$d$, possibly with extra zero primes. The
[rational separation theorem](holonomy-rational-row.md) then
identifies that row. Its restriction to units identifies its
character at known modulus. Even spectral inclusion at the same
modulus suffices.

For $N>M$, spectral inclusion from the larger level gives
$B_{1+M}=I$. With $e=e_{1+M}$, the lift and $2e-1$ must both act
trivially, hence equal one by faithfulness on units. It follows
that $Me=0$ and $2e=2$. Thus $2M=0$ in the larger ring and even
$M$ would already vanish. Only odd doubling remains. In that
case arbitrary extensions agree spectrally exactly when the larger
rows survive two and descend to the smaller rows. The maximal
extensions always do. The unnormalized stochastic block instead
has spectral radius $\sum_{j=1}^N q^j$ by the constant vector and
the row sum bound.

I checked the written query bounds with the complete exact matrix
as one observation. A passing scrambled list surjects onto the
image monoid after normalization. Its restriction to units is
bijective since every invertible image comes from a unit lift and
the discarded factor at two has trivial unit group. Equal fibre
counts force the discarded idempotent to act trivially. Taking a
common large power equal to one modulo the unit exponent proves
descent to the image monoid. Local unit group size and the size
of a fibre deleting only that component determine the prime power.
Thus a passing map preserves the zero fibre even when other fibres
tie it in size. The swap lower bound works on the identity
transcript and so includes adaptive deterministic queries. At five
the two unqueried units can be opposite in cyclic exponent, explaining
the three-query exception. With affine labels, the opposite-tick
test reduces to $N\mid4b$ and even $b$ when $4\mid N$. The
one-query obstruction can change the slope as well as the shift.

### Independent controls

* I iterated the image sets, tested every unit at all depths up to
  first stationarity, counted distinct coset rows and checked exact
  convolutions for all ordered stride pairs in $\mathbb Z/N$ for
  $1\le N\le48$, in $\mathbb Z/4\times\mathbb Z/8$ and in
  $(\mathbb Z/m)[x]/(x^2)$ for $m=2,3,4,5$. All 40,026 products
  had the required uniform multiplicities.
* I generated unit characters by adjoining a generator and choosing
  each possible phase at its first power back in the subgroup. At
  levels 1 through 18 I enumerated the optional zero primes on every
  line, giving 151 possible rows counted across levels, including
  102 maximal rows. At $1/2$ and $3/7$ I reduced the numerator in
  the power basis modulo $\Phi_{240}$ and divided by the exact
  geometric denominator. Each setting gave 89 distinct values.
  Every repeated value had identical coefficients on a common
  period. Maximal spectra coincided across levels exactly at odd
  doubling.
* Using prime-power labels for translations and projections, I
  checked 105,386 affine permutations at levels 3 through 80.
  The opposite-tick decision agreed with the criterion. Where two
  queries are needed, each individual index admitted a failing
  labeling matching the identity there. I also enumerated every
  permutation through level nine. The counts through eight matched
  the script. At nine, 72 passed and 30,168 additional permutations
  passed only the opposite-tick test. For levels three through nine,
  forbidden swaps on the identity transcript gave lower bounds
  $1,2,3,4,6,4,6$ respectively.

The exact spectrum and query results assume the indicated
registration and gain information. Neither asserts a uniform
gap with growing modulus. A next test is to bound the smallest
distance between two normalized spectra from different extensions
at a fixed order, then compare it with the separation obtainable
from individual delay tables.

## Verification and replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/walls/PulseDuration.lean
caffeinate -i lake env lean scripts/continuation/StableStride.lean
```

The library and all 23 example modules built in 11,368 jobs. The
20 existing unused-tactic warnings were in the critical radius
proofs at eight and twelve. All 4,654 self-tests passed. The engine
found no errors in 16 animations and no labels closer than three
pixels. Both scripts passed. Fresh downstream clients compiled
through `TDCSG`, `TDCSG.Walls`, `TDCSG.Continuation` and both direct
entry points. They tested both sides of the clean and noisy cutoffs,
a strict placement at eight, a shift at four against eight,
a measured lift at eight, rank equality over a product ring, spectral
inclusion at nine and both outcomes of the cross-level comparison.
A further client used an actual radius-two flag at order eight to
exclude a lift of stride two at depth two and exhibit one at depth
three. I checked the internal links and anchors, parsed all eleven
role files and verified the portable goal byte for byte.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all root kinds](referee-report-walls-star.md#reproducing-the-replay)
and the selector below. When parsing the axiom output, allow an
apostrophe inside a name such as `Extends.factor'`. The capture
`^'(.+)' ` before the axiom message works.

```lean
  let selected (m : Name) :=
    ["TDCSG.Walls.PulseDuration", "TDCSG.Continuation.StableStride"].any fun stem ↦
      m.toString.startsWith stem
```

| Module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `PulseDuration` | 4 | 1 | 0 | 0 | 0 |
| `PulseDurationBasic` | 10 | 9 | 0 | 0 | 0 |
| `PulseDurationDisk` | 2 | 0 | 0 | 0 | 0 |
| `PulseDurationEdges` | 5 | 0 | 0 | 0 | 0 |
| `PulseDurationShift` | 3 | 0 | 0 | 0 | 0 |
| `StableStride` | 11 | 0 | 0 | 0 | 0 |
| `StableStrideAction` | 19 | 7 | 0 | 0 | 0 |
| `StableStrideBasic` | 17 | 7 | 0 | 0 | 0 |
| `StableStrideCycle` | 12 | 1 | 0 | 0 | 0 |
| `StableStrideEndpoint` | 6 | 2 | 0 | 0 | 0 |
| `StableStrideLevel` | 6 | 0 | 0 | 0 | 0 |
| `StableStrideRank` | 14 | 1 | 0 | 0 | 0 |
| `StableStrideReading` | 12 | 2 | 0 | 0 | 0 |
| `StableStrideSelection` | 13 | 11 | 1 | 1 | 1 |
| Total | 134 | 41 | 1 | 1 | 1 |

All 178 public roots passed `#check` and `#print axioms`. Lean
4.36.0 accepted the 437,628,838-byte export from an empty
environment. I matched each root by name and kind. The dependency
closure contained 46,965 theorems, 12,450 definitions, 1,151
inductive types, 1,254 constructors, 1,153 recursors and two
opaque declarations. Its axioms were exactly `propext`,
`Classical.choice` and `Quot.sound`. The reviewed Lean modules and
scripts contain no proof placeholders, native decision shortcuts
or new axioms.
