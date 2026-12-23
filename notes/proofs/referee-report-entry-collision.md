# Independent review of calibrated entries and spectrum matching

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [collision and gap results](holonomy-entry-collision.md) pass.
Lean checks distinct stochastic extensions at a fixed pair of unit
labels, equality of their ordinary readings at one half, inequality
of their spectra and the paired and Euclidean bounds. The lift to
multiples, real Dirichlet zeros and loss of resolution under matching
have written proofs. The minimum level among all stochastic laws
remains open.

## Checking every unit ratio

I reconstructed each transition from the Chinese remainder
coordinates. A retained coordinate has a unit multiplier. Encode
uniform averaging by zero. Composition multiplies the three codes
coordinatewise because averaging absorbs translations on either
side. Modulo four the codes for strides zero and two must both be
zero. Keeping a multiplier two would send a unit outside the label
set. I checked the codes against the product stride for all
$2(2716^2+3783^2)=43{,}375{,}490$ ordered products. For each
stride I also enumerated the possible outputs from 1 by filling in
all lost coordinates. A support of size $h$ assigns each output
weight $1/h$. A unit stride has just its prescribed output.

For every output I summed the integer weights
$\varphi(N)2^{N-j}/h$ over strides $1\le j\le N$ that reach it.
These sums have common denominator $\varphi(N)(2^N-1)$ in the
normalized reading. I obtained the following complete lists.

| Level | First different operator | First different coefficient at the stated entry | All ratios tied at one half |
| ---: | ---: | ---: | --- |
| 2716 | 7 | 1067 at 101 | 101, 1459 |
| 3783 | 13 | 1843 at 2428 | 2428, 3689 |

Here is an independent written check of completeness for these
laws. Keep the [shift hypotheses](holonomy-entry-collision.md#a-shift-by-whole-auxiliary-periods)
on $d,p,r,k$ with $\varphi(d)>1$ and $r-1=2^k(p-1)$, but let
$w$ be any unit. Write $A$ for the progression $p\mid j$,
$j\equiv w\bmod r$ in the period, and $B$ for the one with
$p,r$ exchanged. Discard indices not coprime to $d$ in both.
Each progression is nonempty by the Chinese remainder theorem.
Put
$$
 S_X=\sum_{j\in X}2^{N-j}
 \left(\varphi(d)\mathbf1_{j\equiv w\bmod d}-1\right).
$$
Every parenthesis is odd since the units pair under negation.
The highest power of two dividing $S_X$ is therefore
$2^{N-\max X}$. A tie requires $2^k S_A=S_B$, hence
$\max A=\max B+k$. Reduction modulo $p,r$ forces
$w\equiv-k\bmod p$ and $w\equiv k\bmod r$.
The [shift identity](../../TDCSG/Continuation/EntryCollisionShift.lean)
gives sufficiency for every unit modulo $d$. Thus the number
of tied ratios in this family is exactly $\varphi(d)$.

Enumerating levels through 3783 first, then auxiliary divisors
and prime factorizations of the quotient, gave only the two
listed quadruples under these hypotheses. Both selected entries
separate at one third. The lift to level $L$ uses a surjection
on units even for new prime factors, where one can prescribe a
unit independently. Its fibre average cancels pullback in a
product of two nonunit operators. A mixed product uses translation
equivariance, and every unit difference already vanishes. Thus
division by the fibre size preserves both the tie and the nonzero
coefficient. At twice and three times the original level the
respective fibre sizes were 2 and 2 for 2716, 1 and 3 for 3783.

## The positive real Dirichlet crossing

For each selected entry I obtained the four stated coefficients,
period sum $N/\varphi(N)$ in each law and last value
$1/\varphi(N)$. Divide the difference by the indicated nonzero
constant so the exponential kernel is positive before $\log 2$.
At zero the factor $1-e^{-at}$ cancels the denominator's simple
zero. At infinity the leading exponential dominates every logarithmic
power. These bounds justify continuation to $\Re s>0$ and
differentiation under the integral. Multiplying by $(\log 2)^{-s}$
before differentiating introduces $\log(t/\log 2)$, of sign opposite
to the kernel. The derivative is strictly negative. Since the gamma
factor has no positive real zero, every crossing is simple and
there is at most one. At one the comparison uses the difference
after subtracting the common pole.

I checked the [script's](../../scripts/continuation/EntryCollision.lean)
cross products using a separate tail bound. Write
$D_j=(B_j-C_j)(1,w)$, let $j_0$ be its first nonzero index and
sum $D_j j^{-s}$ over one period. The absolute remainder is at
most $N^{1-s}/(s-1)$ by $|D_j|\le1$. Dividing by
$D_{j_0} j_0^{-s}$ gives the following intervals by integer
comparison, including the tail, whose scaled bound is below
$10^{-100}$ at all four points.

| Level | Left endpoint and scaled interval | Right endpoint and scaled interval |
| ---: | --- | --- |
| 2716 | $740$, $(-0.00365,-0.00364)$ | $741$, $(0.000099,0.000100)$ |
| 3783 | $1278$, $(-0.000830,-0.000829)$ | $1279$, $(0.000797,0.000798)$ |

## Pairing and loss of resolution

On the same character line two nonzero coefficients agree by
the [stable action](holonomy-stable-stride.md). Their difference
has modulus at most one, with equality at the first disagreement.
Factoring a composite excludes it as the first index. Prescribed
unit translations then force that prime to divide the level.
For an odd prime $p$ the factorization of $p+1$ uses only earlier
indices. At two the potentially cancelling terms at three and six
share one factor. In the case where the second line vanishes at
three, the lower bound after grouping is
$(1-q^2)^2-q(1-q)=1-q-q^2+q^4$. In the other cases
$1-q-q^2$ suffices. Deducting $q^3+2q^5$ for the remaining
terms leaves at least $1/16$ even at one half. The Lean
[operator theorem](../../TDCSG/Continuation/EntryCollisionNorm.lean)
transports the actual unit coordinates to Euclidean space. Its
orthogonal character basis need not be normalized since the same
length occurs on both sides of each line estimate. A first
operator disagreement is first on some line and no earlier on
any line. The argument needs no positivity hypothesis.

At twelve the sign modulo four exchanges partners with the
product line, cutting the maximum cost from $504/4095$ to
$252/4095$. At $28\ell$ the laws agree below seven, including
the full averages at every even stride. At seven only the lifted
sign modulo four changes. The principal line survives both
averages and every line nontrivial on the other factors dies
in both. The limiting endpoint difference is positive because
the term at seven dominates the multiples from fourteen onward.

In the proposed two-angle series the imaginary tail costs at
most $1/256$ and its derivative in the first angle at most
$10/256$. At the positive boundary the upper bound is
$-3/80+1/32+1/256<0$, and at the negative boundary the lower
bound is positive. The derivative stays negative. At the far
endpoint the real change is less than
$1/160-1/32+2/256<-1/64$. This covers the needed interval.
After truncating, any nontrivial fixed Laurent monomial averages
to zero over all characters modulo every sufficiently large prime
by unique factorization and orthogonality. Each open box therefore
contains enough nonprincipal characters for the finite mesh.
Shifting the matches along that chain uses each label exactly once.
This proves convergence for growing levels without a rate.

I verified the orders of the three generators and recomputed
the indicated permutations through index 96. The maximum distances
were approximately $0.0078120232$, $0.0042900999$ and $0.0025363467$.
The truncation tail is at most $2^{-96}$ per reading. Floating-point
rounding and optimality of these permutations are uncertified.
The [determinant examples](holonomy-stride-mellin.md#the-first-two-collisions-written)
at 14 and 24 have distinct dyadic entries as stated. The quadratic
choice at 14 can have negative mass.

## Verification and replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/continuation/EntryCollision.lean
~~~

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with the [public root kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Continuation.EntryCollision"
~~~

The library and all 23 example modules built in 11,796 jobs.
The 20 unused-tactic warnings came from the existing eightfold
and twelvefold critical-radius files. All 4,654 self-tests passed.
The engine found no errors in 16 animations and no labels closer
than three pixels. The collision script passed. Fresh clients imported
`TDCSG.Continuation.EntryCollision`, `TDCSG.Continuation` and
`TDCSG` separately. They extracted the fixed-label tie and unequal
spectra, tested both nonunits modulo four, checked signed contrasts,
and specialized the operator and paired bounds at two and three.

All 88 public roots across seven modules passed `#check` and
`#print axioms`. I matched 52 theorems, 30 definitions, two inductive
types, two constructors and two recursors by name and kind.
Lean 4.36.0 accepted the 432,128,853-byte export from an empty
environment with the default kernel. Its closure contained 46,609
theorems, 12,408 definitions, 1,148 inductive types, 1,251 constructors,
1,150 recursors and two opaque constants. Its only axioms were
`propext`, `Classical.choice` and `Quot.sound`. The seven modules and
script contain no proof placeholders, native decision shortcuts
or new axioms. I parsed the eleven project roles, checked 354
local links including 16 anchors across the guides, paper and
report, and compared the portable goal byte for byte.
