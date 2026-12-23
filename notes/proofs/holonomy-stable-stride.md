# What one stride spectrum determines

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

From one [binary record](physics-pulse.md) we can read multiplication by
each stride on the whole cycle. Suppose we retain only the regular action
on its generators and require all strides to compose. **At each stride
there is exactly one operator of largest possible rank.** These operators
compose and have a local description by endpoint agreement. Even allowing
arbitrary complex extensions that throw away additional information, one
rationally weighted **unordered set of eigenvalues** identifies the entire
extension at a known modulus.

The [Lean entry point](../../TDCSG/Continuation/StableStride.lean) uses
namespace `TDCSG.Continuation.StableStride`. Sections through the
odd-doubling theorem describe checked results unless marked otherwise.
The stochastic classification and query bounds below are written proofs.

## Input and output

For a positive modulus $N$, let $P_n$ be the integer delay table of
[PulseMatrix](../../TDCSG/Physics/PulseMatrix.lean). The flag needs exactly
one cyclic rising edge. [PulseRecord](../../TDCSG/Physics/PulseRecord.lean)
supplies one strict orbit at each radius above one and order at least
three. By `Single.entry`, column $x$ has its one at $nx$. The same
calculation works for any such oscillator. Identifying successive delays,
multiplying the tables and deciding what information to retain are
observer operations.

1. Take $U$ to be the indices with nonzero determinant (`unit_iff`).
   On observables $f:U\to \mathbb C$ the transposed unit block acts by
   $T_u f(x)=f(xu)$ (`measured_translate`).
2. Iterate $P_n$ until successive sets of hit rows agree. Write $S_n$
   for that image and $k$ for the first such step. Start at $k=0$.
3. Keep all $u\in U$ such that $P_u P_n^k=P_n^{k+1}$. Equivalently,
   $u$ and $n$ act identically on $S_n$. Average their $T_u$ uniformly.
   Denote this operator by $A_n$.

For example, modulo twelve at stride two the images have sizes twelve,
six and three. The two lifts are five and eleven. At stride three the
image has size four and the lifts are seven and eleven. Both averages
have rank two. Their product has rank one. Modulo four, stride two has
no feasible lift at depth one. At depth two both units are allowed.

## Proof over any finite commutative ring

Write $R$ for the ring and $U=R^\times$. The [stable image lemmas](../../TDCSG/Continuation/StableStrideBasic.lean)
give a common positive $l$ such that $e_n=n^l$ is idempotent for every $n$.
Indeed two power maps $i<j$ agree by finiteness. Use any positive
multiple of $j-i$ at least $i$. Then $e_{nm}=e_ne_m$, and $e_u=1$
for units. The eventual image is $e_nR$. Put

$$
 H_n=\{u\in U:ue_n=e_n\},\qquad t_n=ne_n+(1-e_n).
$$

The inverse of $t_n$ is $n^{l-1}e_n+(1-e_n)$. Exactly the coset
$t_nH_n$ agrees with $n$ on $e_nR$. The averaging formula is
$A_n=T_{t_n}|H_n|^{-1}\sum_{u\in H_n}T_u$. This construction uses no
factorization. In particular $A_0$ averages all units, including in
the one-element ring.

[StableStrideAction](../../TDCSG/Continuation/StableStrideAction.lean)
uses the basis $w_\chi (u)=\chi (u)$ of unit characters. Linear independence
of distinct monoid homomorphisms and finite abelian duality give the
basis. Translation reindexes the subgroup sum, so the eigenvalue is
$\chi (t_n)$ if $\chi$ kills $H_n$ and zero otherwise. To see why this rule
composes, $H_{nm}$ contains $H_n,H_m$. Conversely, for $u\in H_{nm}$,
$v=ue_n+1-e_n$ is a unit with $v\in H_m$ and $u/v\in H_n$. Thus surviving
a product means surviving both factors. The product of the two lifts
agrees with $nm$ on $e_ne_mR$. This proves composition on the basis.

For a competitor $B:R\to \operatorname{End}_{\mathbb C}(\mathbb C^U)$ require a unital
multiplicative map with $B_u=T_u$. Commuting with every $T_u$ forces
$B_nw_\chi =b_\chi (n)w_\chi$ by evaluation at one. A nonzero $b_\chi (n)$ makes
$b_\chi (e_n)$ a nonzero idempotent, hence one. Then $ue_n=e_n$ forces
$\chi (u)=1$, and $ne_n=t_ne_n$ forces $b_\chi (n)=\chi (t_n)$. In particular

$$
 B_n=B_{e_n} A_n=A_n B_{e_n}.
$$

Consequently the range of $B_n$ lies in the range of $A_n$. If their
dimensions agree then $B_{e_n}$ fixes that whole range, so $B_n=A_n$.
[StableStrideRank](../../TDCSG/Continuation/StableStrideRank.lean)
proves `Extends.factor`, `Extends.rank_eq_iff` and `unique_maximal`.
By duality the surviving lines number $|U/H_n|$ (`action_rank`).

[StableStrideSelection](../../TDCSG/Continuation/StableStrideSelection.lean)
gives the converse. Independently for each $\chi$ choose a set of retained
strides containing all units, contained in the strides where $\chi$ kills
$H_n$, and containing $nm$ exactly when it contains both $n$ and $m$.
There is exactly one extension with those choices (`Selection.unique`).
Zero extension outside the units is possible. It loses even the
constant line at every nonunit.

## The first feasible test and the remaining information

[StableStrideEndpoint](../../TDCSG/Continuation/StableStrideEndpoint.lean)
shows that $un^k=n^{k+1}$ for a unit is possible exactly when
$n^kR=n^{k+1}R$. The forward direction uses bijectivity of $u$. For
the converse, write $n^k=nbn^k$ and iterate. The identity
$n^k=e_ne_bn^k$ gives $e_nn^k=n^k$. Thus $n^kR=e_nR$, so $t_n$
works and all solutions form the same coset. The measured statements
are `table_image`, `table_test` and `table_feasible`.

For a representation extending the unit action it suffices to test
**only the row at one**, even with complex weights. Whenever $f$
equals $c$ on the allowed lifts, require $B_nf(1)=c$. This is support
plus total mass one by testing singletons and constants. A surviving
$w_\chi$ is constant on the coset, so this fixes its multiplier. Every
other line is automatically killed. Thus the test is equivalent to
maximal rank (`Extends.local_iff`, `table_maximal`). Composition
matters. Picking a single allowed lift at zero can instead give the
identity on a nontrivial unit register, contradicting $T_u A_0=A_0$.

On a cycle the additive order $d$ of $e_n$ is $|S_n|$. Two residues
agree after multiplication by $e_n$ exactly when equal modulo $d$.
Reduction on units is onto, so $U/H_n$ is precisely the group of
units modulo $d$. In [StableStrideCycle](../../TDCSG/Continuation/StableStrideCycle.lean),
`cycle_rank` gives $\varphi (d)$, including $\varphi (1)=1$. A line survives iff
its conductor divides $d$, equivalently iff $n$ is invertible modulo
its conductor. Its multiplier is therefore the inducing primitive
character $\chi^*(n)$ (`primitive_wave`). At level six, $A_4=I$ despite
four being a nonunit. Setting nonunits to zero would give zero there.

For an arbitrary extension pick $a$ with $b_\chi (a)\ne 0$ minimizing
$d=|S_a|$. If $b_\chi (n)\ne 0$, minimality forces $|S_{an}|=d$ since
$|S_{an}|$ divides $d$. Thus $n$ is a unit modulo $d$. Conversely
each such $n$ agrees with a unit $u$ on $S_a$ and
$b_\chi (n)=b_\chi (ne_a)=b_\chi (ue_a)=\chi (u)$. Hence the whole sequence is a
Dirichlet character at some divisor of $N$ (`Extends.dirichlet`).
The chosen divisor need not be its conductor or least period.

## One exact rational setting

For any rational $0<q<1$ form the finite matrix

$$
 W_q(B)=(1-q^N)^{-1}\sum_{j=1}^{N}q^j B_j.
$$

The last term is the stride zero. On $w_\chi$ its eigenvalue is the
ordinary series $\sum_{j\ge 1}q^j b_\chi (j)$. The
[rational row theorem](holonomy-rational-row.md) applies across
different moduli, including at one half. Equal eigenvalues force
identical sequences. For fixed $N$ restricting a sequence to units
recovers $\chi$, so the spectrum is simple. If every eigenvalue of
$W_q(B)$ occurs in $W_q(C)$, the same row occurs on the same line
in both. The character basis gives $B=C$. See
[StableStrideReading](../../TDCSG/Continuation/StableStrideReading.lean),
`Extends.spectrum_eq`, `Extends.reading_injective` and `spectrum_recovery`.

The hypothesis fixes the regular action in **canonical unit labels**.
The eigenvalues themselves need no labels or multiplicities.
Conjugating the instrument by an unknown permutation leaves its
spectrum unchanged. A spectral reading cannot locate the physical
site called one. For example inversion of the unit labels conjugates
$T_u$ to $T_{u^{-1}}$, visibly different at five. Only the canonical
model is being identified. Also, at known $N$ the normalization may be
removed since it is a common known scalar.

## The unknown modulus

Suppose $N>M$ and every normalized spectral value at $N$ occurs at
$M$. Every recovered row is then $M$-periodic, so $B_{1+M}=I$.
Put $x=M$ in the larger ring and $e=e_{1+x}$. Then $B_e=I$.
The unit lift of $1+x$ acts as identity and must itself be one by
faithfulness, giving $xe=0$. The involution $2e-1$ fixes $e$ and
therefore also equals one. Thus $2e=2$, giving $2x=0$, and even
$x$ already vanishes. So $N\mid 2M$, forcing $N=2M$ and $M$ odd.
[StableStrideLevel](../../TDCSG/Continuation/StableStrideLevel.lean)
proves `level_constraint` for every extension. For maximal extensions
the converse holds (`maximal_spectrum_iff`). Lifting the characters
from odd $M$ to $2M$ is bijective and preserves the primitive rows.

**Written refinements.** With arbitrary extensions at the two levels,
equality requires that no line at $2M$ be killed at two and that the
odd-level rows agree after lifting their labels. Indeed every
Dirichlet row at a divisor of $2M$ that kills two is zero at $1+M$.
When all survive two, the levels furnished by the minimal-image proof
are odd, so every row descends. These descended rows form a valid
extension on $M$ by the diagonal construction. At most one such
extension can match. For the *unnormalized* finite block of a
stochastic extension the spectral radius is $\sum_{j=1}^N q^j$,
by positivity, constant row sum and the sup norm bound. It strictly
increases with $N$, resolving odd doubling. The two conventions
therefore answer different questions.

## Stochastic alternatives (written)

On a cycle, the Chinese remainder theorem gives one component for
each $p^a\parallel N$. Let $e_p$ set just that component to zero and let
$H_p$ consist of units supported there, meaning one elsewhere.
Write $D(n)=\{p:p\mid N,\ p\mid n\}$. Then $e_n=\prod_{p\in D(n)} e_p$.
Any complex extension chooses on each character line whether to
kill each prime component. The choice is forced to kill whenever
the local character is nontrivial. These choices are independent,
since the defining rule for products is union of lost components.

For stochastic extensions choose independently a subgroup
$K_p\supseteq H_p$ for every prime component. With $P_K$ denoting uniform
subgroup averaging, the complete list is

$$
 B_n=T_{t_n}P_{\prod_{p\in D(n)}K_p}.
$$

To prove necessity, $B_{e_p}$ commutes with the regular translations,
so it is convolution by its row at one. That probability is idempotent.
Its nonempty support is closed under multiplication, hence a finite
subgroup. At a point of maximum mass the convolution identity averages
masses over the entire subgroup and therefore forces them all equal.
The relation $he_p=e_p$ for $h\in H_p$ forces $H_p\subseteq K_p$. Conversely
independent uniform elements of two subgroups multiply to a uniform
element of their product, since all fibres have equal size. Lifts of a
product differ from the product of lifts by hidden units. This proves
composition and the formula.

All these alternatives are postprocessings of $A_n$. Its rows return
the input class modulo $H_n$ up to a known permutation and randomize
uniformly inside that class. Thus the classical information capacity
is $\log_2 \varphi (|S_n|)$ bits, attained by uniform input. Acting on amplitudes
by the same average first projects onto the surviving lines and then
applies the lift phases. Norm can decrease. At level five, stride two
is itself a nonidentity permutation, so the average need not be a projection.
Averaging conjugations on density matrices preserves
trace. In the character basis a matrix element between $\chi,\psi$ survives
exactly when their restrictions to $H_n$ coincide, with the relative
phase of the lift. These represent three different physical operations.

## How many queries check a labeling? (written)

Fix $N\ge 3$. A query at an integer tick $j$ gives the **whole exact
matrix** $A_{\pi (j)}$ for an unknown permutation $\pi$. Equivalently the
device can supply $J+(-1)^j \epsilon (A_{\pi (j)}-J)$ with $J=A_0$ and a known
nonzero gain. Accept precisely when the reference $A_{\pi (1)}$ is
invertible and $C_j=A_{\pi (1)}^{-1}A_{\pi (j)}$ is multiplicative.
This tests the labeling promise, a different problem from recovering
a representation already known to compose.

Discard a possible factor $2^1$, which has a singleton unit group.
On every remaining prime power, the local matrix is a distinct
translation for each unit and the same uniform projection for every
nonunit. The image monoid $S$ is therefore the product of unit groups
with one absorbing zero adjoined to each. To distinguish any differing
coordinate, test functions of that coordinate alone.

**Affine promise.** Write $\pi (j)=aj+b$, with $a$ a unit. Two queries
at $1,-1$ suffice. Invertibility of the reference and $C_{-1}^2=I$
say locally that $b\pm a$ are units and $(b-a)^2=(b+a)^2$. Equivalently
$N\mid 4b$ and $b$ is even if $4\mid N$. Indeed the odd prime powers must
divide $b$. On a retained power of two the normalized affine map
$f(j)=cj+d$ has $c+d=1$, $d$ even and $4d=0$. It preserves parity,
and on odd pairs
$f(i)f(j)-f(ij)=-cd(i-1)(j-1)=0$. This proves sufficiency. Necessity
uses multiplicativity at the opposite pair.

The minimum is one query if the odd part is squarefree and $16\nmid N$,
and two otherwise. In the former case the criterion says precisely
$A_b=J$, visible at zero, and both outcomes occur. Otherwise pick an
offending prime power and set $b=p$ there, zero elsewhere. This
violates the criterion. Against a sole query at $j$, if $p\mid j$
keep slope one, so both local results are projections. Otherwise set
the slope there to $1-p/j$, still a unit, keeping slope one elsewhere.
The query agrees with the identity labeling in either case.

**Arbitrary permutation.** Put $F=(N/\operatorname{rad}N)$ times
two if $2\parallel N$, with $\operatorname{rad}N$ the product of the distinct
prime divisors. The minimum is $N-F$, except for one query at three
and three at five.

Here are details of the quotient argument needed for the count.
For a passing labeling the normalized values range over $S$ with
the same fibre counts as $A$. The map on units surjects onto $S^\times$.
Indeed if $C_n$ is invertible, $C_{e_n}=I$, so $C_{t_n}=C_n$.
The unit groups have equal size, giving injectivity on units. No
residue losing a retained component can map to a unit, since the
corresponding hidden subgroup would then act trivially. The unit
preimage counts agree, so all residues unit on every retained
component do map to units. In particular the idempotent deleting
just the discarded factor, when present, maps to identity. Finally
pick $k$ at least every prime exponent with $k-1$ divisible by the
exponent of $U$. Then $s^k=s$ throughout $S$, and equal $A$ values
have equal $k$th powers of their indices on all retained components.
Deleting the possible discarded factor proves $C$ is constant on
each fibre of $A$. It induces a surjective endomorphism of $S$,
hence an automorphism preserving fibre sizes.

An automorphism permutes the minimal nonzero idempotents, each
supported on one coordinate. Its local group order $p^{a-1}(p-1)$
and the fibre count for deleting just this component, $p^{a-1}$
times the common discarded factor, determine $p,a$. Thus no
coordinates interchange. Multiplying by those idempotents shows
that on each coordinate the map is independently a group
automorphism fixing zero. Before normalization the only extra
freedom on $S$ is multiplication by a unit. All such maps pass,
as do arbitrary bijections within corresponding fibres.

The fibre containing zero has maximum size $F$, possibly tied. It is preserved
by every passing map. Query its complement and test whether the
answers admit a passing completion. If so the unobserved entries
are all $J$ by counting, proving the upper bound. On the identity
transcript, leaving more than $F$ sites permits a swap of two
different fibre values. If either fibre has another member the
swap breaks descent. Otherwise it would move precisely two points
of $S$. With several retained components, a nonidentity coordinate
moves at least two local points for every setting of the others.
In one component, a permutation of units given by an automorphism
times a translation has either no fixed points or a coset of a
proper subgroup as its fixed set unless it is identity. Thus a swap
is impossible with six or more units. The remaining single-factor
levels are $3,4,5,6,8,10$. At six and ten all fibres repeat. At four
and eight more than $F$ unqueried sites includes a repeated fibre.
At three only the zero location matters. At five the allowed unit
permutations are the dihedral symmetries on cyclic exponents modulo
four. Testing zero, one and minus one leaves only an opposite pair
which may be swapped. Leaving any three permits a forbidden swap
involving zero or adjacent exponents. These lower bounds allow
adaptive deterministic queries.

## Replay, controls and limits

From the repository root run

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Continuation.StableStride
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/StableStride.lean
```

The [script](../../scripts/continuation/StableStride.lean) checks examples at four,
twelve and the dyadic pair five and ten. It rejects six versus twelve
at two thirds. The targeted axiom checks report only `propext`,
`Classical.choice` and `Quot.sound`. Independent integer calculations
iterate images at 21 levels through sixty, check all earlier depths,
verify the rank via row sizes and test convolution for every pair by
counting products. The affine census has no disagreement with the
opposite-tick test over eleven levels. The zero-only test fails on
12 affine labelings at nine, 32 at sixteen and 24 at eighteen.
Checking invertibility by coprimality alone would incorrectly reject
two passing affine labelings at six.

| Level | Passing permutations | Additional permutations passing just the opposite-tick test |
| ---: | ---: | ---: |
| 3 | 2 | 0 |
| 4 | 4 | 0 |
| 5 | 8 | 16 |
| 6 | 16 | 272 |
| 7 | 12 | 708 |
| 8 | 576 | 8064 |

These are finite experiments. The proof of the general query count
above is separate. In particular the opposite-tick shortcut depends
on the labeling promise. Further tests should give quantitative
separation for noisy unordered readings and compare the resources
required for one weighted spectrum against querying individual
probabilities. The analytic question of summing the primitive
coefficients with Dirichlet weights also needs a separate argument.

## Literature

The scalar classification sits in the classical theory of
semicharacters of residue monoids. See
[Hewitt and Zuckerman, §§3–5](https://msp.org/pjm/1960/10-4/pjm-v10-n4-p20-s.pdf)
and [Parízek and Schwarz](https://dml.cz/handle/10338.dmlcz/126348).
[Steinberg](https://arxiv.org/abs/math/0607564) studies character
multiplicities and spectra for finite semigroups. The stochastic
idempotent argument is the finite group case of the Kawada–Itô
theorem, surveyed by [Salmi](https://arxiv.org/abs/1209.0314).
The rank comparison here fixes a single regular action. The
one-spectrum decoder combines its scalar rows with exact rational
separation. The proofs above do not assume a novelty claim.
