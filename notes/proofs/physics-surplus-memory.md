# One extra survivor in a moving spin memory

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

With $m=2e+1$ ordered slots and $e$ flagged losses, the local spin
alphabet below carries **$m^{1-o(1)}$ logical dimensions with vanishing
error**. The exponent is sharp. The key distinction is between a fixed
finite phase group and arbitrary phases. With finite phases we can
superpose many different occupation vectors without exposing the logical
state to the motion.

## Model and result

Fix a positive integer $c$ and put $m=2e+c$. Use the
[collective memory channel](physics-approximate-orbit.md) on the first
moving-frame spin line with the orthonormal site basis and counting
measure as in [SpinKL](../../TDCSG/Walls/SpinKLBasic.lean). There
is one common unknown word, an announced set of at most $e$ traced slots
and no side channel. The encoder and the decoder for each loss set are
chosen before the word. A decoder accepts arbitrary output sites. Error
means worst half diamond distance to identity, or worst infidelity on
the maximally entangled input. Neither criterion averages over the word.

Fix admissible orders $M,N$ and a positive-radius patch as in
[simultaneous matching](physics-spin-wrap.md). For an arbitrary base
point $z$ the allowed input alphabet is
$$
 \mathcal A=\{x\in B(0,q): (x-z)/(\operatorname{root}(M)^{-1}-1)
                  \in\operatorname{translations}(M,N)\}.
$$
Here $q$ is the patch radius and the subgroup consists of unrestricted
translations with trivial lift. For even orders and disk radius at least
128 take $q=1/10$. No invariance of this alphabet is required.

**Theorem (written proof).** Every positive integer sequence
$K=o((m/\log m)^c)$ is achievable with vanishing half diamond error.
For either criterion with error $\epsilon<1/2$,
$$
 (1-2\epsilon)K\le m^c .
$$
Thus at fixed positive tolerance below half, $\log K/\log m\to c$
for the optimal dimension. The logarithmic gap and the zero-error
problem remain. The lower bound applies to any infinite alphabet with
arbitrary common injections and phases of a fixed order dividing $L$,
for any fixed $L\ge2$. The upper bound uses joint matching. These
hypotheses hold simultaneously for the stated disk system.

The [spin lemmas](../../TDCSG/Physics/SurplusMemorySpin.lean)
`infinite_sites`, `joint_matching` and `even_matching` give infinitely
many sites and one word per finite injection, acting identically in
the transported frame. They apply `SpinWrap.finite_matching` to both
lists in the patch. By `word_phase_of_dvd`, on arbitrary inputs the
moving-frame action is diagonal with first phase of order dividing
$L=2\operatorname{lcm}(M,N)$. Active blocks contribute powers of
the corresponding half phase. Idle blocks act trivially. This covers
the actual closed rims and signed powers. The plane map is a permutation.

## Upper bound on a local alphabet

We need only a mean entanglement guarantee over uniform $e$-sets for
each word. Compress the state of the encoded entangled pair to a finite
list of basis strings and normalize, with trace norm cost below any
$\xi>0$. Indeed the retained mass tends to one, so the normalized
projected purification approaches the original vector. For vectors
$u,v$ the trace norm between their outer products is at most
$(\|u\|+\|v\|)\|u-v\|$ by expanding the difference. Channels contract
Hermitian trace norm by applying positivity and trace preservation to
the positive and negative parts.

Give each letter in this list a disjoint pool of $D_0$ fresh letters
**inside** $\mathcal A$. Independently choose one target per pool.
Every choice works on the whole list by a single literal word.
The original decoder for a loss set is the same for every choice.
Average the moved state before loss. For a matrix unit between strings
with different sets of names the average operator has trace norm
at most $D_0^{-1/2}$. Condition on all
choices except a name present on just one side. That side averages
$D_0$ orthogonal vectors, including when the name repeats. Thus
dephasing the **full input supports** before this experiment costs
less than $\xi$ for large enough $D_0$, by summing finitely many
terms. Dephasing after loss would be a different operation.

By linearity select one support of $k\le m$ names, one pure component
and one target injection with mean deficit at most
$\epsilon+2\xi$. The reference still has dimension $K$ and its
marginal need not be uniform. The chosen state uses $k$ possible
letters in each slot. No matching is needed on intermediate points,
elsewhere in the orbit or on decoder outputs.

Take two disjoint $e$-sets $X,Y$ with common remaining system $Z$ of
dimension $k^c$. Dilate each decoder on its own input, project onto
the reference and output entangled pair and undo the dilation.
The two unnormalized projections $u,v$ of the unit vector $x$ have
squared norms equal to the two fidelities. The decoder blanks can be
included in $Y,X$ respectively. On normalizing the projections their
$RX,RY$ marginals respectively are $I_R/K$ times states on $X,Y$.
This follows by factoring out the projected pair before undoing a
unitary on the traced side. Only finite inputs and outputs are needed
here. A finite channel has an isometric realization by factoring its
positive matrix of output blocks on matrix units, stacking the resulting
Kraus matrices and completing an orthonormal basis.

Diagonalize the two states with positive weights $s_x,t_y$ on their
supports. For normalized arrays $U,V$ at fixed $z$, the row Gram
identities for flattenings $RX\mid YZ$ and $RY\mid XZ$ give
$\sum_{x,r}|U_{xyr}|^2/s_x\le1/K$ for each $y$, and
$\sum_{y,r}|V_{xyr}|^2/t_y\le1/K$ for each $x$. Indeed the scaled
rows are orthogonal of squared norm $1/K$. The overlap uses only
positive rows of each array. Multiply these bounds by $t_y,s_x$
and apply Cauchy–Schwarz as in
[`crossSlice`](../../TDCSG/Physics/ApproximateOrbit.lean). Summing over
$z$ gives $K|\langle u,v\rangle|\le k^c\|u\|\|v\|$, also true for a
zero projection. Hence $K(\|u\|^2+\|v\|^2-1)\le k^c$ by
[`two_cut`](../../TDCSG/Physics/SurplusMemoryCut.lean), using
$\langle x,u+v\rangle=\|u\|^2+\|v\|^2$. Average over the disjoint
pairs and let $\xi\downarrow0$. Each marginal cut is uniform.
Half diamond error bounds target infidelity by the target measurement.

## What changes with a block cap?

The proof above can choose a different word of any finite length
for each requested matching. Let $k\ge1$ count **all** names on the
finite list before choosing a support. Give each a disjoint pool
of $D\ge1$ targets. For each of the $D^k$ independent choices,
require one common word of at most $B$ signed blocks preserving
the moving frame on the entire list. The
[pool bounds](../../TDCSG/Physics/MemoryBudget.lean) give two tests.

- A single name must have $D\le G(q,B)$ possible endpoints in the patch,
  with $G$ from the [geometric bound](physics-finite-freedom.md).
- The complete request needs $D^k\le 1+L_B+R_B$, where $L_0=R_0=0$,
  $L_{b+1}=(M-1)(1+R_b)$ and $R_{b+1}=(N-1)(1+L_b)$. Combine consecutive
  powers at a common centre and reduce planar exponents. Every assignment
  has a distinct planar effect on the probes. This counting argument
  never assumes that reducing powers preserves spin.

At $(8,8)$ the count simplifies to $3D^k+4\le 7^{B+1}$ by
`spellings_eight`. Two blocks give at most 113 planar actions.
Seven binary pools require 128. At disk radius 128 and $q=1/10$,
the single-name bound $G(q,2)=529/25$ permits two. The joint
count rules out this cap. For any fixed lists in this patch,
`exists_pooled` supplies some finite cap.

Before erasure, condition on all choices except one name present
only in the left word of a matrix unit. The conditional mean $H$
has a single nonzero column with $D$ entries of size $1/D$.
Its squared Frobenius norm is exactly $1/D$,
including repeated names. Thus `Pooled.coherence` gives
$(1+L_B+R_B)\|H\|_F^{2k}\ge1$. This controls a step in the
independent-pool proof. A bound on the fully averaged channel or
the optimal code under a block cap would require a further argument.

**Uniform targets.** For an isometric encoder of logical dimension
$K$, feed half a maximally entangled state into the encoder. The
erased-reference marginal has trace one. If $x$ selected erased
strings use at most $s$ survivor strings, the corresponding block
has rank at most $s$. For a uniform target of mass $p$ on that block,
at least $(xK-s)_+$ eigenvalues vanish, contributing at least
$(xK-s)_+p/(xK)$ absolute eigenvalue error for $xK>0$.
[Rank and normalization](../../TDCSG/Physics/MemoryBudgetRank.lean).
The [downstream test](../../scripts/physics/MemoryBudget.lean) encodes three
basis states by 012, 021 and 102. Erasing the first slot and selecting
zero leaves only the survivor strings 12 and 21. For a target of mass
$2/3$ on the selected block the rank bound gives at least $2/9$.
The actual diagonal is $(1/3,1/3,0)$, so the error is $4/9$.
Run `lake build TDCSG.Physics.MemoryBudget` followed by
`lake env lean scripts/physics/MemoryBudget.lean`.

**Same outputs, different recovery.** In the
[two-symbol experiment](../../TDCSG/Physics/MemoryBudgetRoutes.lean)
each erased slot holds a common marker. The two possible survivor
words are constant in two different names. Pack each as a single
symbol. One word per route moves the marker to a route-specific site
and acts on both survivor names. The even-order matching theorem
supplies all these words at some common finite budget. If both
routes agree on the survivors, a single decoder preserves all
matrix units for every normalized mixture. If one
route interchanges the names, any exact code on these two symbols
for two nonzero route amplitudes has dimension at most one. This
isolates the effect of hidden motion at a fixed cut. Compare the
[nine-input example](physics-loss-circulation.md#when-the-two-routes-share-outputs)
and the [independent review](referee-report-memory-budget.md).

## Superposing occupations

Choose $d\sim m/(C_L\log m)$ with $d\equiv m\pmod L$, for a
sufficiently large fixed $C_L$. Use $d$ distinct names and every
ordered string in which each name occurs $1\pmod L$ times. All names
occur. A column is the normalized sum over the $d!$ relabellings of
one such string. Distinct columns have disjoint supports. The common
phase of every term is the product of all name phases by
`sector_phase`. Let $T$ be the number of strings and $D=T/d!$.

Write $N_k(b)$ for the number of length $k$ strings with residue vector
$b\in(\mathbb Z/L)^d$. Uniformly for $k\in\{e,e+c,m\}$ and
$\sum_i b_i=k\pmod L$,
$$
 N_k(b)=(1+o(1))d^k/L^{d-1}.
$$
Indeed put $\omega=\exp(2\pi i/L)$. The exact identity
$$
 L^d N_k(b)=\sum_t \omega^{-b\cdot t}\Big(\sum_i\omega^{t_i}\Big)^k
$$
and the error bound by the absolute sum over nonconstant $t$ are
[`spectrum` and `uniform_tail`](../../TDCSG/Physics/SurplusMemoryResidue.lean).
The $L$ constant vectors supply $Ld^k$. Let $j$ coordinates differ
from a most frequent residue, so $d-j\ge d/L$. The squared modulus
of the inner sum is at most $d^2-2(1-\cos(2\pi/L))j(d-j)$ by
counting unlike pairs. Its normalized $k$th power in modulus is at
most $\exp(-\gamma_L kj/d)$ for $\gamma_L=(1-\cos(2\pi/L))/L$.
The relative error is bounded by
$(1+(L-1)\exp(-\gamma_L k/d))^d-1=o(1)$, for instance when
$C_L>6/\gamma_L$. In particular $T=N_m(\mathbf1)$ and
$\log D=(1+o(1))m\log m$.

Fix a cut into $e$ erased and $s=e+c$ surviving slots. Under the uniform
string law the probability of each **complete** survivor word $b$ is
$N_e(\mathbf1-\operatorname{res}(b))/T=(1+o(1))d^{-s}$.
The analogous estimate holds for the erased word. These two records
are correlated. Their residues determine one another. The probability
$\delta$ that either misses any name is at most
$(1+o(1))2d(1-1/d)^e=o(1)$. These bounds are uniform in the cut.

## A single encoder for every cut

Project each column onto the event that both sides see every name,
and write its erased-by-survivor matrix as $M_p$. Let
$H=D^{-1}\sum_p M_p^* M_p$. Its diagonal is the restricted survivor
law. It is diagonal because at fixed column and erased word containing
every name the relabelling is unique. Consequently
$\operatorname{tr}(H^2)\le(1+o(1))d^{-s}$ since $\operatorname{tr}H\le1$.
Here the squared cell mass summed over columns, after division by $D$,
is at most $1/T$. See [`completion_bound`, `sparse_purity` and
`sector_moment`](../../TDCSG/Physics/SurplusMemory.lean).

Choose a $D\times K$ matrix $V$ of independent uniform unit phases
divided by $\sqrt D$, followed by the column map. Fix a unit purified
input $\sum_i u_i\otimes|i\rangle$ with a $K$-dimensional reference.
The expected full erased plus reference output is the reference
marginal times the erased marginal of the normalized column projector.
For the projected columns the corresponding centered output has
expected squared Hilbert–Schmidt norm at most
$$
 D^{-2}\Big(\sum_i\|u_i\|^2\Big)^2\sum_{p,q}\|M_p M_q^*\|_2^2
 =\operatorname{tr}(H^2).
$$
Indeed the diagonal products of the phases are constant. Distinct
ordered off-diagonal products are orthogonal by independence and
vanishing first and second phase moments. Each ordered pair contributes
the squared norm of its coefficient, including all reference entries.
The last identity follows by cycling the trace. See `cross_purity`,
`reference_mass` and the [exact fourth-root moments](../../TDCSG/Physics/SurplusMemoryMoment.lean)
`phase_moment` and `reference_moment`. Fourth roots suffice for this
expectation. We use continuous phases for simultaneous concentration.

The expected trace norm deviation from the **full** mean is thus at
most $(1+o(1))\sqrt{K/d^c}+4\sqrt\delta=o(1)$. The first term uses
dimension $Kd^e$. For the second use the outer-product estimate on the
full and projected vectors, expected squared norm one and expected
discarded squared norm $\delta$, then Cauchy–Schwarz for the random
output and its mean. Missing-name events need not be classical flags.

Generate each angle by multiplying the normal distribution function
of an independent standard real Gaussian by $2\pi$. The matrix is
$\sqrt{2\pi/D}$-Lipschitz in Frobenius norm. The full trace norm
deviation and the squared norm lost to the bad projection are each
$2\sqrt{2\pi K/D}$-Lipschitz since $\|V\|\le\sqrt K$. The latter
function has mean $\delta$. A real $B$-Lipschitz Gaussian function
has centered exponential moment at argument $u$ at most
$\exp(\pi^2 B^2u^2/8)$. To see this, replace the mean by an independent
copy using Jensen, then integrate the derivative along
$g\cos t+g'\sin t$ from zero to $\pi/2$. Jensen for the uniform angle
reduces to a Gaussian velocity independent of the position with
gradient norm at most $B$. Smooth convolution and linear growth
justify the argument for Lipschitz functions. Optimizing the exponential
bound makes excess $1/m$ have probability $\exp(-\Omega(D/(Km^2)))$
or less per test.

Take both tests on all cuts and a $1/(mK)$-net of the unit inputs.
Disjoint half-radius balls give a net of size at most
$(1+2mK)^{2K^2}$. Its logarithm plus $m\log2$ is polynomial, so one
matrix passes every test. Extending off the net costs $O(1/m)$ by
the input Lipschitz bound $2(K+1)$. Traces then give
$\|V^*V-I\|=o(1)$. Replacing the singular values by one changes the
operator by $o(1)$ and preserves both estimates. This gives a single
isometry for all cuts.

## One decoder per erased set

For a fixed cut let the uniform erased plus reference trace error be
$\eta=o(1)$. For each input density matrix $\rho$ purify it on the
reference. Compare the encoded purification to the ideal logical
input tensored with a fixed purification of the erased target.
A contraction from the survivor into the fixed logical and ancillary
output space gives real overlap at least $1-\eta/2$. Indeed for the
two reduced states $A,B$, put $X=\sqrt A$, $Y=\sqrt B$. Testing
$X^2-Y^2=X(X-Y)+(X-Y)Y$ against the sign of $X-Y$ bounds its trace
norm below by $\operatorname{tr}(|X-Y|(X+Y))\ge\operatorname{tr}((X-Y)^2)$
using an eigenbasis of $X-Y$. The square-root purifications therefore
have the stated overlap. Their Schmidt decompositions identify each
actual purification with the corresponding square-root purification
by a partial isometry on the purifying factor. Composing one with
the adjoint of the other gives the contraction.

Write $W$ for the encoding into erased and survivor factors and $J$
for adjoining the fixed purification to the logical input. The real
overlap is $\operatorname{tr}(\rho\,\Re[J^*(I\otimes C)W])$ for
contraction $C$, with Hermitian part $\Re$. The resulting Hermitian
matrices form a compact convex set. If disjoint from matrices above
$(1-\eta/2)I$, strict separation gives a nonzero Hermitian separator
with finite lower bound on the latter set. It must be positive by
testing all positive rays. Normalizing its trace gives a density
contradicting the individual overlap guarantee. One contraction thus
works for every input. Complete it with $\sqrt{I-C^*C}$ in an
orthogonal failure branch, returning a fixed logical state there.
The vector distance to the ideal is at most $\sqrt\eta$. Partial trace
and purification give the same half diamond bound, since Schmidt
rank at most $K$ suffices.

To remove the unknown word, first measure the surviving set of sites.
On the projected good vector this set is fixed for the given word.
Rename it by any bijection to the chosen alphabet. Relative to the
true inverse the bijection differs by a permutation, under which all
columns and the good projection are invariant on simultaneous
relabelling. The erased factors are traced out. Thus the corrected
good survivor state with reference is exactly the no-motion good
state. Use a fixed output on impossible outcomes. Replacing the full
vector by its good component before and after this comparison costs
$o(1)$ uniformly by the squared-loss test. This step matters because
different surviving sets can be coherent. All measurements extend to
the site space by orthogonal projections with countably many occupied
outcomes on trace-class states. For fewer losses discard further
positions by a fixed rule. This finishes the written proof.

## Arbitrary phases and a positional marker

With unrestricted phases the residue construction fails. For example
counts $(3,1,3)$ and $(1,3,3)$ differ by the relative phase
$(z_1/z_2)^2$, which need not be one. For comparison, the following
fixed-count construction gives $K=o(m^{c/2})$ with vanishing error.
We include details of the positional test because its success depends
on more than the erased counts.

Set $t=\lceil\sqrt m\rceil$, $a=\lceil\sqrt{t^2-m}\rceil$,
$d=t-a$, $q=t+a$, $h=q+r$ where $r=m-dq=O(\sqrt q)$.
Use $d-1$ names of count $q$ and one marker of count $h$. Partition
the positions into full blocks of length $l=\lceil200\log m\rceil$
and a short remainder. Require the marker to use distinct full blocks.
Average each admissible column over the ordinary names only.

At a cut let $q_i$ be the counts and $x_i$ their erased counts. Before
the block restriction the numbers of words on the two sides are
$E_x=e!/\prod x_i!$ and $S_x=(e+c)!/\prod(q_i-x_i)!$.
For a uniform unrestricted string,
$\log(E_x/S_x)+c\log d$ is bounded above in probability.
Indeed set
$$
 f_b(j)=\log((b-j)!/j!)+(2j-b)\log((b+1)/2).
$$
It is odd about $b/2$ with increasing function values since its
increment is $-\log(1-((2j+1-b)/(b+1))^2)$. Each term
$f_{q_i}(x_i)$ has nonpositive mean by nesting the erased set into
one of complementary size and reflecting. Different terms have
nonpositive covariance by conditioning on one count, which decreases
the remaining sample size. Each second moment is $O(1/q)$.
In the middle half the increment bound gives
$|f_b(j)|=O((1+|j-b/2|)^3/b^2)$, elsewhere use $O(b\log b)$.
Sampling $b$ positions without replacement has tails
$2\exp(-u^2/(2b))$ about the mean. Expose successive positions and
use the conditional expectation martingale, whose increments are
centered in $[-1,1]$ by swapping two possible draws. Convexity bounds
the conditional exponential moment at $v$ by $\cosh v\le e^{v^2/2}$.
Integrating gives the sixth moment $O(b^3)$, with the mean within
$O_c(1)$ of half. The total variance is $O(d/q)$. The remaining terms
are $\log(e!/(e+c)!)+c\log((q+1)/2)+(h-2x_d)\log(1+r/(q+1))$,
equal to $-c\log d+O_{\mathbb P}(1)$ by the marker variance.

Couple to the restriction by keeping one uniform marker per occupied
full block and filling uniformly from unused full blocks, swapping
the displaced markers with the new positions. Symmetry gives the
desired marker law and conditional uniformity of the other names.
Expected swaps are $O(h^2l/m+hl/m)=O(\log m)$ by counting collisions.
With probability tending to one at most $\log^2m$ swaps occur and
all deviations from half are $O(\sqrt{q\log m})$ by the sampling
bound. Each increment of $f$ there is $O(\log m/q)$ and the extra
marker slope is $O(1/\sqrt q)$. Thus the rank-ratio estimate persists.

For a pool of $N\asymp m$ positions in blocks of sizes $b_i\le l$ put
$H=\sum_i b_i(b_i-1)$. For $k=O(\sqrt m)$ uniform distinct positions
the probability of distinct blocks has logarithm
$$
 -k(k-1)H/(2N^2)+O(k^3l^2/N^2).
$$
Given distinct blocks on $j$ draws, each position marginal is within
a factor $1+O(jl/N)$ of uniform. Fixing a position requires the other
$j-1$ draws, conditioned only on distinct blocks, to avoid its block.
The chance they hit it is at most $(j-1)l/(N-(j-2)l)$ by exposing
each draw last. Thus the expected number of forbidden remaining
positions is $jH/N+O(j^2l^2/N)$. Divide by $N-j$ and sum the log
increments. Excluding the remainder first costs $o(1)$ in logarithm.
This also proves that the restriction costs at most a polynomial
factor in the column dimension, which still has logarithm
$(1/2+o(1))m\log m$ by factorial bounds.

Write $j=x_d$, $k=h-j$, and $p_A(j),p_B(k)$ for the probabilities
including remainder exclusion on the erased and survivor sides.
On the deviation range their log difference is $o(1)$ since the
two $H$ values differ by $O(l(l+c))$ by complementary block sizes,
and $|j-k|=O(\sqrt{q\log m})$. The erased dimension is at most
$E_x p_A(j)$. On the $S_x p_B(k)$ admissible survivor strings the
diagonal weights are proportional to the numbers of erased extensions.
If occupied marker blocks forbid $U\le kl$ opposite positions, the
fraction of erased extensions is $p_A(j)\exp(-jU/e+o(1))$ uniformly.
Indeed the binomial avoidance ratio gives the exponential, and
deleting these positions changes $H$ by at most $2Ul$, costing
$o(1)$ in the distinct-block formula including its denominator change.
For an unrestricted draw from survivor full blocks $U$, counted with
multiplicity, is a sum of $k$ opposite sizes. The same martingale
bound scaled by $l$ gives deviations above $l\sqrt k\log m$ with
probability $\exp(-\Omega(\log^2 m))$. Conditioning on distinct
blocks costs only a polynomial. The exponent varies by $o(1)$ on the
typical set and is globally $O(\log m)$. Thus the ratio of second
moment to squared mean of extension counts tends to one. Both sides
see every name here, so the survivor purity conditional on $x$ is at
most $(1+o(1))/(S_x p_B(k))$.

Distinct erased counts have orthogonal survivor counts. Apply the
reference calculation blockwise, using the actual restricted flag
mass $p_x$. On the deviation range with
$\log(E_x/S_x)+c\log d\le\tfrac12\log(d^c/K)$ the trace error
is at most $(1+o(1))p_x(K/d^c)^{1/4}$ in expectation. Other blocks
cost twice their mean mass by positivity and together have vanishing
mass. For readout the marker is the unique surviving name without a
repeated block. Each ordinary name has at least $q/3$ occurrences
with high probability. Conditional on the marker and counts, its
surviving positions are uniform in the remaining pool. Counting
remainder positions as singletons gives
$H/N^2\ge1/(\lfloor m/l\rfloor+l)-1/N$ by Cauchy–Schwarz. The
chance of no repeat is at most $\exp(-l/20)$ for large $m$ by the
same distinct-block estimate. Union bound over names and include
readout failure as a separate squared-loss test in the Gaussian
argument. Read out the set of surviving names and the identity of
the unique repeat-free name by projection onto the corresponding
subspaces. The projection preserves the coherence of the ordered
record. The good readout respects ordinary permutations. The same
coherent comparison and recovery proof apply.

The rank argument for equal counts only excludes a particular target.
For an isometric encoder supported on a fixed type, the erased plus
reference block of the maximally entangled input has rank at most
$S_x$. The pure encoded vector in that block has survivor dimension
$S_x$. Comparing with $p_x I/(KE_x)$ costs at least
$p_x(1-S_x/(KE_x))_+$ in trace norm by testing its kernel. A mixed
replacement encoder that prepares the uniform classical mixture on
that type has erased plus reference block exactly $p_x I/(KE_x)$,
of rank $KE_x$.
For $m=dq$, $q\to\infty$ and $d/\sqrt m\gg\log m$ with diverging
ratio, the uniform count law has blocks with $\log(E_x/S_x)$ larger
than any fixed multiple of $\log m$ on nonvanishing mass. Pair names
and redraw each pair conditional on its total, keeping an unmatched
name. Changes to $\sum_i f_q(x_i)$ are conditionally independent and
symmetric. Each change has unconditional fourth moment $O(q^{-2})$
by the twelfth sampling moment and unconditional second moment
$\Omega(1/q)$. For the latter, pair totals
$q+v$ with $\sqrt q\le v\le2\sqrt q$ have aggregate probability
bounded below. Conditional on such a total the first count is within
$\sqrt q/10$ of its midpoint or between $\sqrt q$ and $2\sqrt q$
away, each with probability bounded below. Indeed the two masses
$\binom{2q}{q+v}\binom{m-2q}{e-q-v}/\binom me$ and
$\binom qi\binom q{q+v-i}/\binom{2q}{q+v}$ are each of order
$q^{-1/2}$ on the respective windows by central binomial estimates
(the central coefficient is of order $2^n/\sqrt n$ by Wallis,
and shifting by $O(\sqrt n)$ changes it by bounded factors by the
successive ratios). The increment expansion gives
$f_q(q/2+u)=4u^3/(3q^2)+O(1/q)$ for $|u|\le3\sqrt q$, so the
pair sums separate by order $q^{-1/2}$.

The total change has second moment $\Omega(d/q)$ and fourth moment
$O((d/q)^2)$ by expansion and Cauchy–Schwarz. Applying Cauchy–Schwarz
above half its mean square shows that the absolute change reaches
order $\sqrt{d/q}$ with probability bounded below. Both copies have
the same law. Complementing and deleting $c$ random entries reverses
the statistic up to $O_c(\log q)$, giving the positive tail too.
This leaves nonuniform targets and codes open for arbitrary phases.

## Checks, comparisons and next tests

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.SurplusMemory
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/physics/SurplusMemory.lean
~~~

The [script](../../scripts/physics/SurplusMemory.lean) checks the public
declarations and axioms and instantiates the spin statements at
$(8,8)$ and radius 128. For three names modulo 16 the maximum
relative completion-count deviation over compatible residues is at
most 814 parts per million at length 513 and one part per million
at 1025 by integer recurrence. For odd counts on three names at
seven slots the 35 cuts yield 386,610 ordered pairs with matching
erased words. Among them 233,940 have different survivor counts and
210,420 have different surviving sets. All have identical residues.
For nine slots each of 126 cuts gives 1,080 full-support pairs with
sum of squared survivor multiplicities 12,960. The positional check
uses four triples, a leftover, three marker occurrences and six losses.
All 60,432 cut and survivor choices match direct extension counts,
including 42 and 36 zeros with zero and one surviving markers
respectively. These finite checks do not certify asymptotic estimates.
The concentration, decoder, channel reduction, asymptotics and
arbitrary-phase arguments are written proofs.

Compare [Grassl, Huber and Winter](https://arxiv.org/abs/2010.07902)
on robust Singleton bounds, [Dupuis et al.](https://arxiv.org/abs/1012.6044)
on decoupling and [Bény and Oreshkov](https://arxiv.org/abs/0907.5391)
on optimization through the environment. [Kong and Liu](https://arxiv.org/abs/2112.01498)
study random codes with nontrivial logical symmetry. Here the logical
action is trivial, and label permutations act on names in every slot.
For a sharper finite-phase bound, test whether missing-name coherence
can be recovered without the full-support projection when
$d\gg m/\log m$. For unrestricted phases test nonuniform erased
targets against **all** cuts. For regional readout compare a supplied
set of names with a coherent implementation of the same measurement.
