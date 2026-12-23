# Exact collective memory at a finite fault budget

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The physical system has $m\ge1$ distinguishable counting-measure site
registers on the closed two-disk union at positive radius. An unknown common disk word
acts by its site permutation or its monomial lift on the first
moving-frame line. Allow at most $s$ flagged erasures and up to $t$
other faulty slots with no location flag. Faults may occur at different
times during the motion. One code works for all admissible errors.
The decoder receives the erasure flag and no word flag. Exact recovery
includes a logical reference and permits square-summable columns.
[Spin action](../../TDCSG/Walls/SpinKLBasic.lean) ·
[Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034)

**Conditional leading rate.** With $e=s+2t$ and under the finite
interpolation hypothesis below, the optimal exact dimension obeys
$$
 2^{-4m-e}m^{m-2e}\le K\le m^{m-2e}\quad(2e<m),\qquad
 K=1\quad(2e\ge m).
$$
Thus $\log_2 K=(m-2e)_+\log_2m+O(m)$ uniformly in the budgets.
The lower bound uses actual disk words and freely selected distinct
orbits. The upper bound assumes the indicated finite interpolation
property. The proposed simultaneous signed matching theorem would imply it in the region of infinite site orbits. This is a
claim about exact recovery at positive relative fault budgets.

## Finite interpolation and exact sectors

For any finite probe $F$, subset $S\subseteq F$ and sign assignment
$\epsilon:S\to\{1,-1\}$, require one relative word fixing $S$
with those phases and sending every point of $F\setminus S$ outside
$F$. In the permutation model use only the constant-one sign.
Full signed matching yields this finite test by choosing fresh
targets in the corresponding infinite site orbits and prescribing
compatible output frames. This deduction uses simultaneous signed matching as a hypothesis, including its scope at the rims.

On basis strings in $F$, the chosen word agrees entrywise with the
diagonal supported on strings in $S$ whose value is
$\prod_{x\in S}\epsilon_x^{n_x}$, where $n_x$ is site multiplicity.
Direct the finite probes by inclusion, fix $S$ and $\epsilon$, and
approximate arbitrary vectors by finite basis sums. All the words
have norm one, so the diagonals are weak operator limits even in
a nonseparable space. For a fixed finite code its combined countable
basis support provides a probe sequence. To require *exact* support
$S$, sum over $Q\subseteq S$ the supported-in-$Q$ diagonals with
restricted signs and coefficients $(-1)^{|S\setminus Q|}$. The sign
product is constant across eligible $Q$ and the alternating sum
is one exactly at support $S$. Fourier averaging the sign assignments
then resolves the parity at each occupied site. Positive even
multiplicity and zero are different events.

## Projecting a general code

For a fixed set $I$ of size at most $e$, take up to $s$ slots as the
common erasure flag. Split the rest between the two unknown physical
error supports, each using at most $t$. The erased Kraus products
include every erased matrix unit. On a coordinate faulty on only
one side, compensate the other side's motion. All site matrix units
are in the linear span of local unitaries, since a site projection
is half the difference between identity and its reflection, and
multiplying by a site swap gives a matrix unit. Thus the relative
span includes any matrix unit on $I$ tensored with any common word
on the complement. The comparison is always for the same erasure
flag. Conversely, for interleaved faults the relative operator on
the complement of the union of the two faulty sets and the flag
is still a single common word. Joint faults on the affected set
are allowed.

The exact sector projections compress to scalars by the
Knill–Laflamme criterion and weak convergence. Some scalar is
positive since the sectors partition the basis. Project the
columns to this sector and divide by their common projected norm.
For each erased pair of lists $a,b$ and full sector projector $P$,
$$
 P(|a\rangle\langle b|\otimes 1)P
 = |a\rangle\langle b|\otimes P_{ab}.
$$
The survivor filter $P_{ab}$ keeps strings for which **both**
reinsertions lie in $P$. Inserting a list adds multiplicities,
so this condition depends only on the exact survivor support and
parity. Every accepted survivor support is contained in the finite
original support, even when the last instance of a letter is
lost. Hence $P_{ab}$ is a *finite* sum of survivor sector projections.
The projected code still corrects any flagged erasure of up to
$e$ slots, now on at most $m$ letters.

Take two disjoint erasable sets $A,B$ and remainder $C$. The row
Gram across $RA\mid BC$ for the code with an entangled reference
$R$ has one diagonal copy of the erased $A$ marginal per logical
index. If that marginal has rank $d_A$, the coefficient matrix
has rank $K d_A$. Each $C$-slice of a row regarded as a function
of $B,C$ belongs to the span of site-$B$ coefficient vectors, of
dimension $d_B$. The slices together determine the row, so
$K d_A\le d_B\dim C$. Interchange $A$ and $B$ to get the other
inequality and cancel the two positive ranks. Thus $K\le\dim C$.
For $2e<m$, take $|A|=|B|=e$. Otherwise split all slots between
two erasable sets and take $C$ empty.
[Singleton bounds by entropies](https://arxiv.org/abs/2010.07902)

For mixed exact encoding, refine the encoder into Kraus branches.
Each branch followed by an admissible error and recovery contributes
a positive Choi matrix to the rank-one logical identity channel.
Its contribution is therefore proportional to that identity.
Trace preservation after encoding forces the scalar to be the same
branch probability for every input and every admissible error.
Normalize a nonzero encoding branch to an isometry. This argument
uses exact recovery.

The earlier no-loss and one-loss sector bounds also follow. At
$k$ occupied sites the unsigned sector size is
$m!\left[z^m\right] (e^z-1)^k$. For $o$ odd and $p$ even positive counts the
signed size is $m!\left[z^m\right] (\sinh z)^o(\cosh z-1)^p$. Each even site
can be replaced by two odd ones with a coefficientwise gain of at
least two, by $\sinh^2 z=2(\cosh z-1)+(\cosh z-1)^2$.
For one loss every site in the full support must have positive
projected mass at some coordinate. The rank of its erased branch
bounds $K$ by the cardinality of that slice. By symmetry in the
slots, sum these inequalities over all $k$ site values at one
coordinate to obtain $K\le |\mathrm{sector}|/k$. Replacing an even
site increases $k$ by at most a factor two, so the all-odd sector
bounds include this quotient. Attainability at intermediate
multiplicity profiles remains open.

## Distinct orbits, the absent letter, and balanced features

Site orbits are countable and the disk union is uncountable.
Each unrestricted affine branch of a word with nonidentity slope
has at most one fixed point. Avoid the countable union of those
fixed points when selecting representatives from distinct orbits.
Every signed return there has phase $+1$ or $-1$. A surviving
label identifies the original label by orbit. In either no-loss
model every label is used. Testing a relative word then gives
zero if any site moves, or a common coefficient across the whole
sector (in the signed case use the fixed parity).

For one flagged loss in the all-odd model, the survivor list
determines the missing label by parity. Relative entries between
two allowed rows can therefore be nonzero only for the same row
and the same lost letter. Each diagonal test splits into two
constant values depending on whether that letter disappears.
Indeed the other labels remain with odd multiplicity, while the
lost label has even multiplicity if present. Consequently scalar
compression of the **(lost letter, disappears or remains)**
histogram projectors suffices for arbitrary complex columns. It
is necessary if for each letter $a$ one word moves $a$ while
fixing the other chosen letters. The relative test for
$|a\rangle\langle a|$ then selects the disappears event with a
nonzero phase. The identity tests the sum. Subtraction gives the
remaining event.

The cyclic sums of $00012$ and $01112$ both give a uniform first
letter. Conditional on losing zero there, only the second
column loses zero from its surviving alphabet. The separating
word gives diagonal coefficients zero and a phase times $1/3$.
For unrestricted unsigned surjections, different erased letters
can even give the same survivor string, so the off-diagonal
matrix units add further conditions.

For $e$ affected slots, greedily remove Hamming balls of radius
$e$ from the chosen full sector. At least $N/V$ rows remain, where
$N$ is the sector size and $V=\sum_{j\le e}\binom mj(k-1)^j$.
Every two remaining rows differ at an unaffected slot for each
allowed set of faults. For each potential affected subset record
its letters and which of those letters occur nowhere else.
The indicator features for these events, with the empty event
as a constant coordinate, number at most
$D=\sum_{j\le e}\binom mj k^j2^j$. On the separated rows each
relative error is diagonal, and its coefficient is determined by
such an event. It gives the needed returns and their phases on
other slots, as well as the local operator's matrix entry.

Affine Tverberg partitions $b$ retained rows into
$\lceil b/D\rceil$ disjoint weighted classes with a common feature
average. To see the bound, choose $D(q-1)+1$ rows and tensor
each feature vector with the $q$ vertices of a centered simplex.
Each resulting list contains zero in its convex hull. Choose
one tensor per list minimizing distance of the selected convex
hull from zero. A nonzero nearest point lies on a supporting face
and uses at most $D(q-1)$ selected points by elimination of affine
dependencies. In an unused list a tensor has nonpositive inner
product with that nearest point. Swapping that list's selection
permits a strictly shorter segment to zero, a contradiction.
The simplex relation equates all weighted feature sums, and the
constant coordinate gives each group total weight $1/q$.
Normalize within each group and use square roots of the weights
as amplitudes. Disjointness kills logical cross entries and
balance makes the diagonal logical entries equal.
[Knill, Laflamme and Viola](https://arxiv.org/abs/quant-ph/9908066) ·
[Bárány's account of Sarkaria's proof](https://ftp.gwdg.de/pub/misc/EMIS/journals/PMB/071/10.html)

With $k=m$, use all $m!$ bijections. Then $V\le2^m m^e$ and
$D\le2^{m+e}m^e$, and
$m^m\le (m+1)\cdots(2m)=m!\binom{2m}m\le2^{2m}m!$.
Thus $K\ge m!/(VD)$ gives the uniform bound. In this bijection
sector the absence bits are determined by the erased list, so
a smaller feature count actually drops the extra factor $2^e$.

## Exact ordered-slot memory on one orbit

Choose $k$ distinct sites in a single physical orbit. For each
partition of the ordered slots into $k$ blocks of size $q\ge2$,
make one column by uniformly superposing the $k!$ bijections
of sites to blocks. Distinct partitions remain distinct after
deleting one position because the missing slot belongs to the
unique size-$q-1$ block. A common bijection preserves equality
of survivor sites. Thus logical cross Gram entries vanish.

Within one partition every label survives, so collisions require
the relative word to permute the chosen alphabet. For a lost
pair $(a,b)$ the permutation must send the source value $b$
to $a$. If it does, there are exactly $(k-1)!$ compatible
assignments and the phase contribution uses exponent $q$ for
each source label except $b$, which has exponent $q-1$. This
number and phase are partition independent. Hence all
$m!/(q!^k k!)$ columns recover exactly for arbitrary common
monomial motion and any one flagged loss, including arbitrary
unit phases. Three pairs in six slots give 15 logical dimensions.
The two-site specialization agrees with the balanced-complement
construction. [Collective phase](walls-collective-phase.md)

For several losses, a fixed survivor partition has at most $k^j$
extensions when $j$ slots are deleted. Number the remaining blocks
by first surviving position and the vanished blocks by first erased
position. The erased block labels then determine the partition.
Greedy deletion separates all restrictions using the factor
$\sum_{j\le e}\binom mj k^j$. For diagonal tests, an erased equality
partition identifies all touched blocks. A touched block disappears
exactly when its erased class has size $q$. Each erased list must
respect that equality partition. The relative word must map the
prescribed source to target labels on touched **surviving** blocks,
and map the set of untouched source labels onto the untouched target
labels. The labels of vanished blocks are prescribed independently
on the two sides. The surviving parts put no further condition on
those labels. If the tests pass and there are $h$ touched blocks,
there are $(k-h)!$ assignments. The survivor phase of each source
label has exponent $q$ minus its erased count. These coefficients
depend only on the erased equality partition and the two erased
lists. The equality partition is therefore a sufficient feature.
There are at most $k^j$ such features per subset of size $j$.

For $m'=kq\le m$ use the remaining slots as fixed padding. The two
cardinality bounds each cost at most $2^{m'}k^e$ when $e\le m'$.
Tverberg gives dimension at least
$$
 \frac{m'!}{q!^k k!\,4^{m'} k^{2e}}.
$$
This corrects known erasures and interleaved faults with budget
$s+2t\le e$, even when entire blocks disappear. On a chosen infinite
orbit, take $q$ of order $\log m$ to obtain
$$
 \log_2 K\ \ge\ (m-2e)_+(\log_2m-\log_2\log_2m)-O(m)
$$
uniformly for $m\ge2$, using the trivial dimension one if the counting
bound is weaker. Indeed $\log_2(m'!/q!^k k!)\ge m'\log_2 k-O(m)$
for this choice, since $k\log_2 k=O(m)$ and the omitted remainder
costs $O((\log m)^2)$. The [weighted two-cut argument](physics-weighted-orbit.md)
gives the matching upper bound through additive $O(m)$ logical bits
under simultaneous matching, uniformly in the loss budget. It also
covers the dependence on the number of available infinite orbits.

In the no-loss case there is a sharper one-orbit converse under
simultaneous signed matching. For each site $x$ in the selected orbit choose an unrestricted
frame taking a common reference site to $x$ and let its induced
phase be $\eta_x$. Such a frame is obtained by recording the
actual branches along an orbit word. For a prescribed map $x\mapsto y$,
the ratio of the two frames is compatible and has phase
$\eta_y\overline{\eta_x}$. Thus choosing basis vector
$\eta_x|x\rangle$ makes the matched word act as the pure site
permutation on the selected basis. In a projected sector with parity
counts $(o,p)$, use the group $H=\mathfrak S_o\times\mathfrak S_p$,
or $H=\mathfrak S_k$ without signs. Its action on the sector
basis is free because every site is used. The sector is consequently
a sum of $|\mathrm{sector}|/|H|$ regular representations.
The KL equations for these permutations survive sector projection:
the selected group preserves the sector, and multiplying the
weak-limit filter by such a word stays in the weak group span.
Choose an irreducible component with positive compressed weight.
On an irreducible of dimension $d_\lambda$ the group algebra
contains a rank-one diagonal matrix unit, repeated
$d_\lambda|\mathrm{sector}|/|H|$ times. At least one such unit has
positive scalar compression and hence rank at least $K$.
Using $d_\lambda\le\sqrt{|H|}$ and $o!p!\ge k!/2^k$ gives
$K\le k^m 2^{k/2}/\sqrt{k!}$. Optimizing over $k$ gives
$\log_2 K\le m\log_2 m-m\log_2\log_2m+O(m)$. For
$k>m/\log_2m$, put $u=k\log_2m/m$. After subtracting the stated
leading terms, the upper bound is at most
$m(\log_2u-u/4)+O(m)$, bounded above by $O(m)$.
The lower bound from partitions is therefore sharp to $O(m)$ at
zero loss on one orbit. The second-order term with growing
fault budget remains open.

## A fivefold photograph and known spatial loss

A translated occupation row stores a bit at each visible offset.
Here one known lost disk deletes offset qubits, not ordered
point registers. All source sites of one actual photograph come
from the same seed orbit. For any prescribed family of lost
regions, rows with one common occupation pattern on their union
and distinct retained words give an exact code. The lost state
is constant and coherent inversion of the retained row labels
preserves every off-diagonal input. The same code handles local
dephasing supported on that union and repeated flagged loss with
fixed occupation addresses. Matching the separate marginal
histograms would not match their joint loss outcomes.

The experiment uses radius three in $q=x/(1-\zeta)$ coordinates
and hardware radius five at the singular scale
$\lambda=2(2+\tau)/\sqrt5$. It compares the window missing two
vertices with the closed window a letter later. It enumerates
class-preserving candidates in the exact cyclotomic basis, tests
the four-bit contact witness, and checks the two reflected full
disks of radius $\tau$. For $q=u+\zeta v$ in the crop of
radius $L$ and its star inside the decagon, the bounds
$|u|,|v|\le2L$ and $|u'|,|v'|\le6$ follow from the two
imaginary-part formulas. For $u=a+b\varphi$ these imply
$|b|\le L+3$ and $|a|\le L+9$, as for $v$.
A supporting inequality for a decagon side is
$|2\operatorname{Re}(z(1-\zeta^3))|\le4+2\varphi$.
Rotating this test gives all sides. Transfer to a sufficiently late
finite photograph uses the written exact budget schedule, without
replaying a specific finite-depth word.
[Exact depth schedule](walls-zoom-boundary.md#scheduling-with-the-exact-budget) ·
[Lean experiment](../../scripts/physics/CollectiveMemory.lean)

The two crops have 45 and 47 rows. The origin's four-bit pattern
changes from $0111$ to $1111$, and its indicated fiber is a singleton
in both crops. For the two reflected disks together, 34 hardware
offsets are lost. The rows with cyclotomic tuples $(1,2,2,2)$ and
$(1,2,0,0)$ have the same joint pattern with four occupied bits
and differing retained words in both crops. They give an exact
qubit for this prescribed pair of regions. Independent integer
arithmetic reproduced the row counts, contact fibers, rank and
joint code. The script also tests all signed relative permutations,
six erasures and erased matrix units for the 15 three-pair
columns. A separate symbolic check groups their Gram terms by
phase exponents and tests arbitrary unit phases. A kernel example
checks that two erased blocks can exchange their labels under the
identity relative word when both blocks disappear.

Separately, introducing previously unseen occupied offsets tests for
a triangular rank certificate of the row indicators. Full rank of the
single-bit indicators forbids a nontrivial common exact code over all
locations. In this experiment all 45 and 47 single-bit rows acquire distinct
triangular pivots, respectively. Thus even an arbitrary exact
encoder on this source cannot protect a qubit against loss of any
single offset when only the decoder knows its location. For the tested
contact disk the singleton branch further gives an entanglement
infidelity contribution of at least its encoded mass times $1-1/K$. The grouped histogram decoder and
rank converse use the retained row map and its erased-pattern
fibers. The approximate errors studied there are physically
different from the exact collective rate.
[Decoder](../../TDCSG/Physics/ZoomDecoder.lean) ·
[Optimality](../../TDCSG/Physics/ZoomDecoderOptimal.lean) ·
[Rank converse](../../TDCSG/Physics/ZoomDecoderConverse.lean)

The depth schedule supplies a word of length at most $N_T$ from
the seed to each photographed site. Concatenating a previous
inverse and the next forward word visits a prescribed list with
at most $2N_T$ letters between visits. A depth-first traversal
of the chosen word-prefix tree costs at most twice the number of
prefix edges and reverses each accumulated phase on the return.
This gives a visiting trajectory. Coherently writing occupation
or amplitudes still requires controls with all path and timing
records uncomputed.

## Formal coverage and remaining tests

Lean checks the finite interpolation matrix entries, profile
composition under insertion, projection of every erased matrix
unit, the two-cut Singleton inequality, odd-count uniqueness of
one erased label, the balanced feature certificate, and the
factorial/Hamming estimates. The Hilbert-space weak limit,
Tverberg partition existence, one-orbit partition construction
and photograph transfer are written arguments. The signed
simultaneous matching assertion is a hypothesis of the converse.
[Sector](../../TDCSG/Physics/CollectiveMemorySector.lean) ·
[Singleton](../../TDCSG/Physics/CollectiveMemorySingleton.lean) ·
[Loss](../../TDCSG/Physics/CollectiveMemoryLoss.lean) ·
[Rate](../../TDCSG/Physics/CollectiveMemoryRate.lean)

The next tests are the exact signed one-loss optimum for mixed
singleton profiles, finite matching certificates with rim probes,
and joint spatial patterns at other singular budgets. The two-cut
converse through the second term uses the separate
[weighted inequality](physics-weighted-orbit.md) and assumes joint
finite matching. Repeated spatial losses
require testing the union with its exact contacts. Preparation
needs a visiting word and coherent uncomputation cost for the
same finite rows used for recovery.
