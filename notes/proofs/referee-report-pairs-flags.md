# Independent review of fivefold photographs and readable recovery flags

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The finite photographic tests and the exact ancilla budget criteria pass
review. The photograph is the set of distinct endpoints of every signed
word through a specified depth. A readable flag is a measured partition
of one finite decoder ancilla after erasure. In each model the conclusion
depends on what the observer retains.
[Photograph proof](walls-golden-pair.md) · [Flag budget proof](physics-flag-budget.md)

## Full fivefold photographs

1. The translation module is $M=2E\mathbb Z[\zeta]$ with
   $E=\zeta-\zeta^2$. Weight modulo five is well defined on a
   physical lattice point because the label kernel is the line
   of constant labels. The norm product follows from the positive
   integer product of the two conjugate squared norms. At a moving
   seed, the star operation is applied only to the affine constant
   after deleting inactive letters. The resulting affine form has
   one of five slopes, with the same cost bound even on the rims.
   For the inner witnesses the strict word theorem at $r-\rho$
   supplies an actual word at zero. Its slope is the one specified
   by the disjoint affine classes. Replaying it at $z$ changes
   each test by at most $|z|$, including at intermediate steps.
   The auxiliary one-sided vertex rounds in the physical plane,
   keeping bounded internal norm without any algebraic hypothesis
   on the seed. The scale index is chosen before $z$.
   [Arithmetic](../../TDCSG/Walls/GoldenPairBasic.lean) ·
   [Moving witnesses](../../TDCSG/Walls/GoldenPairOrbit.lean)
2. The lower comparison scale follows by packing six matched
   sites into five affine classes. The probes are inside the
   normalized crop and force two distinct matches in one class
   closer than $1/(2B)$. At larger scales, the common-window
   hypothesis gives every difference from one reference vertex
   star norm at most four and fixes a common missing residue.
   This remains valid when the common window depends on the
   chosen pair. The two length-five progressions force their
   step residues to vanish. If a witness coincides with another,
   its membership and error bound still apply. Matching the
   opposite vertex of one incident edge then produces a residual
   with norm at most $38\eta$ and star norm at most $21B$.
   A nonzero residual would give
   $1/(1000B)\le s\le798B\eta$, which fails at the stated
   $\eta=10^{-6}/B^2$. The edge itself has nonzero residue.
   The upper scale bound of five uses the sites at zero and one.
   This covers every nonzero comparison scale and all translations.
   Conjugation preserves the projection rule, layer weights and
   real tie directions, giving the reflected similarities.
   [Nine-site test](../../TDCSG/Walls/GoldenPair.lean)
3. Multiplication by the chord scale turns radius ten into at most
   $20B/N$ and the normalized error into at least
   $2/(10^6B^2N)$. The written extension to $\rho<r-R$ uses finitely
   many module translations fixed before choosing the seed. Both
   translations in each word comparison are valid because the
   original and translated endpoints remain in their larger test
   ball. If $L$ bounds the translation word lengths, the outer
   budget is $n+4L$ for $n=N-2L$. For $n\ge\max(1,4L)$ its affine
   constant still yields the stated bound $B'=8A+12$. A radius
   eleven restriction retains the required forward sites and
   all possible reverse partners for the radius ten test. The
   analogous comparison for an arbitrary seed reaching the core
   takes its crop around the reached point, using the reverse path
   for the outer depth estimate.
   [Physical crops and change of observer](walls-golden-pair.md#larger-seed-region-and-a-change-of-observer)
4. The contraction by $\tau^3$ preserves the diagonal class. In the
   binary cyclotomic ring both its golden enlargements reduce to one
   root. Any difference of two orbit points reduces to zero or a
   pair of roots, even at a closed contact. A depth-$N$ proposed
   enlargement has residual star norm at most $5N$. At the stated
   tolerance a reverse match would have physical residual at most
   $16/(100N)$, strictly less than $1/(5N)$. The four-window
   correction preserves the layer and moves the inflated internal
   point into the disk of radius $3/4$ inside every layer. One
   translation works for nearby shifts including either one-sided
   rule. The translation error of nine in unit tile coordinates
   controls the physical crop via $s\le4|q-p|$ for distinct
   matched vertices. A coincident comparison pair is allowed in
   the proof. The $87\eta$ allowance fits inside $2|b|$ by
   $2N|b|\ge1$. The guide's choice of contracted diagonal at each
   large depth uses the strict word bound again, so its modulus
   stays bounded above and below by fixed multiples of $1/N$
   at fixed $r>R$.
   [Forbidden displacement](../../TDCSG/Walls/GoldenPairZero.lean) ·
   [Inflation and its crop bound](../../TDCSG/Walls/GoldenPairInflation.lean)
5. The written frequency proof counts the intersection of two
   windows, with multiplicity five, two or zero as the displacement
   acts on the five residues. The covolume is the one for $M$.
   Fixed-width physical rims and arbitrary internal boundary choices
   have zero density under the stated zoom hypotheses. Pair tracking
   under Penrose inflation gives the factor $\varphi^{-8}$ in
   the frequency inequality. For the unfiltered zoom an allowed
   displacement of positive frequency can have a forbidden
   inflation, so equality of vector autocorrelations is excluded
   at every similarity. On the dual lattice the binary character
   is transferred from $EO/M$ to $O/2O$ before evaluating root
   residues. The offset $-1$ supplies an overall sign. The squared
   finite factors are $25,9,1$, with actual amplitudes also involving
   a window integral.
   [Infinite zoom and its hypotheses](walls-golden-pair.md#pair-frequencies-in-an-infinite-zoom)

The finite Lean estimates apply to the stated window and tiling
hypotheses. The written similarities include reflection, the physical
coordinate conversion and the extended seed region. The vector pair
calculation uses an infinite zoom at a left-continuity radius with the
class-preserving phase. The diffraction spectrum and arbitrary
singular tiling rules remain outside the verified claims. A filtered
orbit can still carry a prescribed Penrose patch. Applying the result
to Hearn's image would require its seed, word sampling and crop
parameters. [Motivating interior observation](../physics.md#1-three-different-senses-of-quasicrystalline-order) ·
[Construction of selected patches](physics-single-seed.md)

## Exact recovery with a finite flag

1. With the coefficient Gram convention, the record matrix is the
   transpose of the erased marginal. Trace, positivity and rank are
   unchanged by this convention. On success the environment includes
   the erased record and all success-sector ancilla coordinates.
   Diagonal matrix-unit tests force wrong-output amplitudes to be
   zero. The pair tests for both correct outputs force their squared
   difference to vanish. A single shared Gram factor follows, with
   branch probability its squared Hilbert–Schmidt norm. The entry
   equality also holds on all pairs of untouched reference indices.
   Normalizing the input letters gives trace one for each record;
   the algebraic criteria also apply without that normalization.
   [Success channel](../../TDCSG/Physics/FlagBudgetReadout.lean)
2. Positivity and the two rank bounds follow from the two coefficient
   Gram matrices. The failure output has $Kf$ rows, so the residual
   ranks add before fitting the available dimension. For sufficiency,
   factor each positive Gram matrix in the indicated row dimension.
   The resulting stacked amplitudes have exactly the input Gram
   matrix. Equal Gram matrices identify the coefficient spans
   isometrically, and the full input dimension inequality extends
   this to an isometry on every input. Minimizing first over success
   rows gives the stated total budget formula. With retained labels
   on the occupied span, failure Gram factors are block diagonal
   and each residual rank must fit on its own. Keeping the labels
   on every input direction further requires each block width to fit
   separately.
   [Budget and label criteria](../../TDCSG/Physics/FlagBudget.lean)
3. For the spike records at the minimal budget, the visible and
   decoder output dimensions are both $d^2$. The shared success
   factor has rows satisfying $C\rho_i^{-1}C^*=I_s$ for all
   $i$. Comparing two records gives independence of the products
   $C_{ai}\overline{C_{bi}}$ from $i$. Positivity of the diagonal
   products rules out two different success rows, since their
   product must vanish in each coordinate. The constant row attains
   the reported trace, with a rank-$d-1$ residual per letter.
   Its success Gram matrix has every entry nonzero. At budget
   $d+1$, $cI$ has rank $d$ and leaves one residual direction
   per letter. Every feasible success diagonal is bounded by $c$
   because some letter is unboosted there. At equality a zero
   residual diagonal forces a zero row and column, giving the
   written uniqueness claim. The written pure-record application
   follows from the intersection of distinct one-dimensional
   supports.
   [Spike optima](../../TDCSG/Physics/FlagBudgetSharp.lean)

## Independent examples

At radius one, two inverse left turns take zero to
$b_0=\zeta^2-1$. Both pre-letter distances from the left center
are exactly one. These are physical closed turns on the rim.
The full depth-two image consists of zero and the eight endpoints
$\pm(\zeta^i-1)$ for $1\le i\le 4$. Comparing these in the
cyclotomic ring verifies both forbidden enlargements. A fresh
`TDCSG.Walls` client constructed the actual two-letter witness
and applied `pair_test` with error $1/200$ to every closed
four-window shift and both one-sided parities. It also combined
`moving_exclusion` with the one-sided tiling and common-window
theorems for arbitrary seeds in the quantified small ball.
Independent binary arithmetic checked the first 20 contracted
diagonals, all 25 ordered class pairs and all 16 binary characters.

A fresh `TDCSG.Physics` client gave the exact success probabilities
$3/8$ and $1/2$ for two normalized spikes with $c=1/4,t=3/4$.
It checked `achievable_successEntry_iff` and the reference identity
for a logical off-diagonal entry with distinct reference indices.
An independent exact calculation used the success record amplitude
$(1/2,i/2)$ for both letters. It checked all 16 matrix-unit
entries and all entries on a phase-decorated two-letter maximally
entangled test state. Changing the sign of one letter's success
amplitude keeps both success rates at $1/2$ and flips the
off-diagonal entries.

With $s=0$, three orthogonal equally weighted record coordinates
for one letter and a pure record for the other give failure ranks
three and one. With two failure ancilla dimensions the four
failure rows suffice in aggregate. Label retention would require
three rows on the first output letter alone. In the other
direction, take two identical one-dimensional records with
visible blocks of widths three and one. With $s=f=1$, both
occupied directions can map into their own success rows. The two
unused directions of the first block can occupy the two failure
rows. Full-input label retention fails because the first visible
block has width three and its designated output has width two.

## Build, imports and kernel replay

The central imports expose the reviewed results through
`TDCSG.Walls`, `TDCSG.Physics` and `TDCSG`. On Lean 4.36.0 the
aggregate build completed 10,362 jobs, with the existing 20
unused-tactic warnings in the eightfold and twelvefold
critical-radius files. I also re-elaborated all eight source modules.
Fresh clients used the two public subsystem imports. `lake test`
passed all 4,654 orbit-engine checks and all 16 animation checks,
with zero engine errors and zero labels closer than three pixels.

I enumerated 59 nonprivate, noninternal theorem roots assigned
to the eight new modules in the environment imported by
`TDCSG`, including generated equation theorems. All 59
appeared in both `#print axioms` and the Lean export 3.1.0 stream.
The 289,111,121-byte stream contained 31,320 theorems and 9,079
definitions. `leanchecker --from-export` accepted it in the empty
default kernel. The axiom audit and the export give only
`propext`, `Classical.choice` and `Quot.sound`.
To reproduce the selection, use module names starting with
`TDCSG.Walls.GoldenPair` or `TDCSG.Physics.FlagBudget` in
the replay procedure and compare every root against the printed
axioms and theorem records.
[Replay procedure](referee-report-physics-kernel.md#reproducing-the-replay)

The finite crop estimates leave room to ask how many comparisons
survive when some observed endpoints are missing. The budget
criteria also distinguish exact heralding from a detector whose
flag is readable but whose conditional output is only approximately
correct.
