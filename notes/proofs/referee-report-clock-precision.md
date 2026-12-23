# Independent review of tap span and rim record length

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The tap and rim declarations pass independent downstream checks. The
written proof of the all-length open bound gives
\(M_N=\Theta(d^N/N)\) at both calibrated resolutions. The closed
bounds give \(C_N=\Theta(d^N/N^2)\). Here \(N\) counts intact
observations and \(d\) is the link count, seven or nine. The all-length
open lower estimate remains a written result. Lean gives the open
totient bound and its prime specialization, and checks the estimates
used for the matching closed orders.
[Open proof](rim-shift.md), [closed upper](rim-shift-upper.md),
[closed lower](rim-centered.md).

## Reproduction

The review started from the Lean types and proofs and the fresh script
imports only `TDCSG`. The build and all six scripts passed. The build
replayed pre-existing unused-tactic warnings in
`TDCSG/CriticalRadius/Eight.lean` and `Twelve.lean`. The strict scripts
passed with warnings treated as errors. All nine fresh declarations
print only `propext`, `Classical.choice`, and `Quot.sound`. Across
the five existing scripts, all 64 printed declarations use subsets
of those axioms. [Independent checks](../../scripts/reviews/ClockReview.lean).

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for file in ClockReview TapDomino RimShift RimShiftUpper RimCentered RimCenteredLanguage; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$file.lean" || exit 1
done
```

## Mechanical taps

`TapDomino.read_at_cut` covers floor ties by taking the last cut at
or before the phase. `cuts_injective` and `span_ge` force span
\(2m-2\) for \(2m\) distinct rows at any real slope.
`residues_injective` gives disjoint tap-successor pairs. At \(q=2m\)
or \(2m+1\), `canonical` makes the tap progression even after a
common residue shift and column permutation. In `span_iff`, the shift
is absorbed by the freely chosen phases. A fixed mask is allowed and
the same table is preserved. [Tap proof](tap-domino.md).

`full_even_iff` and `full_iff_divisibility` classify whether some
maximal language exists for reduced \(0<p<q\). The fixed
twice-through table has the stronger `twice_iff` criterion at
\(q=2m+1\). It needs a central numerator and a mask that is a row.
`ClockReview.width_one_even` checks the even endpoint exception,
`noncentral_odd` compares the two tests at \(4/11\), and
`central_forbidden_mask` rules out the width-three mask \(010\) at
\(3/7\). `canonical_submaximal` uses the alternate taps
\(0,1,3,5,7,10,12,15\) at \(3/17\). Their grid supplies 15 readings
to the real-phase language, while the even taps give 14 and maximality
at 16 is excluded. The least span for prescribed increasing phases
with a fixed seam and the general maximum below \(2m\) remain open
in the reviewed work. [Tap checks](../../scripts/reviews/ClockReview.lean).

Kamae and Zamboni's maximal pattern complexity maximizes over tap
patterns on the translates of a fixed infinite word. The tap criterion
uses an independent real phase for every row at a prescribed slope.
[Kamae and Zamboni, original article](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/sequence-entropy-and-the-maximal-pattern-complexity-of-infinite-words/A5C670E61A2427693183C271CD22341D).

## Open windows and the written lower bound

`RimShift.clash_iff` identifies the physical distance test with a
common survivor up to rotation in the same direction. The two losses
are independent and may be at either end. `all_records` and
`realize` supply every legal linear word and carry a symbolic code to
the physical layer. The open lower bound starts from a length
\(N-6\) payload. The guarded exchange controls clashes by
\(P=N+1\), with zero counted among the nonunits for the word itself.
`Bounds.prime` applies when \(P\) is prime.
`ClockReview.open_prime_example` checks at least 32 points with
\(N=10\), \(h=1/10000\), \(\epsilon=3/40000\), \(n=1\).
The separate `zero_difference_exchange` checks a length-11 pair
over an ordered three-letter alphabet with the same integer rise
weight and a forbidden closing edge. The existing `RimShiftChecks.physical`
replays the physical length-13 example, and `equal_weight` covers
every numbering of its alphabet. [Open proof](rim-shift.md),
[physical replay](../../scripts/smoothing/RimShift.lean).

1. Fix equal symbol residues and put \(D=|T(x)-T(y)|\). For a
   common linear survivor, inserting the removed signature bit
   increases its weight by at most \(N-1\). Equality \(D=0\)
   would contradict `checksum_unique` applied to the unpadded
   words. Thus \(1\le D<N\) and these pairs get different colours.
   For a rival cut, equality of the floored remainders requires
   \(|D-jH|<1\). With \(D>0\), \(j=0\) is impossible because
   \(D\) is integral. A viable \(j\ge1\) forces \(D\ge2N\).
   Each \(j\) hits at most \(1+2N/j\) points in the grid of
   \(2N^2+1\) moduli. Summing over the stated range of \(j\) gives
   \(O(N)\) hits, using \(D\le N(N-1)/2\). Each loss position
   determines at most one rival by `cuts` and the symbol residue.
   Summing match probabilities therefore gives \(O(|G|)\) edges
   from nonzero differences, where \(G\) is the guarded family.

2. Conditioning a uniformly chosen legal word on its six-edge block
   boundaries and remainder makes the interiors independent and
   uniform on their compatible choices. The two paths with middle
   triples \(ccc\) and \(cec\) differ by one rise with either
   ordering of the distinct letters. They can be sampled as a
   fixed-probability fair pair because there are at most \(q^5\)
   interiors per block. For \(K\) selected blocks, on each side
   of a binomial mode, the length-\(k\) averaging intervals from
   successive points of a residue class are disjoint after dropping
   the point nearest the mode. This gives
   \(1/k+2/\sqrt{K+1}\). Averaging with the given formula for
   \(\mathbb E[(K+1)^{-1}]\) proves the claimed uniform bound
   \(O(1/k+1/\sqrt l)\), including words shorter than one block.

3. For an unequal pair with \(D=0\), \(r,s>0\), \(r+s=N-1\),
   the exchange identity forces
   \((r+1)c(V)=(s+1)c(U)\). Appending the final guard adds one
   plus the number of rises to each weight. Those numbers agree
   across the exchange. Set \(g=\gcd(r+1,N+1)\). Then
   \((r+1)/g\) divides \(c(U)\), and \(c(V)\) is fixed by
   \(c(U)\). Both endpoint contributions
   \([z\le A]+[B\le z]\) are fixed before dropping the endpoint
   restrictions. Counting all legal words under these shifted tests
   bounds the restricted count from above. For \(r\le s\) the
   \(1/\sqrt{rs}\) terms have bounded sum. The other terms are
   bounded by
   \(O(\tau(N+1)(1+\log N)/\sqrt N)\) using
   \(\gcd(i,P)\le \sum_{a\mid\gcd(i,P)} a\).
   The stated prime-power estimate \(\tau(P)=O(P^{1/3})\) makes
   this bounded. Multiplying by \(q^2d^{N-3}\) legal pairs per
   split and summing over the fixed-size alphabet of missing letters
   gives \(O(d^N)=O(|G|)\). This count includes the integer equality
   obstruction.

4. The mean degree of the collision graph within colours is
   bounded for some modulus. Low-degree thinning retains a constant
   fraction, and a largest colour class among those retained keeps
   another factor of at least \(1/(4qN)\). Calibration transfers the
   resulting code. The ordered upper bound applies at relative
   offset zero. The construction starts at \(N=7\). Singleton
   families supply the finitely many shorter lengths at either
   calibration.

The agreement with the standard Tenengolts signature is exact for
nondecreasing adjacent comparisons. Its forward weights and the
repo's reverse weights add to \(N\) times the signature's rise
count. They give equivalent tags after sign change modulo \(N\).
Tenengolts's publisher page was inaccessible during review. Sun and
Ge's Definition 1 and Lemma 5 and Nguyen, Cai and Siegel's
Definition 5 and Construction 2 explicitly reproduce the linear
checksum. The guarded exchange and the grid-modulus and zero-pair
counts are argued directly in the repository.
[Tenengolts](https://doi.org/10.1109/TIT.1984.1056962),
[Sun and Ge](https://arxiv.org/pdf/2506.07607#page=4),
[Nguyen, Cai and Siegel](https://arxiv.org/pdf/2311.04578).

## Closed windows and scope

`closed_intermediate_card_le` and `closed_fine_card_le` pack
\(\lfloor N/2\rfloor\) even starts of each regular closed word.
A collision of distinct selected starts forces matching cyclic
substrings of length \(\lfloor N/3\rfloor\). The exceptional-word
count records a start and a separation at most \(N/2\). The missing
prefix is then recovered backwards from its suffix, including
overlaps. `exceptional_ratio_tendsto_zero` applies at both scales
since \(8^2<7^3\) and \(18^2<9^3\), as checked again by
`ClockReview.rim_exceptional_ratios`. Levenshtein's insertion
argument concerns a linear deletion code. In this channel the even
starts first give such a code, and the insertion packing is inside
the legal rim language. [Closed upper](rim-shift-upper.md),
[Levenshtein, original paper](https://www.mathnet.ru/eng/dan31411).

`Centered.intermediate_lower` and `Centered.fine_lower` close and
rotate a balanced payload, add guards and bridges, and put the
result in one linear checksum class. The factor
\(2N(N-66)\) at \(N\ge68\) accounts for choosing a balanced
side, forgetting a rotation, and choosing the checksum class after
cancelling the alphabet size. `positive_erase_padded` supplies
strictness at all proper nonempty cuts after any one deletion.
`Positive.eq_of_isRotated` then gives equality of the survivor
lists. `ClockReview.tied_centered_rotations` shows why the weak
minimum property used for intact payloads cannot supply that
uniqueness. `fine_closed_example` applies both finite inequalities
to the same length-74 family at \(h=1/10000\), \(\epsilon=1/80000\),
\(n=1\), and certifies at least 449 points. Closure is the
adjacency condition across the finite symbolic seam. The multiple-loss
extension describes a written origin-recovery argument. A physical
size bound for multiple losses would also require a suitable
multiple-deletion code. The cited cycle lemma is context for cutting
at a minimum, and the mutually uncorrelated code condition concerns
prefixes and suffixes across words.
[Centered proof](rim-centered.md),
[Dvoretzky and Motzkin](https://doi.org/10.1215/S0012-7094-47-01423-3),
[Levy and Yaakobi](https://arxiv.org/abs/1804.05371).

The routing notes and both role briefings preserve the distinction
between independent phases, ordered deletion and hidden origin.
The live physics summary now places the totient correction at
composite \(N+1\). The open proof now states the grid size and the
endpoint indicator substitution explicitly. Remaining gaps include
formalizing the all-length open estimate, leading constants for the
two rim orders, and bounds under additional measurement errors or
multiple deletions. The review concerns the pairwise calibrated
distance test and existential code sizes. Actual periodic seeds,
efficient decoding, and robustness to perturbed profiles require
separate results. [Physics directions](../planning/physics-directions.md),
[Proof index](../planning/research-agents.md#proof-index).
