# Independent review of surplus spin memory and frozen fivefold keys

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

With a fixed surplus $c=m-2e>0$, the written spin-memory argument gives
vanishing half diamond error at $K=o((m/\log m)^c)$ and the converse
$(1-2\epsilon)K\le m^c$ at error $\epsilon<1/2$. On the separate
fivefold experiment, one addition is safe on the frozen training set.
At depth 84 the same rule leaves 709 of the 773 photographed centres
unseen. Six additions retain every old key and also admit the opposite
label on nine old centres.
[Spin memory](physics-surplus-memory.md) ·
[Fivefold replay](walls-golden-additions.md)

## Surplus spin memory

`joint_matching` uses both embeddings in the same correction class and
patch. The difference of their correction parameters lies in the
translation subgroup even when the lists overlap. `word_phase_of_dvd`
covers signed active powers, including at the rim, and idle powers at
sites outside the current disk. It allows the actual image to lie
outside the input patch. With $L$ a common multiple of the doubled
orders, `sector_phase` makes the action scalar across different
occupations with each count congruent to one modulo $L$.
[Spin lemmas](../../TDCSG/Physics/SurplusMemorySpin.lean)

The converse averages matched injections before loss, selects a pure
component with a bound on the mean deficit over cuts and uses two
disjoint size-$e$ cuts. Their marginals as random cuts are uniform.
The selected reference can have a biased marginal. The two decoder
projections supply the identities needed by `two_cut`, including
when either projection vanishes. The common remaining system has
at most $m^c$ coordinates.

For the construction, `uniform_tail` bounds residue counts uniformly
over compatible flags. For every cut the complete erased word in
the full-support projection pins down at most one surviving word
in each relabelling column. `sparse_purity` and `completion_bound`
bound the unnormalized survivor purity. `sector_moment` includes
off-diagonal reference entries. The written concentration and net
argument gives one encoder for all cuts. The decoder measures only
the surviving site set and relabels it. The good component has a fixed
set, so this measurement preserves its coherence. The proof bounds the
discarded amplitude before making that comparison, and the contraction
argument gives one recovery map per cut for all inputs.
[Finite identities](../../TDCSG/Physics/SurplusMemory.lean) ·
[Independent channel audit](referee-report-surplus-channel.md)

The fixed-type rank comparison with a uniform erased target requires
an isometric encoder. At $K=m=3$, with one erased slot and counts
$(1,1,1)$, a replacement channel preparing the uniform mixture of
the six strings gives each erased-letter block $I_3/9$, of rank three
with $S_x=2$. The example concerns the target comparison. For arbitrary
phases the positional construction attains $K=o(m^{c/2})$ in writing.
The arbitrary-phase exponent, the finite-phase logarithmic gap and the
zero-error rate remain open.

For the finite positional control there are
$\binom4k3^k\binom{13-k}6$ cut and survivor choices with $k$ surviving
markers. The four counts are $1{,}716$, $11{,}088$, $24{,}948$ and
$22{,}680$, totalling $60{,}432$. With zero survivors, exactly 42 cuts
touch only two blocks. Each pair of triples and the leftover slot
supplies seven cuts. With one survivor, each of the 12 survivor positions
gives three zero cases. The cut uses the two other positions of its
block, the leftover slot and one full other triple. With two or three
survivors there are no zeros. Independent enumeration and the Lean
script agree on all four counts. The script also replays the 126 cuts
of the nine-slot full-support control and the seven-slot coherent
pairs with different survivor sets.
[Finite controls](../../scripts/physics/SurplusMemory.lean)

## Added fivefold ports

`collision_iff` uses a colour-consistent union as the minimal common
enlargement. `decoder_iff` requires the maximum of the two asymmetric
costs to exceed the budget for every compatible opposite-label pair.
The frozen training set has 1,051 such pairs with minimum marked
distance two. Bare occupation has minimum zero. I recomputed both
thresholds and every 84/12 addition cost independently from the prior
training export. The measured later key contains both older keys of
the exhibited pair. At depth
84 their respective addition costs are four and two. The support
persistence hypothesis in `permanent_conflict` applies to later
enlargements at that centre. The theorem alone gives no fixed finite
budget for all greater depths.

Mod five the exterior step doubles coefficient sum. At stage $4j+1$
the two cost tests require $4(s+1)$ to be zero or four. A residue-two
centre stays among the three excluded residues at any even port of
half-weight $0$, $1$ or $4$. Of the nine even hardware offsets, the
counts in these three residues are one, four and four. Other offsets
leave class one. `blind_at` and `blind_word` capture these two tests,
and `phase_change` checks that the central stage-18 bit separates the
centres. The displayed fivefold obstruction is conditional on the
frozen hardware and marker registration.
[Lean statements](../../TDCSG/Walls/GoldenAdditions.lean)

I matched the old and new 84/12 exports by centre and route. They
give identical labels, classifier keys, erased occupation strings and
surviving ternary strings across 773 centres and 1,546 routes. Both
give the same ordered list of 117 absent targets. Splitting each
new whole word at the old route-port indices also reproduces the
new loss and survival strings. The 22 erased ports per route and all
1,391 route ports agree. I rendered plate 19 offline and verified the
seven plotted positions against the complex embedding, their colours
against the two old keys, and the five score rows against the export.
[Plate 19](../figures/walls/19-golden-additions.svg) ·
[New export](../../scripts/walls/GoldenAdditions.lean) ·
[Prior export](../../scripts/walls/GoldenTransfer.lean)

## Replay

The public imports are `TDCSG.Physics`, `TDCSG.Walls` and `TDCSG`.
Fresh direct, topic and umbrella clients checked four-site matching at
orders 4 and 10, phase order 40, occupation changes modulo four,
a nonzero completion count, a zero target projection, two union
collision tests and a blind offset at stage 21.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/physics/SurplusMemory.lean
caffeinate -i lake env lean --run scripts/walls/GoldenAdditions.lean
caffeinate -i lake env lean --run scripts/walls/GoldenAdditions.lean --rows 84 12
caffeinate -i lake env lean --run scripts/walls/GoldenTransfer.lean --rows 84 12
caffeinate -i lake env lean --run scripts/walls/GoldenTransfer.lean --rows 67 8
~~~

The library and all 23 example modules built in 11,966 jobs with 20
existing warnings in the eightfold and twelvefold critical-radius
modules. All 4,654 self-tests passed. The animation engine found zero
errors in 16 animations and zero label gaps below three pixels.
Both new scripts replayed successfully. For the
[empty-environment recipe](referee-report-tetrahedron.md#verification-and-replay),
use this selector for the defining modules.

~~~lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Physics.SurplusMemory" ||
    m == `TDCSG.Walls.GoldenAdditions
~~~

I checked and matched all 61 public roots by name and kind. Lean 4.36.0's default kernel
accepted the 165,386,944-byte export from an empty environment. The
roots comprise 44 theorems and 17 definitions. Both the printed axioms
and the full export contain only `propext`, `Classical.choice` and
`Quot.sound`. The reviewed Lean files and scripts use no proof
placeholders, native decision shortcuts or new axioms.

The local link and anchor check covered 844 references. All eleven
role files parsed with their expected names. The portable goal
matched byte for byte.
