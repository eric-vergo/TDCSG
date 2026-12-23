# Adaptive rank queries on the strip

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At width $2k$, $k\ge 2$, exchanging $d$ designated pairs in both
halves of the strip leaves the exact worst-case cost of recovering the
labelled flattening-rank profile at $2k-d$. A budget of $q$ works if
and only if $2k\le q+d$, even if every query can depend on earlier
ranks. The fully exchanged strip costs $k$ reads. The full ordinary
twice-in-order menu costs one read per bit. [`relabel_extracts_iff`,
`full_menu_extracts_iff` and `raised_extracts_iff`](../../TDCSG/Tensor/AdaptiveProfile.lean)

## The adversary

Use one boundary for each singleton bit or exchanged pair, in cyclic
order. A physical cut at that boundary gives a prefix or its complement
and returns $4^D$, where $D$ is the Hamming distance from the hidden
word. The placement supplies at least one orientation at each surviving
boundary. After the policy fixes its first query, alternate the hidden
bits on one representative per group, with signs taken relative to that
query. For a boundary other than the first, toggling the two neighboring
representatives preserves distance at every other boundary in either
orientation. At the intervening boundary the distance changes by two.
The proof handles the wrap from the last group to the first in the
original strip order. [`cyclic_adversary`](../../TDCSG/Tensor/AdaptiveProfileAdversary.lean)

A path shorter than the number of boundaries misses one boundary other
than the first. The two words for that boundary have identical physical
ranks on the path, so determinism gives them the same transcript despite
their different profiles. The argument includes zero reads by using the
policy's first proposed query to choose the input. One representative
cut at each boundary suffices for the upper bound. A shorter terminating
policy can be padded to the budget by repeating a query. Terminal
transcripts determine a profile exactly when they admit a decoder.
[`extracts_iff_of_cyclic_menu`](../../TDCSG/Tensor/AdaptiveProfile.lean)
[`transcript_eq_of_agree` and `extracts_iff_decoder`](../../TDCSG/Tensor/AdaptiveProfileBasic.lean)

## A twice-through menu with an adaptive saving

At width six, reverse the first two switches of the second half.
Only row seven changes, with rows and switches numbered from zero.
All even rows remain present and support the same protected qutrit.
Every seed in the closed disk union at the fivefold necklace radius
has a stable instance in its orbit.
Five adaptive physical queries distinguish all 64 hidden terms, and
the fixed-query threshold on that same placement is six. The finite
certificate checks that the distance transcripts of the explicit
policy are distinct, then applies the rank formula on the realized
cuts. [`five_reads` and `reversed_orbit`](../../scripts/tensor/AdaptiveProfile.lean)

A separate exploratory minimax computation on the finite distance
tables returned six at width six with the ordinary order, five for
each nonempty subset of within-pair reversals, and four for all
within-pair reversal patterns at width four. The width-six example
above certifies the saving. A kernel-checked matching adaptive lower
bound for the reversed menu and optimal average costs under a
specified input distribution remain open here.

The focused modules and the downstream script passed. All 16 public
script axiom checks yielded only `propext`, `Classical.choice` and
`Quot.sound`.

    env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/tensor/AdaptiveProfile.lean
