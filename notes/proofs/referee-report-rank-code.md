# Independent review of switch codes and labelled rank reads

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The same stable ten-row cut menu at width five can have exact read cost four
and support a qubit active at every site. This holds on the fivefold necklace
orbit through every seed in the closed union. Four reads identify a single
unknown binary tensor term. The qubit admits an exact decoder for every
known singleton erasure of the five-bit register. See
[`RankCodeReview.fourReads_and_qubit`](../../scripts/reviews/RankCodeReview.lean).

Start from the all-zero word and flip bits in order
`0, 1, 2, 0, 3, 4, 2, 1, 3, 4`. Number rows from zero, just before each
flip. Query rows 0, 2, 5 and 7. Their sets of one bits are
$\varnothing$, $\{0,1\}$, $\{1,2,3\}$ and $\{1,3,4\}$. Lean checks
the table is injective and induced, and the Hamming profiles distinguish
all 32 masks. Stable placement provides genuine affine lines. The
width-five lower bound rules out three reads even on other placements.

The two logical basis states use the complementary pairs at rows $(1,6)$
and $(3,8)$, with coefficient $(1+\mathrm{i})/2$ on each occupied word.
Each singleton diagonal matrix unit compresses to half the logical
identity. Each off-diagonal unit compresses to zero because the four
words have no single-bit neighbors. The exact recovery theorem supplies
a decoding isometry on the surviving register. All five bits vary on the code, so saving a rank read
can leave every bit active. The proposed obstruction for the
specific `RankGapsFive.five` schedule remains a separate claim. See
[recovery](../../TDCSG/Tiling/DistanceRecovery.lean)
and the [original five-site example](../../TDCSG/Tensor/RankGapsFive.lean).

## Checks

- `widthSix_sharp` independently constructs an active, singleton-recoverable
  qutrit on the width-six antipodal walk. `widthFive_no_qutrit` applies the
  general upper bound to every width-five order and initial word. The proof
  of `dimension_le` removes fixed coordinates before ruling out repeated
  rows and nonlocal edges in a putative smaller code. Its statement
  permits arbitrary complex amplitudes, repeated rows and unused words,
  with a single basis word per distinct value.
  [Dimension bound](../../TDCSG/Tiling/SwitchCodeBound.lean)
- `diagonal_test_insufficient` gives orthonormal columns with all singleton
  diagonal compressions scalar and a nonzero off-diagonal logical matrix
  entry for an erased matrix unit. The two-row rank cancellation in the upper
  bound uses $k\ge3$. The three-site qubit obstruction remains outside that
  theorem. [Local cancellation](../../TDCSG/Tiling/SwitchCodeLocal.lean)
- `physical_read_list_iff` checks arbitrary read order and anchor on a stable
  menu. `unrestricted_circulation_can_survive` gives the nonzero integer
  vector $(-1,1,1,-2,1)$ for the four separating rows above. Entries in
  $\{-1,0,1\}$ are essential to the equivalence with collisions.
  `zero_reads_iff` isolates the empty-list case. `repeated_rows_physical`
  realizes and resolves a menu whose walk repeats a word.
  [Exact read criterion](../../TDCSG/Tensor/RankGapsWalk.lean)
- `seven_has_six_reads` tests the first positive saving of the block family on
  each seed orbit. The matched width-five costs are exact. The block family
  supplies upper bounds, while `disjoint_bound` applies to edge-disjoint
  signed flows. It leaves a general lower bound for overlapping cycles open.
  `full_target_rank` checks that the rank of the full target is constant on
  admissible cuts. The rank tests identify a specified term of the fixed
  expansion using labelled nonadaptive reads.
  [Block construction](../../TDCSG/Tensor/RankGapsDesign.lean)

The orbit theorem realizes the cut menu, and the decoder theorem acts on the
binary word register. Four of the ten partition words carry amplitudes. The
result establishes coexistence on one menu. Physical preparation, recovery
without a disclosed erasure location, and any general implication from cheaper
reads to qubit protection remain separate questions. Whether every even-width
maximizing table needs one rank read per bit remains open here.

## Reproduction

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in RankCodeReview SwitchCode RankGaps; do
  GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$script.lean"
done
```

The library build passed with existing unused-tactic warnings in legacy
critical-radius modules. All three downstream scripts passed with warnings
treated as errors. The fourteen axiom checks in the independent script reported
only `propext`, `Classical.choice` and `Quot.sound`. The independent script
was built from `import TDCSG` and checked before reading either specialist
report or downstream script.
