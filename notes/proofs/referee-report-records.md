# Independent review of golden leakage and disk records

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Accept both results in their stated models.** I checked the definitions,
hypotheses and proofs, built the public library and tested it through
[RecordReview.lean](../../scripts/reviews/RecordReview.lean) before comparing the
authors’ scripts and proof notes. No mathematical correction is needed.

## Golden factors

[The code](golden-leak.md) uses actual length-$n$ windows of the phase-zero
return record. Each support word has its own starting time. A common prefix
length suffices to separate the selected words after one known deletion.
The proof uses equal counts on that prefix only. Orthogonality of the
survivor branches eliminates the cross terms, leaving a mixture of the two
logical populations.

- `length_109` gives maximum gap $1/25$ for $m=5$, rules out
  `Quiet 109 (1 / 6000)` and checks the signed gap at sites 9 and 10.
- `peak_words` exhibits two nonzero support words in disjoint windows
  arbitrarily late on the same path. They differ exactly at sites 4 and 5.
  Deleting both defeats the argument based on identifying the surviving word.
- `hidden_basis` gives another orthonormal basis of the same code with
  identical bit probabilities at every site. Comparing just one chosen
  basis can therefore miss the maximum over inputs.

The sharp conclusion is the inverse-square power. The constants need
not be optimal. [The singleton test](../../scripts/tiling/GoldenLeak.lean)
assumes the lost site is known and every other site is retained.
The bit gap alone leaves the optimal recovery error with a reference
qubit unresolved.

## Closed-disk arrivals

[The crossing](swap-transcript.md) uses the active letters of the actual
route. The center swap keeps their signed rotation factors because the
orders agree. Matching the two probe records forces repeated translations
until the norm would exceed $r+1$. This gives pairwise separation for
$r\ge1$. The bound $D=28L^2+5L$ uses order five, radius $5/2$ and
two routes of length at most $L$. Depth $D$ compares every signed word
of length at most $D$. For a list of $m$ candidates the separate bound
$2m^2D$ counts an entire returning experiment, including retracing.

- `rim_crossing` checks a rim hit followed by an idle turn at order two
  and radius one. The crossing takes $-2$ to $2$ but does not take zero
  to $4$. The translation is specific to the matching record.
- `shared_crossing` checks two distinct inputs with that same translation
  at radius two, including a center hit and a rim test.
- `adaptive_and_returning` fixes a rule halting at $(0,0)$, a depth and
  an arrival budget. At order five and radius $5/2$ some $x$ beyond that
  budget matches zero through that depth, and the rule gives the same
  answer at $(x,0)$. Once $x$ is supplied, one globally returning word
  distinguishes zero and $x$. The choice of word depends on the candidates.

The next cost test is whether successively splitting unresolved classes of
a nonempty supplied list reduces the number of returning excursions to $m-1$.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true scripts/reviews/RecordReview.lean
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true scripts/tiling/GoldenLeak.lean
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true scripts/walls/SwapTranscript.lean
```

The build passed with unrelated linter warnings. All three strict checks
passed. The 6 independent and 45 author axiom checks used at most
`propext`, `Classical.choice` and `Quot.sound`. This review covers Lean
elaboration and axiom inspection. Separate kernel replay and external
literature verification are outside this review.
