# Independent review of the base-512 phase classes

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The [classification](phase-distance.md) holds for the 24 labelled
modes, zero constant term, degree at most eight and coefficients in
$E=\mathbb Q(\zeta_3)$. At this cap the positive chain totals determine
every admissible coefficient. The proof of mixed recovery uses the field
when it completes a row and invokes its cubic minimal polynomial. The
complex counterexample shows why that step matters.

## Public-import controls

The [review script](../../scripts/reviews/PhaseDistanceReview.lean) uses `import TDCSG`.

- `Review.distance_gap` excludes distances 13 and 14. At least ten agreements
  between distinct inputs must all lie in one phase class. Ten positions in
  three rows of four force a whole row, hence distance twelve.
- `Review.arbitrary_jump` fixes one mixed ten-set and one coefficient index.
  Near every attainable reading, that coefficient can change by any prescribed
  nonzero element of $E$, with at least one reading changing. Scale the
  normalized witness by the desired jump and add it to the input.
- `Review.last_two_rows` takes one sample from each of the first four rows
  and the last three samples of each remaining row. It checks uniqueness
  over $E$ and a two-input error bound over $\mathbb C$ at indices $3,5,6,7$.

## Finite and analytic checks

For an incomplete mask of size at least ten, remove the least mode in each
occupied row. Each remaining mode gives a distinct edge from its row minimum.
At least four remain. Sorting ensures that equal rows occur consecutively,
so the adjacent anchor tests in `GoodEdges` suffice. With a complete row
and an opposite phase, the direct field test bypasses the edge count.

I independently enumerated all $\binom{36}{4}=58{,}905$ edge subsets from
the [power table](../../TDCSG/Continuation/PhaseDistancePowers.lean).
Reject a row with more than two edges or unequal lower endpoints. For each
survivor form upper minus lower at each of the four columns and expand
the determinant recursively along its first row in Gaussian integers.
The counts on two, three and four rows are 240, 8,640 and 19,440.
The smallest maximum of the two absolute determinant coordinates was
$10015161881750162746120323116035822$ at edge indices $(14,20,26,32)$.
This last minimum is a computational cross-check. Lean certifies the
sufficient strict lower bound $10^{33}$.

The two power errors sum to at most $210/10^9$ per entry. Each of the
24 determinant products costs at most $4\cdot2^3$ times that error.
Thus $10^{-3}-768\cdot210/10^9>1/2000$. Replacing one column costs at
most $24\cdot2^3$ times its largest entry. Restoring both endpoints and
the sample denominator gives $768000\log(512)\,\delta$ for each of the
four coefficients. An unrestricted full-spark assertion would fail since
three edges of a triangle are dependent. Compare [Alexeev, Cahill and
Mixon](https://arxiv.org/abs/1110.3548). The prime Fourier matrix in
[Tao, Lemma 1.3](https://arxiv.org/pdf/math/0308286) has different nodes.

## Written scope

The four-occupied-row stability criterion for at least ten samples checks
out as a written argument. On a complete row, ninth powers group the
columns by odd part. Distinct odd parts have ratios that cannot be
integer powers of two, so the four Vandermonde nodes are distinct.
A second row with a pair separates indices 3 and 6 because its ninth-root
phase differs. With all rows incomplete the certified differences suffice.
In either case four phases determine the remaining cubic. With fewer phases
a complex cubic vanishes there, and density of $E$ precludes a Lipschitz
inverse in the embedded coefficient norm.

For nine mixed survivors over $E$, a split $(4,2,1,1,1)$ needs the whole-row
argument. Three of its four anchored edges share a row. The unresolved
incomplete six-row case has only three anchored differences. A next test
is to eliminate the four periodic columns by cubic interpolation on four
anchors and check the two remaining anchor residuals together with those
three differences.

## Reproduction

I inspected the Lean sources, ran the incremental public build and tested
fresh statements before reading the author scripts and proof note. The
build passed with unrelated linter warnings. All five downstream files
passed strictly. The reported axioms were `propext`, `Classical.choice` and
`Quot.sound`. This review used the built library. Separate kernel replay
belongs to integration.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
for f in scripts/*/PhaseDistance*.lean scripts/continuation/SampleDistance.lean scripts/continuation/SampleNodes.lean
do
  caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true "$f" || exit 1
done
```
