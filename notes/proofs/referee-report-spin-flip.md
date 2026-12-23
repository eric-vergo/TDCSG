# Independent review of the three-qubit Bell bound

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Pass.** I found no defect in the [bound](spin-flip.md) or the
[six-word construction](spin-flip-example.md). For every isometric
encoder there is a lost site at which every allowed decoder scores
at most $(2+\sqrt3)/4$. The same six-word encoder attains this score
at each disclosed site with a site-dependent decoder. The upper bound
allows all eight words.

## Checks against the definitions

I read the eight Lean modules, the [register](../../TDCSG/Tiling/Distance.lean),
[decoder](../../TDCSG/Tiling/DistanceRecovery.lean) and
[isometry extension](../../TDCSG/Physics/SiteDecoderGram.lean), built
`TDCSG` and ran [fresh proofs](../../scripts/reviews/SpinFlipReview.lean)
through `import TDCSG` before consulting the proof notes and author tests.

1. `IsCode` requires two orthonormal columns. The isometry acts on the
   whole surviving pair, with no lost-bit input. In
   [`Patch.Correctable.erase`](../../TDCSG/Physics/CodePatch.lean) the
   bra and ket use the same erased value. In the corrected entry
   $\langle\mathrm{env}_{jl},\mathrm{env}_{ik}\rangle$ they also share
   the decoder environment index. The conjugation on the first argument
   gives output entry $kl$ for input $|i\rangle\langle j|$.
   `bell_entries` checks the coherent sum and factor of four.
2. `converse` applies `worst_site` to this entry formula. The site precedes
   both the finite environment and the decoder. `perfect_site` refutes
   the stronger every-site upper bound by storing the input on bit 1 and
   losing bit 0. `all_failure` sends every vector to the failure summand
   with empty success space and scores zero.
3. In `shadow`, commuting swaps give positivity of the product of the
   three antisymmetrizers. The complementary swaps retain the full
   off-diagonal block. `four_le` handles lengths zero through three,
   including the vacuous loss condition at zero. The bound $2k\le m$
   in `SwitchCode.dimension_le_of_two_le` requires directed walk support
   and exact singleton recovery for $k\ge2$.
4. In `spectral_bound` the second rotated vector uses conjugated
   coefficients. Only the real part of the mixed diagonal is identified.
   The input norm includes failure. The Bell projection has zero failure
   component. Halving the doubled Gram eigenvalues gives sum two and
   second moment $1+2L_t$. At $L_t\ge1/6$ the moment is at least $4/3$.
   `moment_le` forces equality if the square-root sum reaches $1+\sqrt3$.
   `at_threshold` establishes positivity before cancellation.
   `optimal_leak` forces $L_t=1/6$ everywhere for an optimal guarantee.

## Additional result from the review

`TDCSG.Tiling.SpinFlipReview.channel` checks all sixteen complex entries
for the four logical matrix units. For each site it constructs one
decoder with binary environment and zero failure on all four branches.
It reads the actual `sixWordCode` amplitudes in cyclic survivor order,
checks equal Gram matrices directly and uses `gram_iff_isometry`.
The Bell value follows from the entries without invoking the author's
attainment theorem. With $E_{ij}=|i\rangle\langle j|$ the answer is

$$
\Phi_t(E_{ij})=\frac{1+\sqrt3}{3} E_{ij}
   +\delta_{ij}\frac{2-\sqrt3}{6}I.
$$

In particular both coherences survive with the same real multiplier.
This establishes the matrix-unit formula for the exhibited decoders.
It leaves classification of all optimizers, arbitrary-reference
performance bounds and loss without a location flag unsettled here.

`support` verifies six distinct rows and the directed switches using
the departing bit. The [author's orbit check](../../scripts/tiling/SpinFlip.lean)
uses `common_walk` with the initial mask $010$. The affine placements
and surviving sensors are separate choices. The geometry supplies the
support, while coherent preparation and decoding require additional data.

## Context and reproduction

The signs match the full-set case of [Huber et al., equation 1](https://arxiv.org/pdf/1708.06298)
and the [shadow construction of Rains](https://arxiv.org/pdf/quant-ph/9611001).
For [Higuchi and Sudbery's state](https://arxiv.org/pdf/quant-ph/0005013)
the two phase descriptions agree because exchanging physical sites 1 and
2 conjugates the ordered phases. [Lewis](https://arxiv.org/abs/2611.05757)
studies average entropy across balanced cuts. These comparisons supply
context only. I did not investigate priority.

The library build passed with unrelated linter warnings. The three
scripts passed under the options below. Their axiom reports use only
`propext`, `Classical.choice` and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for src in scripts/reviews/SpinFlipReview.lean scripts/tiling/SpinFlip.lean scripts/tiling/SpinFlipExample.lean
do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true "$src" || exit 1
done
```
