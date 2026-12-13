# Run budgets for fivefold wall centres

Let `P(a) = ∑ᵢ aᵢ ζⁱ` be the physical projection of an integer label, and let
`‖a‖₁ = ∑ᵢ |aᵢ|`. A complete pair of forward runs is a word block
`aᵘ bᵛ` with `u,v ≥ 1`. From the empty prefix, consecutive pairs are
successive maximal runs of the literal word. The endpoint is the centre of
the next left test, whose letter is appended after the counted runs. A word
with `m` complete pairs followed by that letter has `2m` switches.

For any preceding prefix, if its pulled left centre is `p`, the intermediate
right test has centre `p + 2ζⁱ` and the next left test has centre
`p + 2(ζⁱ − ζʲ)`. The inverse affine word has linear part a power of ζ, so
each run's pulled displacement is twice a fifth root of unity, with sign
determined by the order of the centres. Every choice of `i,j` can be
programmed using `1 ≤ u,v ≤ 5`, even with the preceding prefix fixed.

Consequently the left centres after at most `m` pairs from the empty prefix
are exactly `-1 + 2P(a)` with `∑ᵢ aᵢ = 0` and `‖a‖₁ ≤ 2m`. Each pair
adds a difference of unit labels, which costs at most two in the sum of
absolute coordinates. Conversely a nonzero sum-zero label has a strictly
positive and a strictly negative coordinate. Subtracting the unit
difference at those coordinates preserves weight zero and removes exactly
two from `‖a‖₁`. Repeat to reach zero, then program the unit differences in
reverse order. The projection is injective on the weight-zero layer, so
the least number of pairs reaching the centre of a given label is exactly
`‖a‖₁/2`. The lower bound also applies to arbitrarily long runs.

For `Fₖ₊₂ ≤ m < Fₖ₊₃`, the closest reachable left centres distinct from
`-1` have displacement of length `2 ‖1 − ζ‖ (φ − 1)ᵏ`. Their labels are the
signed golden roots of scale k, each of which first appears after
`Fₖ₊₂` pairs.

This budget concerns unrestricted pulled tests. A test in a realizing word
contributes a local arc of discontinuity where its entire preceding prefix
is active and its radius circle is met. The locus theorem
(`Exterior.exists_local_cut`) realizes an unrestricted centre at every
mobile point on its circle. That theorem gives a separate realizing word
and places no bound on its depth.

At scale `k`, an observation coordinate `z` corresponds to the terminal
left test at `-1 + 2(φ − 1)ᵏz`. Appending that test letter to a prefix
of `n` pairs gives a word with `2n` switches. The pattern stabilization
theorems therefore apply to these terminal tests on each closed bounded
observation window, with budgets `Fₖ₊₂`, `⌊3Fₖ₊₂/2⌋`, or more generally
`⌊pFₖ₊₂/q⌋` for nonnegative integers `p` and positive integers `q`.

To compare intermediate tests against the final test along a chosen direction,
sort the two lists of signed run displacements by their projections in that
direction. The even prefixes are prefixes of the sorted list of pair sums.
A positive proper prefix of an ascending list must contain a positive term,
so its remaining terms are all positive and the full sum is strictly larger.
The odd prefixes start with the first left displacement and then add the
ascending sums of the shifted pairs. They are bounded above by the larger of
the first and the last odd prefix. If the first left displacement is negative,
the last right displacement is positive, and the full sum is positive, both
bounds are strictly below the full sum. These comparisons are formalized in
`TDCSG/Walls/PathSort.lean`.
