# Independent review of the cubic torus exchange

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [placement](cubic-torus.md) and [rank](cubic-torus-rank.md) claims
hold with the stated hypotheses. The [independent checks](../../scripts/reviews/CubicTorusReview.lean)
import `TDCSG`. Names below are in `TDCSG.CriticalRadius.Sturmian.CubicTorus`.

## What the return test detects

`Review.distinct` separates the four words by their translations.
`Active` allows contact with a disk rim. All four words are legal
throughout the closed parallelogram. `Placed.return_iff` selects one
by its **endpoint after one word** in the half-open tile.

`Review.seam` tests the double seam. Wrapping both coordinates reaches
the base. Wrapping neither reaches the excluded opposite corner. Each
route can legally take the other word next, and both finish at the same
point inside the tile. Checking only the second endpoint loses the
first choice. The test says nothing about first visits along a word.

`Review.proper` shows that the disk orbit strictly contains the forward
marks for nonzero order and rationally independent $1,a,a^2$. Both
vertices belong to the orbit of the seam point. The opposite corner
is absent from the marks, yet `Review.corner` finds a subsequence
converging there with the same rational jump span and rank three.
Thus sparse sampling can retain rank while losing density.

## Scope and verification

`Review.seven_square` instantiates these checks at zero with
the square of `CubicItinerary.alpha` for every $s>1.623576155884372$
and every positive size cutoff. `seven` fixes the base. The words and
sides may depend on slope, radius and cutoff.

At sextic orders, `at_seed` assumes nonalgebraicity and an infinite
critical orbit. It gives the segment or tile alternative at that seed
before choosing the slope. `trichotomy` allows at least one segment seed or
tiles at every infinite critical seed under nonalgebraicity. The
abstract rank-four example does not settle which case occurs. The
sevenfold certificate leaves the exact threshold open. A further test is to
hold the four words fixed as the radius decreases to onset and check
their closed disk tests at the limiting radius.

The public build and strict Lean checks passed for the independent
script and both author scripts, [CubicTorus](../../scripts/critical-radius/CubicTorus.lean)
and [CubicTorusRank](../../scripts/critical-radius/CubicTorusRank.lean). All printed
axiom lists contained only `propext`, `Classical.choice` and `Quot.sound`.
