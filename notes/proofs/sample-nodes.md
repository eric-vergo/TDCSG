# Analytic enclosures for the base-512 sample nodes

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The 24 individual samples at base 512 have minimum Hamming distance
12 between distinct chain totals at degree cap eight. The input polynomials
have zero constant coefficient and coefficients in the quadratic cyclotomic
field $E$. Any 13 known surviving positions determine the totals. All 12
positions in a single stride-three phase class can survive and still leave the
nonzero pencil from the [sample-distance argument](sample-distance.md)
indistinguishable from zero.

For indices $n=3,5,6,7$, the four nodes used in the determinant are
$\exp(-2\pi i\log n/(3\log 2))$. Add $\pi,3\pi/2,2\pi,2\pi$ to their
respective angles, then multiply their exponentials by $-1,i,1,1$.
The reduced angles are within $10^{-5}$ of the rational centers
$-0.177945,-0.150646,0.869253,0.403475$. The proof uses Mathlib's
logarithm series estimates at $1/3,1/5,1/9,1/15$, with 10, 7, 5 and
4 terms respectively. These bound $\log 2,\log(3/2),\log(5/4)$
and $\log(8/7)$. The resulting rational inequalities and the bounds
$3.141592<\pi<3.141593$ enclose each angle.

Moving from an enclosed angle to its rational center changes the complex
exponential by at most $2\cdot10^{-5}$. The Taylor polynomial through
degree eight is within $4\cdot10^{-6}$ of the centered exponential.
After multiplication by the corresponding unit factor, a rational
calculation bounds the sum of the real and imaginary coordinate errors
against the registered rounded node by $4\cdot10^{-6}$. Together these
give the required $10^{-4}$ norm enclosure in `oddNodes_rounding_error`.

The four enclosures give `difference_certificate`, which supplies the
analytic hypothesis in the finite determinant proof. The consequences
are `sample_distance_least` and `recover_of_thirteen`.
[Lean proof](../../TDCSG/Continuation/SampleNodes.lean)

The downstream checks include the 12-position ambiguity and recovery
from those same positions together with mode 35. The enclosure, certificate,
sharp distance, recovery and downstream checks depend only on
`propext`, `Classical.choice` and `Quot.sound`.
[Downstream checks](../../scripts/continuation/SampleNodes.lean)
