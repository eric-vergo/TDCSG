# Referee report on the wall plates

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Plates 11–15 agree with the examples and theorem statements they illustrate. The pinned Lean generator reproduced all fifteen SVGs byte for byte. The five new plates were rendered at their native size and inspected. Plates 5–10 have separate mathematical reviews in the article's verification section. [Generator](../../scripts/plates/WallPlates.lean) · [Plates and methods](../figures/walls/README.md) · [Article verification](../walls.md#28-verification)

## Plates 11–15

I independently computed with four integer coefficients in
$\mathbb Z[X]/(1+X+X^2+X^3+X^4)$ and compared the results with the
SVG points, letter colors and survivor rows.

- **11. Physical and internal projections.** Exact enumeration of the shifted windows gives 106 distinct points in the closed disk of radius $\sqrt{28}$. Their weights and coordinates agree in both panels. The marked edge runs from $e_3+e_4$ to $e_0+e_3+e_4$. The 5,545-letter witness has every turn active at radius $11/5$ from the coded source and reaches the coded endpoint. At the seed its largest squared disk test is $3+\varphi$, reached twice. The lower bound $2\varphi^{16}$ rounds up to 4,414 letters. [Word construction](referee-report-walls-star.md#independent-examples) · [Lower bound](walls-star-lower.md)
- **12. Critical cuts.** The schematic uses eight rows and eight columns, three marks, an intact column among the first four and five intact rows. Row zero reaches the intact column before its mark. The proof bounds the first leg by the distance to the cuts, then uses the intact column and rows to avoid forbidden outputs up to and including all intermediate letters. The uniform counting estimates give $JW|F|<n$ and $J(|A|+1)<N(N-n)$. [Routing and confinement](walls-portals.md) · [Uniform counts](walls-portal-count.md)
- **13. Paired tracks.** All four rendered masks agree character by character with exact closed-disk tests. The 18-letter $W_{31}$ advances by $4\varphi-6$ and the 24-letter $W_{323}$ advances by $6\varphi-10$ with wraparound. The gold site returns under both words after intermediate motion. The interval certificates give the same fixed endpoint for the entire opposite window and the full three-word menu gives the 24-letter grid bound. [Return certificates](../../TDCSG/Walls/PairedChordWords.lean) · [Track control](../../TDCSG/Walls/PairedChordTrack.lean)
- **14. Plane residual.** With the same displayed vertices $p,q$ as in plate 11, the examples use $u=\zeta/4$ and $v=\zeta^4/4$. The three nearest vertices are uniquely $p,q,q$. The samples have norm at most three, so all competitors within $1/4$ lie in the enumerated disk of radius eight. The one-site picture summarizes a Borel orbit label and the two-site picture summarizes a mean and a scaled difference. [One-site fold](walls-plane-fold.md) · [Ordered pair](walls-plane-pair.md)
- **15. Erasure code.** Logical basis order is $0011,0101,0110$ and each word is paired with its complement. Erasing register 1 places the singleton at register 2, 3 or 4 respectively. Each of the four erasure positions and both lost bits gives distinct logical equality patterns. The sharp free-placement result gives dimensions four below $S$ and three at and above $S$. [Basis and coherent recovery](../../TDCSG/Walls/ErasureCodeQutrit.lean) · [Sharp dimension](../../TDCSG/Walls/ErasureBoundSharp.lean)

## Plates 1–4

The independent enumeration below checked the first four figures. The
smallest markers in plate 2 were resized for legibility and the innermost
ring's contrast was increased. The revised render was checked by a
second reader.

- **Word `ab`.** With $\alpha=\zeta^{-1}$, the first test has centre $-1$, and the second has centre $1$ or $-1+2\zeta$ according to the first answer. Away from the first circle, the second letter jumps precisely at equality on the appropriate branch. On the first circle the possible values from the two sides are $z,Bz$ and $Az,BAz$. The values with the same second action differ by injectivity. The mixed equality $Bz=Az$ is precluded by their different translations. Solving $BAz=z$ gives $z+1=2/(1+\alpha)$, of norm $2/\varphi<2$. Thus the entire first circle jumps, including intersections. The drawn traces use finite samples for rendering.
- **Nearest circles.** I independently enumerated the integer labels, calculated squared distances with the exact fifth-root cosine sums and tested both endpoints of each of the eight Fibonacci intervals. Each interval gave the same ten signed root labels in the rescaled coordinates. The drawn rings use the original relative displacements on a single linear scale. The all-budget statement follows from the [switch minimum theorem](walls-switch.md).
- **Patch stabilization.** For scale $3/2$ and observation radius eight, an independent enumeration used the five decagonal strip inequalities to decide the limiting set and the iterated coordinate recurrence for the finite budgets. The limiting count was 351. The stage counts through nine were 21, 431, 321, 351, 381, 351, 351, 351, 351 and 351. Checking the rational endpoints $3/5,5/8$ certified the entire tail from stage five. Accepted labels pass both endpoints and therefore the whole bracket by convexity. Each rejected label has a fixed linear witness, chosen using its signs at $\tau$, that fails both endpoints. The map $t\mapsto1/(1+t)$ preserves the bracket. For completeness of the search, Parseval bounds the coordinates by eight for $|P|\le12$ and $|P^*|\le5$. The candidate set had 2,551 labels. For the finite budgets at scale $3/2$, $|P^*(a)|\le 3\varphi<5$, and the limit obeys the same bound by eventual membership.
- **Returns.** The exact strip calculations gave 371 and 791 accepted labels in the radius-twelve observation disk, with 50 and zero boundary hits at scales 1 and $3/2$. There were one and 61 oriented five-offset occurrences with centres of norm at most ten. The radius-twelve disk contains the entire configuration at any tested centre because $|1-\zeta|<2$. The centre is itself accepted by convexity, since the offsets sum to zero. The counts concern occurrences of a finite configuration. The [repetition proof](walls-model.md) establishes the global patch criterion for the left family.

## Reproduction

The first four plate checks enumerated the first four integer coordinates from $-8$ to $8$, completing the fifth coordinate by requiring zero sum. Comparisons of squared norms and internal components used pairs of integer coefficients in $\mathbb Z[\varphi]$. All nine renders covered by this report were inspected at native size with `rsvg-convert`.

The generator imports only `Std`. It creates the output directory and writes only to fifteen fixed SVG paths under `notes/figures/walls`. The new SVGs use local shapes, clipping and markers, with references to fragments in the same image. Arithmetic decisions for finite examples are exact. Drawing coordinates are approximate. Global claims rely on their linked proofs.

From the repository root, run

```sh
lake env lean --run scripts/plates/WallPlates.lean
shasum -a 256 notes/figures/walls/*.svg
git diff --exit-code -- 'notes/figures/walls/*.svg'
```

| First four plates | SHA-256 on the review machine |
| --- | --- |
| `01-word.svg` | `5dd9ae1adafff7805fc26cbfaafdd865e59bd4be141f93d3f65d79513d489dc6` |
| `02-budget.svg` | `219a4bdf26ae3295356eb0d19ac27fbedc29be34462f0a9db18bdd88061709eb` |
| `03-window.svg` | `84bfe8ef2f8bd80d8ae56cf0b3534a6f83bd6688e2b657e06629fe8f1a699006` |
| `04-returns.svg` | `02c4354ace2350b9ce331e4358fc1a8a3de3510d5785bf09d50f8ab60dcd6f30` |

The hashes concern the pinned toolchain on the review platform. The generator uses ordinary floating-point coordinates for drawing and exact arithmetic for the finite classifications. The formal verification reports cover the global proofs. [First wall review](referee-report-walls-first.md) · [Orbit review](referee-report-walls-orbit.md) · [Decagon review](referee-report-walls-decagon.md)
