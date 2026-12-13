# Referee report on the exterior wall plates

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The four figures accurately represent their stated examples. The pinned Lean generator reproduced the original SVGs byte for byte. The smallest markers in plate 2 were crowded and its innermost ring needed more contrast. I adjusted the marker sizes and the last ring's color, regenerated the plate and checked the new render. The other three SVGs kept their original hashes. [Generator](../../scripts/WallPlates.lean) · [Plates and methods](../figures/walls/README.md)

## Mathematical checks

- **Word `ab`.** With $\alpha=\zeta^{-1}$, the first test has centre $-1$, and the second has centre $1$ or $-1+2\zeta$ according to the first answer. Away from the first circle, the second letter jumps precisely at equality on the appropriate branch. On the first circle the possible values from the two sides are $z,Bz$ and $Az,BAz$. The values with the same second action differ by injectivity. The mixed equality $Bz=Az$ is precluded by their different translations. Solving $BAz=z$ gives $z+1=2/(1+\alpha)$, of norm $2/\varphi<2$. Thus the entire first circle jumps, including intersections. The drawn traces use finite samples for rendering.
- **Nearest circles.** I independently enumerated the integer labels, calculated squared distances with the exact fifth-root cosine sums and tested both endpoints of each of the eight Fibonacci intervals. Each interval gave the same ten signed root labels in the rescaled coordinates. The drawn rings use the original relative displacements on a single linear scale. The all-budget statement follows from the [switch minimum theorem](walls-switch.md).
- **Patch stabilization.** For scale $3/2$ and observation radius eight, an independent enumeration used the five decagonal strip inequalities to decide the limiting set and the iterated coordinate recurrence for the finite budgets. The limiting count was 351. The stage counts through nine were 21, 431, 321, 351, 381, 351, 351, 351, 351 and 351. Checking the rational endpoints $3/5,5/8$ certified the entire tail from stage five. Accepted labels pass both endpoints and therefore the whole bracket by convexity. Each rejected label has a fixed linear witness, chosen using its signs at $\tau$, that fails both endpoints. The map $t\mapsto1/(1+t)$ preserves the bracket. For completeness of the search, Parseval bounds the coordinates by eight for $|P|\le12$ and $|P^*|\le5$. The candidate set had 2,551 labels. For the finite budgets at scale $3/2$, $|P^*(a)|\le 3\varphi<5$, and the limit obeys the same bound by eventual membership.
- **Returns.** The exact strip calculations gave 371 and 791 accepted labels in the radius-twelve observation disk, with 50 and zero boundary hits at scales 1 and $3/2$. There were one and 61 oriented five-offset occurrences with centres of norm at most ten. The radius-twelve disk contains the entire configuration at any tested centre because $|1-\zeta|<2$. The centre is itself accepted by convexity, since the offsets sum to zero. The counts concern occurrences of a finite configuration. The [repetition proof](walls-model.md) establishes the global patch criterion for the left family.

## Reproduction

I checked a separate enumeration over the first four integer coordinates from $-8$ to $8$, completing the fifth coordinate by requiring zero sum. Comparisons of squared norms and internal components used pairs of integer coefficients representing numbers in $\mathbb Z[\varphi]$. The four plate renders produced by `rsvg-convert` were inspected at their native size. A second reader inspected the revised plate 2 render.

From the repository root, run

```sh
lean --run scripts/WallPlates.lean
shasum -a 256 notes/figures/walls/*.svg
git diff --exit-code -- 'notes/figures/walls/*.svg'
```

| Plate | SHA-256 on the review machine |
| --- | --- |
| `01-word.svg` | `5dd9ae1adafff7805fc26cbfaafdd865e59bd4be141f93d3f65d79513d489dc6` |
| `02-budget.svg` | `219a4bdf26ae3295356eb0d19ac27fbedc29be34462f0a9db18bdd88061709eb` |
| `03-window.svg` | `84bfe8ef2f8bd80d8ae56cf0b3534a6f83bd6688e2b657e06629fe8f1a699006` |
| `04-returns.svg` | `02c4354ace2350b9ce331e4358fc1a8a3de3510d5785bf09d50f8ab60dcd6f30` |

The hashes concern the pinned toolchain on the review platform. The generator uses ordinary floating-point coordinates for drawing and exact arithmetic for the finite classifications. The formal verification reports cover the global proofs. [First wall review](referee-report-walls-first.md) · [Orbit review](referee-report-walls-orbit.md) · [Decagon review](referee-report-walls-decagon.md)
