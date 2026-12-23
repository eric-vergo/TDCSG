# One fivefold path and four matched erasures

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

![Four fivefold return patterns beside the matched erasure comparisons](../figures/tiling/capacity.svg)

The first 32 returns of the phase-zero fivefold chord at the first radius
contain all ten common-table rows at taps $0,5,10,15,20$. Read each return
as zero for five turns or one for six. The four illustrated patterns use
the starts below. Each small plot overlays its five tapped excursions in
the same physical coordinates, joining successive turn endpoints with
straight lines. Lean checks the disk word and every vertex in the exact
cyclotomic embedding. The SVG rounds those coordinates for display.
[`path_valid`, `actual_word`, `actual_vertex`, `golden_table`](../../scripts/plates/CapacityPlate.lean)

| Logical input | Common-table rows | Starts | Sampled words |
|---|---|---|---|
| $\lvert 0\rangle$ | 0 and 5 | 0 and 1 | `00000` and `11111` |
| $\lvert 1\rangle$ | 2 and 7 | 3 and 2 | `11000` and `00111` |

Prepare each pair coherently with the same amplitude $1/\sqrt2$. The
largest logical dimension on this common-table support with exact recovery
of every known singleton loss is two. The path supplies the sampled words.
The preparation and erasure act on a five-qubit register.
[`encoder_data`, `optimal`](../../scripts/plates/CapacityPlate.lean)
[Common table](pattern-synthesis.md) · [Capacity theorem](pattern-capacity.md)

The recovering pairs $\{2,3\}$ and $\{2,4\}$ leave a site in each block and
hit only the second block. Erasing $\{0,1\}$ instead makes survivor words
collide across logical inputs. The erased register has the same density
matrix for both logical basis inputs, but its $00,11$ entry takes values
$+1/2$ and $-1/2$ on the equal superpositions with opposite relative signs.
Erasing $\{0,2\}$ reveals the basis input through parity. The lost words
are $00,11$ for logical zero and $10,01$ for logical one.
[`matched`, `displayed_projections`, `phase_01_basis`, `phase_01_signs`, `basis_02_parity`](../../scripts/plates/CapacityPlate.lean)

Separation counts steps in the linear tap order. The comparisons match
at one and two register steps respectively, equivalent to five and ten
return indices. Planar distances and tile adjacency are outside the
erasure test. The finite replay uses legal closed-disk turns at criticality.

## Reproduce

From the repository root, regenerate the SVG and compare it byte for byte.
Each run prints the axioms of the displayed certificates.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean --run scripts/plates/CapacityPlate.lean --plate
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean --run scripts/plates/CapacityPlate.lean --check
```
