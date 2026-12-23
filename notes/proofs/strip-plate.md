# Three affine strips with a shared qubit

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

![Three affine strip geometries on the same axes, with their exact cut menus and a diagram of the nine swapped rank profiles](../figures/tiling/strip-plate.svg)

## Three placements on one lattice

Each placement has four bits ($m=4$) and sixteen distinct sites.
In the ordinary strip, link $i$ runs from $(-i-1,0)$ to $(i+1,\mathbf{1}_{i<6})$ for
$i=0,\ldots,7$. Bit $j$ uses links $j$ and $j+4$. The swapped strip
exchanges positive endpoints within $(0,1)$, $(2,3)$, $(4,5)$ and
$(6,7)$ while keeping every site in place. The raised strip uses the
ordinary grouping and moves $(7,0)$ to $(7,1)$. There are six sites
off the baseline in the ordinary and swapped strips and seven in
the raised strip. [Geometry](../../TDCSG/Tensor/StripLabelsGeometry.lean)
· [Relabelling](../../TDCSG/Tensor/StripLabelsMenu.lean)

Cut $r$ takes $y-x/(2r+1)>1/2$ as its upper side. Each displayed cut
strictly splits every link. A bit is 1 exactly when its two links
put opposite endpoint labels above the line. The shaded word cells
give the exact affine menus, in cut order. Dashes mark words absent from
the entire menu.

| Placement | Cut indices | Exact menu |
|---|---|---|
| Ordinary | 0 through 6 | `0000`, `1000`, `1100`, `1110`, `1111`, `0111`, `0011` |
| Swapped | 0, 2, 4, 6 | `0000`, `1100`, `1111`, `0011` |
| Raised | 0 through 7 | `0000`, `1000`, `1100`, `1110`, `1111`, `0111`, `0011`, `0001` |

All three plots show cut 2 with the same physical scale on both axes.
The raised plot also shows cut 7 and marks the former position of
its lifted site with an open circle. The eight-row menu and its strict
witnesses persist under sufficiently small independent perturbations
of the raised placement. Any affine placement with eight distinct
rows at width four needs at least seven sites off any given line.
[Strict witnesses and off-line bound](../../TDCSG/Tensor/StripLabelsGeometry.lean)
· [Downstream checks](../../scripts/plates/StripPlate.lean)

## Rank readings and the shared code

For a hidden product term indexed by a binary word $u$, a physical cut
with row $v$ has matrix rank $4^d$, where $d$ is the number of differing
bits between $u$ and $v$. Its **profile** collects those ranks over all
admissible labelled affine cuts of the placement. In the swapped strip
the two bits of each pair have the same value in every admissible row.
Thus the rank depends only on the weights $a=u_0+u_1$ and $b=u_2+u_3$.
Cuts 0 and 2 have mismatch counts $d_0=a+b$ and $d_2=2-a+b$.
These two counts determine both weights. Each weight takes values 0, 1
and 2, so the diagram has nine classes. Within each pair, weight 1
hides the location of the 1. All sixteen words remain distinct in the
ordinary and raised profiles, and cuts 0 through 3 distinguish them.
[Rank formula](../../TDCSG/Tensor/CutSynthesisRank.lean)
· [Rank profiles](../../TDCSG/Tensor/StripLabelsRank.lean)

The exact minimum numbers of reads selected in advance to identify a
profile are four, two and four. The lower bounds quantify over all
admissible affine cuts. In the swapped case the two reads identify a
profile even when several words produce it. No number of reads
identifies all the hidden words in that strip.
[Minimum number of reads](../../TDCSG/Tensor/StripLabelsCost.lean)
· [Downstream thresholds](../../scripts/plates/StripPlate.lean)

The logical dimension is $k=2$. The two basis vectors use normalized sums of complementary
pairs $\{0000,1111\}$ and $\{1100,0011\}$. These four common words have
even cut indices. In all three placements the same encoder corrects
every known single-bit erasure. For this encoder a known erasure is
recoverable exactly when its size is at most one. The erasure statement
is about the code, while the rank counts concern the sixteen hidden
product terms of the crossing identity.
[Shared encoder and recovery](../../TDCSG/Tensor/StripLabels.lean)

## Reproduce

The script imports `TDCSG` and checks the integer endpoints, strict cut
signs, displayed ranks, exact menus, profile counts and read budgets.
The renderer uses floating-point screen coordinates. The check compares
the generated SVG byte for byte.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true --run scripts/plates/StripPlate.lean --plate
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true --run scripts/plates/StripPlate.lean --check
```
