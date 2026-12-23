# The sharp radius for the fivefold Penrose annulus

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The orbit from zero under two equal order-five disks centred at $\pm 1$
contains all 312 prescribed targets exactly when
$r \ge R = \sqrt{14753 - 9114\varphi}$ for closed moves, and when $r > R$
for strict moves. The targets use the shift-one Penrose window and the
annulus $13 < |q| \le 22$ in the chart $q = \varphi^6 x/(1-\zeta)$.
Hearn and collaborators report quasicrystal patterns beyond the critical
radius. The threshold here concerns this fixed finite crop.
[Bridges paper, p. 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8) ·
[Marker annuli](walls-marker-annuli.md)

## Lean proof

`annulusTargets_length`, `annulusTargets_nodup` and `annulusTargets_penrose`
verify the count, distinctness and membership tests for the explicit list.
A breadth-first search starts one front at zero and one at each target.
When two fronts in different components meet, their predecessor paths
and the crossing turn give a link. The search joins all targets in six
layers and visits 16,470 addresses. After orienting the tree away from
zero, its 312 links use 1,694 signed turns in total. The longest link
uses 12 turns. A route from zero can concatenate several links.
[Tree data](../../TDCSG/Walls/TargetTreeData.lean)

Lean replays every link with the exact cyclotomic disk test at squared
radius $R^2$ and checks its endpoint. The proof translates each signed
step to the corresponding physical permutation on its closed disk.
Induction over the tree puts every listed target in the orbit of zero
at $R$. The pin $(-3,6,8,4)$ belongs to the list and forces the lower
bound in both conventions. The two exact criteria are
`annulusTargets_mem_orbit_iff` and `annulusTargets_mem_strictOrbit_iff`.
[Replay](../../TDCSG/Walls/TargetTreeReplay.lean) ·
[Pin threshold](../../TDCSG/Walls/PinGerm.lean) ·
[Annulus theorems](../../TDCSG/Walls/TargetTree.lean)

## Reproduction

The executable regenerates the links, compares the sorted target list
against `targetCrop 22` filtered outside the closed radius-13 chart disk,
and checks the alphabet, word counts and replay. Crop enumeration is
checked by the executable. The kernel checks the list properties and
the reachability theorems for the stored data.
[Lean executable](../../scripts/walls/TargetTree.lean)

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build +TDCSG.Walls.TargetTree
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/walls/TargetTree.lean --check
```
