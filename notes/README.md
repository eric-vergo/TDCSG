# Research notes

Authors: Eric Vergo, Claude Opus 5.6

The notes hold the research behind the [site](https://eric-vergo.github.io/TDCSG/) and much that is
not on it. A note may contain proofs, computations and conjectures side by side. [Results and their
status](results.md) says which claims are proved in Lean, proved on paper, computed or open.

| Folder | Contents |
|---|---|
| here | The main notes, one per theme |
| [`proofs/`](proofs/README.md) | Written proofs and the referee reports on them |
| [`critical-radius/`](#the-critical-radius) | Orbits and walks at and near the critical radius, mostly about whether it is algebraic |
| [`order-seven/`](#order-seven) | Turns by a seventh |
| [`computations/`](#computations) | Computed data that is not a proof |
| [`figures/`](#plates) | Plates in SVG and guides to them, drawn by [`scripts/plates/`](../scripts/README.md) and some topic scripts |
| [`review/`](#reviews) | Reviews of the whole programme |
| [`planning/`](#planning) | Open questions, plans and the working papers of the research agents |

## Start here

- [Results and their status](results.md)
- [Two-disk compound symmetry groups: research overview](overview.md)
- [What two rotating disks can tell us about mathematics](mathematics-review.md)
- [The critical radius of two-disk compound symmetry groups for n = 5, 8, 10, 12](open-problem-critical-radius.md)

## Themes

- [When every two-disk orbit becomes dense](supercritical-radii.md)
- [Simple generators, their mirror lines and the half step](half-steps.md)
- [Coordinate barriers for orders 8, 10, and 12](coordinate-barriers.md)
- [The critical radius as a percolation threshold](percolation.md)
- [The arithmetic of two-disk systems](arithmetic.md)
- [Two-disk compound symmetry as a model of analytic continuation](analytic-continuation.md)
- [Algebraic continuation of two disk rotations](algebraic-continuation.md)
- [What algebra does analytic continuation preserve?](holonomy.md)
- [A tensor test for disk continuation](continuation-tensors.md)
- [Cut tensors on finite orbit windows](orbit-tensors.md)
- [Square-tiled returns at the critical radius of two disk rotations](suspension.md)
- [Dense forward orbits of radial twists](smoothing.md)
- [Exterior disk rotations and decagonal patterns of discontinuity circles](walls.md)
- [What survives a disk rotation? Quasicrystals, quantum records and spectra](physics.md)

## The orbit engine and its certificates

- [The exact orbit engine](engine.md)
- [Finiteness certificates from the exact engine](certificates.md)
- [Relative certificates at the critical radius, and float-free certified ranges](relative-certificates.md)

## The critical radius

**Slices and interval walks**

- [Critical heights affine in the radius](critical-radius/affine-height.md)
- [Boundary branches and critical line walks](critical-radius/boundary-branches.md)
- [Moving the endpoints of recurrent line walks](critical-radius/bridge-recurrence.md)
- [Degree bounds from positive slice width relations](critical-radius/height-degree.md)
- [Closed cycles and expansion of critical interval windows](critical-radius/interval-closed-cycles.md)
- [Cycle rank and critical interval windows](critical-radius/interval-cycle-rank.md)
- [Accumulation of transverse offsets for critical interval walks](critical-radius/interval-deformation.md)
- [Directed folds and rigidity of critical interval quotients](critical-radius/interval-folding.md)
- [Finite quotients and pruning for critical line walks](critical-radius/interval-pruning.md)
- [Saturation of interval cycle modules](critical-radius/interval-saturation.md)
- [Critical windows for finite translation graphs](critical-radius/interval-slices.md)
- [Critical widths and covered interval walks](critical-radius/interval-walks.md)
- [Compressing bounded transverse covers](critical-radius/transverse-compression.md)

**Drift, folded walks and lags**

- [Angular localization of infinite folded components](critical-radius/angular-localization.md)
- [The threshold for bounded coset prefixes](critical-radius/coset-threshold.md)
- [Drift, return spacing and folded potentials](critical-radius/critical-drift.md)
- [Critical switch trees and finite isolation](critical-radius/critical-tree-words.md)
- [Dense coset walks for matching disk orders](critical-radius/dense-coset-walks.md)
- [Folded potentials for matching disk rotations](critical-radius/folded-potentials.md)
- [Homothetic covers of switch walks](critical-radius/homothetic-walk.md)
- [Monomial rank tests on physical switch orbits](critical-radius/lag-rank.md)
- [Lag displacements of switch walks](critical-radius/lag-walks.md)
- [Long runs of directions in large-order folded walks](critical-radius/long-direction-runs.md)
- [Recurrent switch rays and branching](critical-radius/recurrent-rays.md)
- [Small difference prefixes and the critical radius](critical-radius/small-differences.md)
- [Sparse transitions on critical switch walks](critical-radius/sparse-labels.md)

**Shapes of orbit closures**

- [Smooth patches of a critical orbit](critical-radius/planar-core.md)
- [Return displacements, conformal measures and the planar component count](critical-radius/planar-forest.md)
- [Two ends and escape rates from positive-area returns](critical-radius/planar-jump.md)
- [Orbit closures from above and chains at a fixed radius](critical-radius/segment-chains.md)
- [Crossings and contacts in a finite union of segments](critical-radius/segment-crossings.md)
- [Segments and uniformly wide split cubes](critical-radius/segment-cubes.md)
- [Localizing critical rays at split contacts](critical-radius/split-detours.md)
- [Finite disk covers of translated polytopes](critical-radius/split-faces.md)
- [Bridges between strict components at the critical radius](critical-radius/strict-bridges.md)
- [Minimal strict orbits with interior](critical-radius/strict-regions.md)
- [Segments and open classes of strict orbit closures](critical-radius/strict-thickening.md)
- [Thin annuli and gaps below the critical radius](critical-radius/thin-annulus.md)
- [Directions and word counts for thin split cubes](critical-radius/thin-cube-directions.md)
- [Word cubes at the critical radius](critical-radius/word-cubes.md)

**Isolation, frames and disk widths**

- [Persistence under unequal inward velocities](critical-radius/inward-velocities.md)
- [Radii with finitely isolated points](critical-radius/isolation-radii.md)
- [Local periods, reflections and algebraic chords](critical-radius/local-periods.md)
- [A polynomial error bound for the frame thresholds](critical-radius/polynomial-convergence.md)
- [Positive returns and critical-radius algebraicity](critical-radius/positive-returns.md)
- [Spin returns, reflected seeds and chords](critical-radius/spin-chords.md)
- [Spin lifts and the two-disk family](critical-radius/spin-family.md)
- [Strip persistence and critical-radius algebraicity](critical-radius/strip-persistence.md)
- [A unique pulled-back boundary center](critical-radius/unique-boundary.md)
- [Boundary widths and their fields at the critical radius](critical-radius/width-contacts.md)
- [Independence of translated circle widths](critical-radius/width-independence.md)

**Large orders**

- [A sixth-order upper bound from long lens returns](critical-radius/long-lens-returns.md)

## Order seven

- [The order-seven candidate radius](order-seven/seven-candidate.md)
- [A strict upper bound for the order-seven critical radius](order-seven/seven-close-pair.md)
- [First-return tests for the order-seven lower bound](order-seven/seven-induction.md)
- [Infinite order-seven orbit closures avoid the critical crossings](order-seven/seven-tip.md)
- [The order-seven two-coset threshold](order-seven/seven-two-cosets.md)
- [An infinite order-seven orbit at the candidate radius](order-seven/seven-upper.md)

## Computations

- [Two-disk compound symmetry groups: experiments](computations/experiments.md)
- [The group inside the continuation gap](computations/gap-structure.md)
- [The large-n entries of the critical-radius table](computations/large-n-table.md)
- [The rank conjecture: exact threshold sequences for n = 7, 9, 11, 13](computations/rank-conjecture.md)
- [Referee report: gap structure, rank conjecture and large-n table](computations/referee-report-engine-campaign.md)

## Plates

- [Disk orbits in paired plates](figures/physics/README.md)
- [Walls and disk words in nineteen paired plates](figures/walls/README.md)
- [Two-disk radii in three paired plates](figures/radii/README.md)
- The plates in `figures/smoothing/` and `figures/tiling/` are explained in the notes that show them.

## Literature

- [Prior work on critical radii of two-disk groups](literature-critical-radii.md)
- [Independent check of the literature behind the critical-radii paper](literature-check.md)
- [Density above the last finite orbit](supercritical-literature.md)
- [Where disk continuation fits in the literature](continuation-literature.md)

## Reviews

The [mathematics review](mathematics-review.md) is the entry to all but the last of these.

- [Which motions extend, and what a return can tell us](review/continuation.md)
- [Dynamics, spin, entropy and clocks](review/dynamics.md)
- [What the disk observations determine](review/information.md)
- [Inverse estimates for translation masks and exponential sums](review/inversion.md)
- [Two disks and three thresholds](review/radii.md)
- [Independent review of the mathematics survey](review/referee-analysis.md)
- [Independent review of sampling, analytic charts and occupation](review/referee-data.md)
- [Read-only appendix on unfinished work](review/unfinished.md)
- [Quasicrystals, boundary observations and square-tiled returns](review/windows.md)
- [Review of the codex/holonomy research branch](review/claude-review-2026-12-18.md), a dated review of commit `17506d2d`

## Writing the site

- [Storyboards for the blueprint](storyboards.md)
- [How a chapter is written](chapter-style.md)
- [Ideas for later](later.md)

## Planning

- [TDCSG agent ledger](planning/agent-ledger.md)
- [Research directions for algebraic continuation](planning/continuation-directions.md)
- [Analytic continuation, disk motions and holonomy](planning/holonomy-plan.md)
- [Ideas for later rounds](planning/ideas.md)
- [Questions after the disk experiments](planning/physics-directions.md)
- [Routing two-disk research](planning/research-agents.md)
- [Two-disk research brief](planning/research-brief.md)
- [What geometry and information can two disk rotations carry?](planning/research-map.md)
- [From disk returns to suspension surfaces](planning/suspension-plan.md)
- [A sharp loss radius from a deleted decagon vertex](planning/zoom-memory-contact-audit.md)
