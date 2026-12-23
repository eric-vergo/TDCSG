# Written proofs and referee reports

Authors: Eric Vergo, Claude Opus 5.6

**How the files are named.**

- `NAME.md` is a written proof or an account of a Lean proof. The start of the name gives the topic,
  see the table below.
- `referee-report-NAME.md` is a report on it. A report may cover several notes and is then named after
  a common subject; `referee-report-thread1.md`, for example, covers the notes on Theorem 1 and on
  boundary contact. The referees are models: this implies neither independent authorship nor human
  peer review.
- `NAME-synthesis.md` compares the results of one round of research, and `NAME-plate.md` or
  `NAME-plates.md` explains a picture.
- `*-roots.txt` and `*-scripts.txt` list the Lean declarations and the scripts that a report checked.

A report describes the commit it names. In commits older than the folders of
[`scripts/`](../../scripts/README.md), a script `scripts/TOPIC/NAME.lean` is `scripts/NAME.lean`.

## The proofs behind the main results

| Result | Proof | Report |
|---|---|---|
| The group for fifths is finite below √(3+φ) | [pentagrid proof](sharp-lower-bound-n5-pentagrid.md) | [Sections 1–3](referee-report-sharp-lower-bound-n5-pentagrid.md), [conclusion](referee-report-sharp-lower-bound-n5-pentagrid-conclusion.md) |
| It is infinite from √(3+φ) on | [order 5](critical-radius-n5.md) | [report](referee-report-critical-radius-n5.md) |
| Infinite groups for orders 8, 10 and 12 | [order 8](critical-radius-n8.md), [order 10](critical-radius-n10.md), [order 12](critical-radius-n12.md) | [orders 8 and 12](referee-report-critical-radius-n8-n12.md), [order 10](referee-report-critical-radius-n10.md) |
| Finite groups for orders 8, 10 and 12 | [coordinate barriers](../coordinate-barriers.md) | in Lean |
| Orders 1, 2, 3, 4 and 6 are always finite | [the converse of Theorem 1](theorem1-converse.md) | [report](referee-report-thread1.md) |
| Orbits at the smallest radius where they are infinite | [boundary contact](boundary-contact.md) | [report](referee-report-thread1.md) |
| Elements of infinite order | [infinite order](infinite-order.md) | [report](referee-report-infinite-order.md) |
| Bounds for order 7 | [lower](seven-frontier.md), [upper](critical-rotation-centres.md) | [upper bound](referee-report-rotation-centres.md); both in Lean |
| Invariant real-analytic functions | [analytic radius](analytic-radius.md) | [report](referee-report-thread6.md) |

## Topics

| Names | Topic | Lean |
|---|---|---|
| `critical-*` | Critical radii at orders 5, 8, 10 and 12, order seven, frames and walks at the threshold | [`TDCSG/CriticalRadius/`](../../TDCSG/CriticalRadius) |
| `sharp-*` | Earlier reductions of the lower bounds to windows at the critical radius, and the fivefold proof | [`TDCSG/CriticalRadius/Five/`](../../TDCSG/CriticalRadius/Five) |
| `supercritical-*` | When every orbit is infinite or dense; mixed orders | [`TDCSG/Supercritical/`](../../TDCSG/Supercritical) |
| `continuation-*` | Where a prescribed motion extends | [`TDCSG/Continuation/`](../../TDCSG/Continuation) |
| `holonomy-*` | Continuation of analytic germs, loops and sampling | [`TDCSG/Continuation/`](../../TDCSG/Continuation) |
| `suspension-*` | Square-tiled surfaces from disk returns | [`TDCSG/Suspension/`](../../TDCSG/Suspension) |
| `tensor-*` | Cut ranks and detectors | [`TDCSG/Tensor/`](../../TDCSG/Tensor) |
| `walls-*` | Turns outside the disks, circles of discontinuity, tilings and what a boundary records | [`TDCSG/Walls/`](../../TDCSG/Walls) |
| `physics-*` | Quasicrystals, spin, quantum records and spectra | [`TDCSG/Physics/`](../../TDCSG/Physics) |
| `smoothing-*` | Turns whose angle varies smoothly | [`TDCSG/Smoothing/`](../../TDCSG/Smoothing) |

The other names belong to the topics around tensors, tilings and codes (`capacity-*`, `cut-*`,
`growth-*`, `pattern-*`, `star-*`, `switch-*`, in [`TDCSG/Tensor/`](../../TDCSG/Tensor) and
[`TDCSG/Tiling/`](../../TDCSG/Tiling)) and to observations on the rim and arithmetic sampling
(`rim-*`, `mahler-*`, `resolution-*`, `phase-*`, in [`TDCSG/Walls/`](../../TDCSG/Walls),
[`TDCSG/Smoothing/`](../../TDCSG/Smoothing) and [`TDCSG/Continuation/`](../../TDCSG/Continuation)).
Most notes link the Lean files they are about.
