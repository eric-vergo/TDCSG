# Scripts

Authors: Eric Vergo, Claude Opus 5.6

The files at the top are the tools of the build and of the
[site](https://eric-vergo.github.io/TDCSG/). The folders hold exact experiments, searches and tests of
the library. The scripts are in no Lake target, so `lake build` does not check them.

## Tools

| File | Purpose |
|---|---|
| `get-mathlib-cache.sh` | Fetches the Mathlib modules that this project imports, already compiled |
| `check-comparator-negative.sh` | Spoils the independent challenge in two ways and requires Comparator to reject both |
| `publication.py`, `test-publication.py` | Builds the site for release and verifies the record of its kernel replay; the tests of this |
| `check-pages.py` | Checks the pages of the rendered site: figures, links, notices and, with `--release`, the replay |
| `check-book.py` | Checks the layout, printing and contrast of the site in a browser |
| `check-search.py` | Checks the search of the site in a browser |
| `check-motion.py`, `site_motion.py`, `site_scenes.py`, `test_site_motion.py` | Checks the animations and films of the site in a browser; its two parts and the tests |
| `check-engines.py` | The same checks in Firefox and WebKit |
| `CheckProseNames.lean` | Requires every name in code type in the site's prose to exist |
| `FrameWords.lean` | Searches for words with given properties in the figure of the two frames |
| `UsePILean.lean` | Builds against another commit of PILean |

[`blueprint/README.md`](../blueprint/README.md) says when to run the checks of the site.

## Experiments and tests

| Folder | Topic | Library |
|---|---|---|
| `critical-radius/` | Critical radii, walks at the threshold, order seven | [`TDCSG/CriticalRadius/`](../TDCSG/CriticalRadius), [`TDCSG/Supercritical/`](../TDCSG/Supercritical) |
| `continuation/` | Continuation of motions and germs, arithmetic sampling | [`TDCSG/Continuation/`](../TDCSG/Continuation) |
| `smoothing/` | Turns with a smooth edge | [`TDCSG/Smoothing/`](../TDCSG/Smoothing) |
| `walls/` | Turns outside the disks, orbits as tilings, records at a boundary | [`TDCSG/Walls/`](../TDCSG/Walls) |
| `tiling/` | Tilings, patterns and codes | [`TDCSG/Tiling/`](../TDCSG/Tiling) |
| `tensor/` | Cut ranks and capacities | [`TDCSG/Tensor/`](../TDCSG/Tensor) |
| `physics/` | Spin, quantum records and spectra | [`TDCSG/Physics/`](../TDCSG/Physics) |
| `reviews/` | Independent checks written for the [referee reports](../notes/proofs/README.md) | several |
| `plates/` | Generators of the plates in [`notes/figures/`](../notes/README.md#plates) | several |
| `infinite-order/` | Search and checks for elements of infinite order (Python, C++) | [`TDCSG/InfiniteOrder/`](../TDCSG/InfiniteOrder) |
| `half-step/` | Mirror lines and the half step of a simple generator (C++) | [`TDCSG/HalfStep.lean`](../TDCSG/HalfStep.lean) |
| `percolation/` | Cluster computations of the [percolation note](../notes/percolation.md) (Python, C++), with their output in `data/` | none |

A script has the name of the module it tests, when there is one: `walls/CutDescent.lean` tests
`TDCSG/Walls/CutDescent.lean`. No two scripts have the same name. The opening comment of a script says
what it does. Run it from the root of the repository, after `lake build`:

```sh
lake env lean scripts/walls/CutDescent.lean                    # a file of theorems
lake env lean --run scripts/plates/SwitchPlate.lean --check    # a program
```

With `--check` a plate generator compares the committed picture with a fresh one. `--plate`, or no
argument in some generators, writes the picture. `PhysicsPlates.lean`, `RadiusPlates.lean` and
`WallPlates.lean` take no argument and always write.
