# On the Critical Radii of Two-Disk Compound Symmetry Groups

Draw two closed disks of radius *r* in the plane, one centered at −1 and one at 1. A move turns
everything inside one disk clockwise by an *n*th of a full turn and leaves the rest of the plane where
it is. All rearrangements that moves can make form the *compound symmetry group*. For small disks it is
finite. The *critical radius* is the greatest lower bound of the radii at which it is infinite.

We write $GG_n(r)$ for the group and $r_c(n)$ for the critical radius.

**For turns by a fifth, the group is finite if and only if $r<\sqrt{3+\varphi}\approx2.149$, where
$\varphi=(1+\sqrt5)/2$ is the golden ratio.** So $r_c(5)=\sqrt{3+\varphi}$. This is proved in Lean 4, a
language in which a computer checks every step of a proof:

```lean
theorem finite_GG_five_iff (r : ℝ) : Finite (GG 5 5 r r) ↔ r < √(3 + φ)
theorem criticalRadius_five : criticalRadius 5 = √(3 + φ)
```

[**Read the illustrated proof on the site**](https://eric-vergo.github.io/TDCSG/) ·
[Lean proof](TDCSG/CriticalRadius/Five.lean) ·
[Written proof](notes/proofs/sharp-lower-bound-n5-pentagrid.md) ·
[Statement from first principles](Comparator/FiveDisk/Challenge.lean)

The groups were introduced by R. A. Hearn, W. Kretschmer, T. Rokicki, B. Streeter and E. Vergo in
[*Two-Disk Compound Symmetry Groups*](https://arxiv.org/abs/2302.12950) (2023). The question comes from
circle puzzles; see [Credits](#credits).

## Results

The chapter links lead to the site, which explains each result and says where its proof was checked.
[`notes/results.md`](notes/results.md) is the full list, with theorem names, bounds and reports.

### Proved in Lean

- **The exact critical radii of four orders.**

  | order $n$ | $r_c(n)$ | on the site | in Lean |
  |---|---|---|---|
  | 5 | $\sqrt{3+\varphi}\approx2.148961$ | [Chapters 1](https://eric-vergo.github.io/TDCSG/Two-disks/) to [5](https://eric-vergo.github.io/TDCSG/Boxed-in/) | [`criticalRadius_five`](TDCSG/CriticalRadius/Five.lean) |
  | 8 | $\sqrt{10-5\sqrt2}\approx1.711412$ | Chapters [6](https://eric-vergo.github.io/TDCSG/Infinite-orbits-for-eighths___-tenths-and-twelfths/) and [7](https://eric-vergo.github.io/TDCSG/Walls-again/) | [`criticalRadius_eight`](TDCSG/CriticalRadius/Statements.lean) |
  | 10 | $\sqrt{4-\varphi}\approx1.543362$ | the same | [`criticalRadius_ten`](TDCSG/CriticalRadius/Statements.lean) |
  | 12 | $\sqrt{40-22\sqrt3}\approx1.376547$ | the same | [`criticalRadius_twelve`](TDCSG/CriticalRadius/Statements.lean) |

  For orders 1, 2, 3, 4 and 6 the group is finite at every radius ([`finite_GG`](TDCSG/Statements.lean)).
- **What happens at the critical radius.** For two equal disks of the same order, the group is
  infinite exactly when some point has infinitely many places. If it is infinite at some radius, it is
  already infinite at the critical radius, and there some point on a rim has infinitely many places.
  [Chapter 7](https://eric-vergo.github.io/TDCSG/Walls-again/) · [Lean](TDCSG/CriticalRadius/Attainment.lean)
- **Order 7 lies in a short interval:** $1.621<r_c(7)\le1.623576155884372$. The exact value is open.
  [Chapter 8](https://eric-vergo.github.io/TDCSG/What-else-is-known/#known-seven) ·
  Lean: [lower bound](TDCSG/CriticalRadius/SevenFrontier.lean),
  [upper bound](TDCSG/CriticalRadius/RotationCentresSeven.lean)
- **Large orders.** Put $g(n)=\sqrt{5-4\cos(2\pi/n)}$. Then $r_c(n)\ge g(n)$ for $n=5$ and all
  $n\ge7$, and $r_c(n)\le g(n)+272\,(2\sin(\pi/n))^4$ for $n\ge25$.
  [Chapter 8](https://eric-vergo.github.io/TDCSG/What-else-is-known/) ·
  Lean: [lower bound](TDCSG/CriticalRadius/LensBranch.lean)
  ([for which orders](TDCSG/CriticalRadius/Nonempty.lean)),
  [upper bound](TDCSG/CriticalRadius/UniformUpperBound.lean)
- **One list of moves that never brings every point back.** For turns by a fifth such an element exists
  exactly when $r\ge\sqrt{3+\varphi}$, and for every order 5 or at least 7 it exists in all large
  disks. [Chapter 8](https://eric-vergo.github.io/TDCSG/What-else-is-known/#known-infinite-order) ·
  [Lean](TDCSG/InfiniteOrder/Statements.lean)
- **A second threshold.** For fifths, every orbit in the two disks is infinite, and dense in them,
  exactly from $2\sqrt{4-\sqrt5}\approx2.656$ on. The threshold is known for every order 5 or at
  least 7. [Chapter 8](https://eric-vergo.github.io/TDCSG/What-else-is-known/#known-second) ·
  [Lean](TDCSG/Supercritical/Height.lean) · [Note](notes/supercritical-radii.md)

The library also has results on [continuing a motion along a path](notes/algebraic-continuation.md),
[analytic continuation](notes/holonomy.md), [surfaces](notes/suspension.md),
[turns with a smooth edge](notes/smoothing.md), [turns outside the disks](notes/walls.md), and
[quasicrystals and quantum records](notes/physics.md).

### Proved on paper, not in Lean

- As $n$ grows, $r_c(n)=1+\theta^2-\tfrac{7}{12}\theta^4+O(\theta^6)$ with $\theta=2\pi/n$.
  [Chapter 8](https://eric-vergo.github.io/TDCSG/What-else-is-known/) · [Written proof](notes/critical-radius/long-lens-returns.md)
- For $n=5$ and $n\ge7$, real-analytic functions on the two open disks that both turns leave unchanged
  are constant exactly when $r>\sec(\pi/n)$. [Written proof](notes/proofs/analytic-radius.md)

### Numerical, not proved

- For the other orders there are only the bounds above and computed values, from the table of the 2023
  paper. For ten large orders our exact searches found very large orbits next to those values.
  [Table](notes/computations/large-n-table.md)
- Above the critical radius, points seem to join into one infinite cluster per family.
  [Percolation note](notes/percolation.md)

Open problems are listed in [Chapter 8](https://eric-vergo.github.io/TDCSG/What-else-is-known/#known-open) of the site.

## Build

You need [elan](https://github.com/leanprover/elan), which installs the version of Lean named in
`lean-toolchain` (`v4.36.0`). In a checkout, run

```sh
bash scripts/get-mathlib-cache.sh   # fetch the imported Mathlib modules and their dependencies
lake build                          # the proof library, the orbit engine and the running examples
lake test                           # tests of the engine, of the figures' data and of the animations
```

The proof library needs only Mathlib, and the orbit engine uses core Lean alone. An exact orbit
computation: `.lake/build/bin/tdcsg-orbit orbit -n 5 --r2 closed-1/100`
([engine guide](notes/engine.md)).

**The site.** `lake build TDCSGBlueprint` and then `lake exe vbp build` write it to
`_out/site/html-multi/`; [`blueprint/README.md`](blueprint/README.md) gives the details. The site
uses these projects, each pinned to a commit in `lakefile.toml`: a
[fork of Verso Blueprint](https://github.com/eric-vergo/verso-blueprint) with the matching forks of
[Verso](https://github.com/eric-vergo/verso) and [SubVerso](https://github.com/eric-vergo/subverso),
and [PILean](https://github.com/eric-vergo/PILean), which draws the figures. The
[release workflow](.github/workflows/blueprint.yml) builds the modules the site imports, not the
research modules that the root `TDCSG` adds; `lake build` checks those.

Fifteen modules of `TDCSG/`, with examples, checks and further bounds, are imported by no other module
of the library, so `lake build` does not reach them, nor the modules that only they import. They are
built by name:

```sh
lake build TDCSG.Continuation.ClockClassificationComparison TDCSG.Continuation.ExitWalkExamples \
  TDCSG.Continuation.LoopGrowthCheck TDCSG.Continuation.ReturnResolventExamples \
  TDCSG.CriticalRadius.SegmentAction TDCSG.CriticalRadius.SegmentCollar \
  TDCSG.Physics.DyadicReturnExamples TDCSG.Physics.PhaseCompression \
  TDCSG.Smoothing.EdgeRecoveryCheck TDCSG.Smoothing.OuterEntryCheck \
  TDCSG.Smoothing.RandomExtremesCheck TDCSG.Smoothing.SignedCapCheck \
  TDCSG.Smoothing.TwistCrossoverCheck TDCSG.Supercritical.AllHeight \
  TDCSG.Supercritical.PolygonHeight
```

## Check the main theorem

In Lean there is no `sorry`, no `native_decide` and no added axiom: the theorems of `TDCSG` depend only
on `propext`, `Quot.sound` and `Classical.choice`. To see this for a theorem, put

```lean
import TDCSG.CriticalRadius.Five
#print axioms TDCSG.CriticalRadius.finite_GG_five_iff
```

into a file and run `lake env lean` on it.

### Check the main theorem independently

The [challenge](Comparator/FiveDisk/Challenge.lean) states the theorem from Mathlib alone, with none of
this project's definitions and with an intentional hole in place of the proof:

```lean
theorem FiveDisk.finite_iff (r : ℝ) : Finite (group r) ↔ r < radius
```

The [solution](Comparator/FiveDisk/Solution.lean) proves the same statement from the library. Lake
Comparator checks that the two statements and their definitions match and replays the solution with
Lean's kernel, allowing only the three axioms above. This needs Linux with bubblewrap and user
namespaces:

```sh
lake build
lake comparator --config Comparator/FiveDisk/comparator.json
bash scripts/check-comparator-negative.sh
```

Test the sandbox first: `bwrap --unshare-all --ro-bind / / /bin/true` must succeed. On Ubuntu 24.04 it
fails although bubblewrap is installed, because AppArmor withholds user namespaces. Put this profile,
the one the [release workflow](.github/workflows/blueprint.yml) loads, into a file `bwrap.profile`:

```text
abi <abi/4.0>,
include <tunables/global>
profile tdcs-bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,
}
```

and load it with `sudo apparmor_parser -r bwrap.profile`. That needs root, and it lets every program
use bubblewrap with user namespaces. The profile is gone after a restart, unless the file is in
`/etc/apparmor.d`.

`scripts/check-comparator-negative.sh` spoils the challenge in two ways, once `r < radius` becomes
`r ≤ radius` and once the radius changes, and succeeds only when Comparator rejects both. Every
published version of the site [records](https://eric-vergo.github.io/TDCSG/verification.json) the
commit and the Linux run that checked it.
[Chapter 9](https://eric-vergo.github.io/TDCSG/Verification/) says what the computer has checked and
what it has not.

## Map of the repository

| Path | Contents |
|---|---|
| `TDCSG/` | The proof library (Lean 4, Mathlib); the root module is `TDCSG.lean`, and compact statements of the general results are in `TDCSG/Statements.lean` |
| `TDCSG/Compound/` | Compound symmetry groups of a family of closed balls in a pseudometric space; `TDCSG.GG` is the two-disk instance |
| `TDCSG/CriticalRadius/Five.lean` | The fivefold theorem and its corollaries |
| `TDCSG/CriticalRadius/Five/` | Its proof: `Cyclotomic` (an exact model of ℤ[ζ₅]), `Chord` (the infinite orbit at the threshold), `Labels`, `Lens`, `Levels`, `Confinement` (finiteness below it) |
| `TDCSG/ForMathlib/` | General lemmas, some made for this project; the main proof uses those on bounded return times of dense cyclic subgroups and on walks crossing a cut through leaves |
| `TDCSG/CriticalRadius/` | Also the critical radius `TDCSG.criticalRadius n` and the exact critical radii for n = 8, 10, 12, stated in `Statements.lean` |
| `Comparator/FiveDisk/` | The challenge statement, its solution and the Comparator configuration |
| `blueprint/` | The blueprint site: one chapter module per chapter in `blueprint/TDCSGBlueprint/`, build instructions in [`blueprint/README.md`](blueprint/README.md) |
| `TDCSGFigures/` | The site's figures, drawn by [PILean](https://github.com/eric-vergo/PILean) from exact data (no Mathlib, no Verso); `figures/` is a small workspace that builds and previews them alone |
| `TDCSGExamples/` | The running examples as instances of the proof: the definitions that compute with exact numbers in `TDCSGFigures/Data/` agree with those of `TDCSG.Five` |
| `TDCSGCompute/` | The exact orbit engine and the `tdcsg-orbit` executable (core Lean, no Mathlib), including certificate generators and checkers; see [`notes/engine.md`](notes/engine.md) |
| `TDCSGTests/` | The test driver of `lake test`: the engine's self-test and tests of the data of the figures, the films and the animations |
| `scripts/` | Checks and tools of the site and the build at the top, exact experiments and tests of the library in folders by topic; see the [index](scripts/README.md) |
| `certificates/` | Small finiteness certificates and relative certificates, with their SHA-256 sums; formats in [`notes/certificates.md`](notes/certificates.md) and [`notes/relative-certificates.md`](notes/relative-certificates.md) |
| `notes/` | Research notes; see the [index](notes/README.md) |
| `notes/proofs/` | Written proofs and referee reports; see the [index](notes/proofs/README.md) |
| `paper/critical-radii/` | Draft of a paper on the critical radii |
| `.codex/agents/` | Role briefs of the research agents, by topic |

## Credits

*Turns by a fifth.* The number $\sqrt{3+\varphi}$ is R. A. Hearn's, and an argument that the group is
infinite there is Brandon Enright's, both from the thread
[Are the Gizmo Gears jumbling?](http://web.archive.org/web/20230429102335/https://twistypuzzles.com/forum/viewtopic.php?t=25752)
of the Twisty Puzzles forum, excerpted in D. Engel's
[Circle Puzzler's Manual, Part 2](https://www.puzzleatomic.com/circlemanpart2.pdf). The 2023 paper
proves that the group is infinite at this radius, and so do Jinny Wu's
[thesis](https://resolver.tudelft.nl/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948) and Google DeepMind's
[Lean formalization](https://github.com/google-deepmind/formal-papers-2023) of the paper. The proof
that the group is finite below it is new here, as far as our
[literature search](notes/literature-critical-radii.md) found.

*Orders 8, 10 and 12.* The 2023 paper gives the three values without proving that they are the critical
radii. The one for order 10 is Hearn's. The forum member benpuzzles posted the other two as candidates
([page 12](http://web.archive.org/web/20230429111335/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=550),
[page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600))
and announced a proof that the group of order 10 is infinite at its value
([page 14](http://web.archive.org/web/20240530071122/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=650)),
which we have not found in writing.

*Infinite groups and infinite orbits.* In 2022 the forum member will_57 called it open whether an
infinite group must have a point with infinitely many places
([page 11](http://web.archive.org/web/20230429111332/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=500)).

*Order 7.* On 3 October 2022 T. Rokicki posted a computation for the orbit of $0$ near the critical
radius
([page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)).

The side remarks of the site's chapters give the details.

## Licence and authors

The project uses the [Apache License 2.0](LICENSE). Eric Vergo, Claude (Anthropic), OpenAI GPT-6.2 Astra,
OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra are credited in the files they contributed to. The fivefold
proof is due to Eric Vergo and OpenAI GPT-6.2 Astra; the Authors lines of its Lean files, which give its
present organisation, name Eric Vergo, OpenAI GPT-6.2 Astra and Claude.
