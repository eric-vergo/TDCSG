# Building the fivefold blueprint

From the repository root, with the Lean version in `lean-toolchain`, run

```sh
lake build TDCSGBlueprint
lake exe vbp build
lake exe vbp check
python3 -m http.server --directory _out/site/html-multi 8000
```

Open [the local site](http://localhost:8000/). The source links under the figures and in the
Lean panels name the commit the checkout is at; on a tree with changes not yet committed they lead
to that commit's lines, so commit before building a site that others read.

The first command elaborates the
chapters and their linked Lean declarations. The generator writes a multipage
site, sidebar, searchable Lean panels, dependency graph and Project Stats page.
The Pages deployment serves the same directory under the repository prefix.

`lake exe vbp build` also replays the site's Lean declarations, with everything they depend on,
in the two kernel checkers of the Lean toolchain, `con-leche` and `con-ron` (in the toolchain's
`bin`). Green marks and fills appear only where both accepted; the Project Stats page shows each
checker's answer. An accepted export is recorded in the user's cache directory
(`verso-blueprint/kernel-replay-checkers.json`), and a later build of an identical export does
not run the checkers again. `lake exe vbp build --no-kernel-replay` skips the replay; the site
then shows no green and no page says "proved". The release check
(`scripts/check-pages.py --release`) requires an accepted replay that covers every node.

## Publication

The Pages job builds both Comparator modules in the checkout. It excludes them from
the proof cache. It requires a clean project and a clean Verso Blueprint checkout at
the revision in both Lake files, with the replay verifier. Use Python 3.11 or later
and the pinned Lean installation under Elan. For a local replay check, start with
no `_out/site/html-multi` and use a private temporary directory outside the project.

```sh
job=$(mktemp -d)
python3 -I -B scripts/publication.py build "$job/evidence"
python3 -I -B scripts/publication.py verify "$job/evidence"
```

The build requests current source checks and fresh acceptance by both kernels.
Keep `$job/evidence/record.json` in the trusted job. It binds the generator's digest
and fresh identifier to the checkout, manifest, toolchain, checker binaries and
the comparison of `FiveDisk.finite_iff` in `Comparator.FiveDisk.Challenge` and
`Comparator.FiveDisk.Solution`. Trust depends on the job and its inputs. A record
from the site cannot establish this result.

The job repeats verification on the upload directory after the page and animation
checks. The receipt covers the comparison inputs and the judgment pages for
Project Stats, Comparator and FiveDisk. The Linux sandbox comparison, its
`verification.json` record and the asset checks are separate. To exercise the
publication commands with synthetic pages and the pinned verifier, run
`python3 -I -B scripts/test-publication.py`.

## Blueprint modules

The entry point is `BlueprintMain.lean`. The chapter sequence lives in
`blueprint/TDCSGBlueprint.lean`, one module per chapter in
`blueprint/TDCSGBlueprint/`:

| Chapter | Module |
|---|---|
| Front page: the puzzle, the answer, how to read the book | `TDCSGBlueprint` |
| 1 Two disks (statement of the main theorem) | `TwoDisks` |
| 2 The chord that never repeats (infinite from the critical radius on) | `Chord` |
| 3 Following the centers | `Centers` |
| 4 Walls | `Walls` |
| 5 Boxed in (finite below the critical radius, proof of the main theorem) | `BoxedIn` |
| 6 Infinite orbits for eighths, tenths and twelfths | `InfiniteOrbits` |
| 7 Walls again (their critical radii) | `WallsAgain` |
| 8 What else is known | `Known` |
| 9 Checking the proof | `Verification` |
| Appendix: Compound symmetry | `CompoundSymmetry` |
| Appendix: Reading the Lean | `ReadingLean` |
| Figures and their theorems | `TDCSGFigureTheorems`, at the repository root |

Prose links to files of this repository use the role
`{repoFile "notes/engine.md"}[engine guide]` of Verso Blueprint. It links to
the file at the commit the site is built from, as the Lean source links do, and the release check
in `scripts/check-pages.py` rejects any other link into the repository except the repository home,
the Actions history and the run that built the release.

The main theorem is stated in `TwoDisks`; its `:::proof` block is in `BoxedIn`, which imports
`TwoDisks`, and Blueprint merges the two into one node.

Every chapter has one form: the opening question in italics on its own line; sections with one idea
each; the plain reason directly before a statement, without a label; the proof folded beneath it
(`set_option verso.blueprint.foldProofBlocks true` before `#doc`); side remarks at the end. A name
in code type in the prose must exist, which this check requires after a build:

```sh
lake build TDCSGBlueprint TDCSGExamples TDCSGTests
lake env lean --run scripts/CheckProseNames.lean
```

The graph uses the dependency labels of the chapter statements. Set
`(lean := "...")` to the declaration being described and `(uses := "...")` to
the nodes whose declarations its Lean proof uses. Helper lemmas of a proof go in
`(lean := "...")` on its `:::proof` block. The generator enables the fork's side-by-side
source view, which `book.css` restyles (see "The look" below). The challenge and solution declare the same constants and must be
elaborated separately. The verification chapter imports only the solution.

## The look

The site is set like a classic mathematics textbook. `figures.css` holds fixes for long names and
narrow screens. `book.css` holds the look: every colour is a token with a light and a dark value, the
text is in the reader's own serif fonts, figures lie on the page without a box, and a statement
stands between two rules. Where a statement has at least 54rem (a window of about 1200 px beside the
default sidebar), its words are on the left and its Lean declarations on the right, both always shown,
and an opened proof goes on below each. In a narrower place there is one column, and `book.js` puts the
Lean declarations behind a native disclosure; without scripts they are shown in place. The width is
set once, in a container query of `book.css`, and `book.js` reads the result (`--td-pair`). The script
also prints a page in its light colours. The
source line of a figure is folded by the generator (`TDCSGBlueprint.FigureSource`). Proofs are disclosures of
Verso Blueprint and need no script; they print open. `notes/chapter-style.md` gives the conventions of
the chapters. `scripts/check-book.py` checks in a browser that the two layouts hold and
change into each other with the window, that proofs open, print and work without scripts, and measures widths and contrast.

## Figures

Every figure of the site is drawn by PILean: the value of a declaration with the attribute
`@[figure]` in the library `TDCSGFigures` (`TDCSGFigures/`, one module per subject, plus
`Data` and `Data/`, the exact objects, and `Style`, the house style). The library imports PILean
and the orbit engine `TDCSGCompute` only: no Mathlib, no Verso. The generator renders the figures
the pages use with `PILeanVerso.withFigures` into `-verso-data/pilean-figures` with a manifest,
fingerprints and the source record of each file, and fails the build when a figure with
`checks := .fail` has a layout problem (at its full and its narrow width, in both themes).
The generator runs interpreted, so it imports the table of the figures from the compiled module
`TDCSGBlueprint.Figures`. Without a registered table it has no code and no statements for the
figures' pages, and the build fails.

A chapter shows a figure with `:::figure` (inline, so that the picture follows the page's theme and
its elements link to Lean), with a label, a text alternative, the theorem it proves and the caption
as the body; the site shows no slider or stepper (`:::figure_explorer`), so PILean's adapter adds
neither the explorer's script nor its stylesheet, and `scripts/check-motion.py` checks that no page
has an explorer or refers to either file and that the site ships neither. An animation (a PILean
`MotionPanels`) and a film (a PILean scene, see "Films" below) are shown with `:::figure` too, always
inline, in PILean's player: a play button, a bar with a mark for each step, and the caption of the
step. An animation loops, a film plays once. Without scripts, in print and when the reader asks for
less motion the page shows stills, each with its caption. Figures are numbered
as the Blueprint numbers its statements: "Figure 5.1" is the first figure of chapter 5, and the
figure of the front page is Figure 1. Prose
refers to a figure by its label, `{figref "level-phases"}[]`, which renders its current number.

Each figure has the width of the reading column , with its text below it, aligned to
the left. First come its number and caption, then a source line: the declaration,
its file and line linked to the repository at the build's commit, the fingerprint, and the
theorem that states what it draws. Links to Lean declarations, in the source line and on the
elements of an inline picture, lead into the site (`leanLinks := .site`): to the declaration's
row in the Lean panel of the Blueprint entry that names it, or, for the theorems of the figures,
to the inline Lean block that defines it. The build warns about a declaration with no such place.
The page Figures lists every figure. Of the 28 figures, 18 have the standing "linked"; the other ten,
eight animations and two films, are illustrations.

The theorems of the figures are stated and proved in Lean blocks of the page "Figures and their
theorems", `TDCSGFigureTheorems.lean`, one section per chapter that has figures. `<name>_spec` writes out
the figure's items and proves the facts its caption uses. `<name>_full` states the whole value of
the figure, the values of the definitions it is built from (`figure_pins%`) and the statement of
`<name>_spec`; it is the theorem attached to the figure with `figure_links`, since PILean calls a
figure linked only when the theorem determines all of it. The page lives at the repository root, in
a library of its own, because PILean derives a theorem's source link from its module name. The
theorems are not Blueprint statements, so they add no node to the dependency graph and are not part
of the kernel replay; `lake build TDCSGBlueprint` checks them.

`scripts/check-pages.py` reads the manifest, requires a visible numbered caption, an accessible
name and gapless numbering, allows no other image in the pages, follows the Lean links and every
link to a place in the same page, requires every animation to be recorded as checked strictly
(`checks` `fail`, no error left) and with its narrow rendition (except the orbit of the front page
and the walk to a dead end, scaled down as a whole on a small screen), requires the standing and the
theorem of every figure (`STANDINGS` in the script; a figure not named there is an illustration),
and calls PILean's site checks (`tools/site/` of the `pilean` package): `pilean-verify`, every inline
picture, moving ones included, against its file (`inline_check.py`), nothing active in a figure
or an animation (`markup_check.py`), each figure's page against the manifest, with an animation's
words, its table of steps, its stills, its files and the source it shows (`page_check.py`); and a
fresh render of the figures compared with the site's folder. It also requires every link to a
revision of a dependency (`…/tree/<commit>`, `…/commit/<commit>`, a file on raw.githubusercontent.com and the
like) to name the commit `lake-manifest.json` pins, and the credits of the Verification chapter to
link Verso Blueprint's sources at that commit. Before it reads the site it checks that rule on a
list of known good and bad links (`--self-test` runs that alone). The credits make the link with
the role `pinnedSource` (`blueprint/TDCSGBlueprint/PinnedSource.lean`), which reads the commit
from the manifest with `TDCSGBlueprint.PinnedSource.treeUrl`
(`blueprint/TDCSGBlueprint/PinnedRevision.lean`, tested on crafted manifests by
`TDCSGTests/PinnedRevision.lean` in `lake test`).

`scripts/check-motion.py` calls PILean's browser checks of animations, on standalone files
(`tools/motion-browser-check.py`) and on the site's pages (`tools/site/motion_browser.py`), with
the exact expectations `lake exe tdcsg-motion-out` writes from Lean. The site's pages are checked
through `scripts/site_motion.py`, which replaces one measurement: the clock and the positions of a
picture that plays are read in the same frame, and a reading counts only if the clock stayed inside
the rest, so that a busy machine does not read a picture that has moved on
(`scripts/test_site_motion.py` tests it, a misplaced picture included). Films are checked by
`scripts/site_scenes.py`, in Chromium and in WebKit, on every page that shows one: at every step, at
the still and at the end the page's picture must be the one that Lean draws there without the
animated file; the player's buttons and captions are used; without scripts, in print, with reduced
motion and on a phone the page is looked at too; and planted defects must be noticed. The script adds the positions in the
dark theme, the width against the text column, that PILean's player is the only script for a
figure, and that no page scrolls sideways at 1440, 1024, 768, 560, 390 and 320 px and every
formula is drawn inside the block that holds it. It needs Playwright for Python with its Chromium:

```sh
lake exe tdcsg-motion-out /tmp/motion-out
python3 scripts/check-pages.py _out/site/html-multi
python3 scripts/check-motion.py _out/site/html-multi /tmp/motion-out [SHOTS] [--workers N]
python3 scripts/check-book.py _out/site/html-multi [SHOTS]
```

The release workflow runs these after the build, the checks of the animations with four workers (`--workers`,
pages checked at a time, each in its own Chromium).

`scripts/check-search.py` types a query in the site's search box in Chromium and in WebKit, the
engine of Safari, checks that the result list is inside the window at 1440, 900 and 390 px, and
opens the first result. The release workflow runs it too; it needs
Playwright's Chromium and WebKit:

```sh
python3 scripts/check-search.py _out/site/html-multi "critical radius"
```

`scripts/check-engines.py`, run by hand on a Mac, adds the same checks in Firefox (on the site, on
the standalone files, and the formulas of every page) and in WebKit, the engine of Safari (on the
standalone files, through PILean's `tools/webkit/webkit_check.py`, which needs a logged-in session
with a screen and shows nothing). It runs each pass only where it can and says what it skipped; it
installs nothing:

```sh
python3 scripts/check-engines.py _out/site/html-multi /tmp/motion-out [--workers N]
```

### Animations

Fifteen figures are animations drawn by PILean from exact key frames: the turn of one disk and
two disjoint disks (`TDCSGFigures.extensionJump`, `disjointDisks` in
`TDCSGFigures/Compound.lean`), one step of the left generator and a word letter by letter
(`generatorStep`, `wordSteps` in `TDCSGFigures/TwoDisks.lean`), the three words, the interval
exchange and the orbit on the chord (`wordLoop1`, `wordLoop2`, `wordLoop3`, `chordOrbit` in
`TDCSGFigures/Chord.lean`, `exchangedIntervals` in `TDCSGFigures/ProofDiagrams.lean`), the frame
pair (`TDCSGFigures.Lift.framePair` in `TDCSGFigures/FramePairMotion.lean`), the crossing at a wall
and the phases winding round (`TDCSGFigures.Levels.terminalCrossing`, with the end of its edge
enlarged in a second panel, and `levelWinding`, a circle above the plot of the phases) and the walk
and the component of zero found layer by layer (`TDCSGFigures.Confinement.walkToLeaf`,
`componentOfZero`). Each key is a `Plane.Figure` of exact data, and each step between two keys
declares its moves: a turn of named items by a fifth of a full turn about an exact centre, a slide
along an exact vector, or an item that appears or vanishes. The moves are declared once, exactly
(`TDCSGFigures.ExactMove` in `TDCSGFigures/Data/Moves.lean`, or the frame pair's own steps), and
read twice: by PILean's engine, which draws them, and by the exact arrival check
(`TDCSGFigures.allArrive`), which applies each to the exact anchors of the actors of one key in
`ℚ(ζ₅)` or `ℚ(√5)²` and requires those of the next. PILean checks, at the strict level, that each
declared move carries one key onto the next on the page, that every rest shows its key's still and
that the written SVG draws what its plan says; the site build refuses an animation not checked
strictly. The animations share one timing, `TDCSGFigures.motionPacing` in `TDCSGFigures/Style.lean`
(the pieces of the interval exchange slide as long as a turn takes); the frame pair shows each turn
with an arrow about its centre, which fades in during the rest before the turn and out during the
rest after it, so that each key, one per state, shows the result of a letter with the arrows of the
next turn, and its turns are shorter so that the loop keeps about the same length.

Where an animation stands in place of a figure with a linked theorem (`generatorStep`,
`extensionJump`, `disjointDisks`, `exchangedIntervals`, `chordOrbit`, `terminalCrossing`,
`componentOfZero`), it keeps the figure's name, label and number, its last key frame is that figure
(`<name>Final`) and its poster, the still the figure page, the reduced-motion view and print show
first, and the theorem `<name>_full` is linked: it contains `<name>_spec`, which states
that the last key frame is the figure and what the figure draws. The other key frames, the moves
and the captions are stated in a plain theorem `<name>_keys`. The remaining animations in this group are
illustrations (`@[figure illustration]`): no theorem is linked to them, and the data of their key
frames are stated in `wordLoop_keys`, `wordSteps_spec`, `framePair_keys`, `walkToLeaf_spec` and
`levelWinding_keys`; the points on the circle of `levelWinding` are placed, in floating point,
from rationals within `2⁻⁶²` of the exact phases, and each turn of its hand is a rational within
`2⁻⁶²` of `φ - 1`, as its statement and captions say.
Each actor that moves is drawn at the exact anchors that its arrival check reads, and the theorems
state those anchors.
The exact arrival check works modulo a full turn, so the sense and the size of every declared turn
are pinned separately: each turn by a letter uses the letter's own fraction `Letter.turns`, whose
factor and size `turnsAreFifths` states (`TDCSGFigures/Data/Turns.lean`), and each statement writes
out the fractions its animation declares (`declaredTurns`). `TDCSGTests.Motions` proves that the
exact arrival checks refuse a wrong centre, fraction, vector or position.

The moving pictures are SMIL in the page. The only script for them is PILean's player
(`pilean-player.js`), as it is in the `pilean` package; `scripts/check-motion.py` requires that.
Each animation keeps the label, and so the anchor, of the figure at its place (`#word-trace`,
`#change-of-frame` and so on), and the site build writes a page that
sends the reader on at the address of each figure page whose declaration has a new name
(`movedFigures` in `BlueprintMain.lean`), and at the address of each chapter page of an earlier
version (`movedChapters`).

### Adding a figure

1. Put the exact data it needs in `TDCSGFigures/Data.lean` or `TDCSGFigures/Data/` (points of
   `ℤ[ζ₅]` as `PILean.Exact.Zeta5`, reals of `ℚ(√5)` as `QSqrt5`, radii as `Rat` or
   `SqrtOf QSqrt5`, orbits through `TDCSGFigures.orbit`), with a `#guard` for every property its
   caption states.
2. Draw it in the module of its subject (`TDCSGFigures/<Subject>.lean`, imported by
   `TDCSGFigures.lean`) as a `Plane.Figure` in `houseStyle` (`partTwoStyle`, `radiusStyle` for their
   roles), with `checks := .fail`, `width := figureWidth` and `narrowWidth := some narrowWidth`.
   Disks are outlines (`noFill`), the lens a region of its own (`role lensRole`), the left disk and
   what belongs to it `role leftRole`, the right `role rightRole`, the window `role windowRole`, good
   levels `role goodRole`; every point, disk, centre, radius and region has a title (`named`) and
   a label beside it; a point near a curve records where it is (`incident`), decided exactly. Link
   elements to the Lean declarations that state their facts with `declRef`, choosing declarations
   that have a Blueprint entry.
3. Mark it `@[figure]`, add it to `previews` in `TDCSGFigures/Preview.lean` and look at the
   previews (below).
4. Write its specification theorem `<name>_spec` in a Lean block of its page's section of
   `TDCSGFigureTheorems.lean`, with the item list written out and the exact facts proved by `rfl`
   and `decide +kernel` (see `TDCSGFigures.criticalChord_spec`), then the theorem `<name>_full`
   of its whole value (see `TDCSGFigures.criticalChord_full`), followed by
   `figure_links name name_full`; add the figure to `STANDINGS` in `scripts/check-pages.py`.
5. Put it in its chapter with `:::figure TDCSGFigures.name (label := "…") (inline := true)
   (links := TDCSGFigures.name_full) (alt := "…")`, the caption as the body; the chapter imports
   `TDCSGFigureTheorems`.

An animation is a `Plane.MotionPanels` (one panel, or several on one clock) whose keys are drawn
as in step 2 and whose steps declare their moves, exactly (`exactStep`, with `moveTiming` for its
timing), with `pacing := motionPacing`, `checks := .fail`, `width := figureWidth` and
`narrowWidth := some narrowWidth`, marked `@[figure illustration]`; its captions, one per key,
carry no counter ("Step k of N" is added by the page). Draw each actor that moves at the exact
anchors its arrival check reads (one list for both, as `turningAnchors` does). State in a plain
theorem on the page of the figures' theorems that the figure is made of its keys and steps
(`by unfold name; with_reducible rfl`, which fails at once when they differ), what each key draws,
the anchors, the declared moves, that they arrive exactly (`allArrive … = true`) and each caption as
a function of its key's data; add it to `previews` and to `siteMotions` in
`TDCSGTests/Motions/Registry.lean`. `engineErrors`, run compiled by `lake test`, requires that
PILean's engine finds no error in it, and
show it with `:::figure TDCSGFigures.name (label := "…") (alt := "…")`. An animation that replaces
a figure with a linked theorem keeps its name and label, ends on that figure, at its size (and
shows it as its poster), and keeps its theorem linked, as above.

Where what a figure draws changes with a parameter (the radius of the orbit of zero,
`TDCSGFigures.orbitRadius`), the actors whose
drawing changes are declared to morph, and the motion gives the exact pictures between two keys
(`Motion.between`, sampled `morphSamples` times per step); the browser interpolates only between
consecutive samples. Points that come with a key and stay are one group, an actor that appears
once and never moves. Such an animation has no narrow rendition when the narrow width would bring
its points closer than the layout checks allow (the orbit at the critical radius); a picture of
panels side by side has one.

### The frame pair for other words

The two frames of the walk of the centers are computed by `TDCSGFigures.Lift.statesFor` in
`TDCSGFigures/Data/Frames.lean` for any squared radius in `ℚ(√5)`, starting point of `ℤ[ζ₅]` and
word in `a`, `b`, `a⁻¹`, `b⁻¹`. `stepsHold` checks the geometry of every step exactly; the general
statements are `TDCSG.Five.framePicture_genA_genB`, `framePicture_symm`, `two_mul_sub_proj_genA`,
`two_mul_sub_proj_genB`, `halved_genA` and `halved_genB`. `wordReport` lists, letter by letter,
whether a letter acts and the exact margin of its disk's centre against the window, and how far the
orbit reaches in both frames; `wordSummary` collects what a pin states. The figure's word is pinned
in `TDCSGFigures/Lift.lean`, other words in `TDCSGTests/FrameWords.lean`, which `lake test` builds.
`scripts/FrameWords.lean`, outside every build, searches the words in `a` and `b` at `r = 1.95` for
words with letters that do not act and for words whose orbit closes:

```sh
lake env lean scripts/FrameWords.lean
```

`TDCSGFigures/FramePair.lean` draws the two frames as key figures for any word and radius
(`FramePairConfig`, whose defaults are the figure): one key per state, and for a letter that does
not act one more key, which shows its ring before the state's own key, so that the ring appears
and vanishes while nothing turns. `FramePairConfig.actorsAt` lists, for each panel and key, every
moving item (an actor) with its id, its kind of drawing, its stable base title and its exact
anchor points; the key figures draw the actors from it, and `allArrive` checks against the same
list that each declared turn of `frameSteps`, in each panel's own coordinates, carries key `k` onto
key `k + 1` exactly. `TDCSGFigures/FramePairMotion.lean` makes the keys a PILean `MotionPanels`,
the two panels side by side in one SVG on one clock (stacked at the narrow width). The pins of
other words are in `TDCSGTests/FramePair.lean`. To look at the frame pair of another word
(outside the repository; nothing goes into the site):

```sh
lake exe tdcsg-figure-preview --frame-pair aababb --out DIR
```

writes its animated SVG (light and dark) and its key stills, wide and narrow, prints the engine's
errors and notes and whether every declared move arrives exactly, and exits with status 1 if one
fails.

### Films

A film is a scene of PILean (`PILean.Scene`): one module in `TDCSGFigures/Films/`, drawn from the
exact data of `TDCSGFigures/Data/Films/` and listed in `TDCSGFigures/Films.lean`. The storyboards are
in `notes/storyboards.md`. `TDCSGFigures/Films/Style.lean` holds what all films share: the numbers,
the light and dark themes, the marks of centers, windows, steps and walkers, the round inset that
enlarges a small part, and the timing of a step (`beat`). `TDCSGTests/Films.lean` checks the steps of
every film and what the films draw against the facts. To look at a film:

```sh
lake exe tdcsg-film-preview --out DIR NAME        # every film when no NAME is given
```

writes `DIR/NAME.html`, a page that needs no other file, with the player and the look of the site, and
`DIR/NAME.svg`, the film as one animated file. Where scripts are off or the reader asks for less
motion, a page shows the still of the film, its most telling step.

To put a film on a page:

1. In `TDCSGFigures/FilmFigures.lean`, make it a figure,
   `@[figure illustration] def name : SiteFilm := filmFigure "its-name" Chapter.name`,
   where `"its-name"` is its name in `TDCSGFigures/Films.lean`, and add `("name", name)` to `siteFilms`:
   `lake exe tdcsg-motion-out` then writes what the browser checks expect of it. The films' own
   modules must not import `PILean.Trust.Attr` (the module docstring says why).
2. In the chapter, write `:::figure TDCSGFigures.FilmFigures.name (label := "its-name")
   (alt := "…")` and the caption as the body: what the marks mean, not what the steps say. A
   reference to another figure in a caption has words of its own (`{figref "other"}[the first figure]`).
   The number comes by itself, and `{figref "name"}[]` in the text gives it.
3. In `scripts/check-pages.py`, add the declaration to `FILM_STEPS` with its number of steps.
   The film's `frame` is a `filmFrame`, which makes its height a whole number of pixels
   (`TDCSGTests/Films.lean` checks this).
4. If it takes the place of a figure, remove that figure from the page, from `STANDINGS` and (an
   animation) from `siteMotions`, remove or reword what refers to its label, and send its old page on
   (`movedFigures` in `BlueprintMain.lean`).

Drawing a film takes much processor time. `precompileLibrary` in `lakefile.toml` makes Lake compile
the library `TDCSGFigures.Films` to a shared library, which the generator loads, so that the site's
build and the fresh render of `scripts/check-pages.py` draw films in compiled code. What PILean trusts of a figure does
not change: a film has the standing "illustration", and its files are compared with a fresh render.

### Drawing figures in a worktree

The folder `figures/` is a small Lake workspace that builds `TDCSGFigures` and the preview tool
without Mathlib and Verso, against the PILean package of the main checkout (and LeAnTeX, at the
revision PILean pins, which Lake fetches into `figures/.lake/packages`). In a git worktree,
give it its own copy of that package first. On macOS `cp -c` makes an APFS clone: it takes no
disk space and no time, nothing is downloaded, and builds in the worktree write only into the
worktree's copy, so several worktrees can build at the same time without sharing a build folder.

```sh
git worktree add -b figure-NAME ../TDCSG-wt-NAME figures
cd ../TDCSG-wt-NAME
mkdir -p .lake/packages
cp -cR ../TDCSG/.lake/packages/pilean .lake/packages/pilean   # from the main checkout
cd figures
lake build                                       # TDCSGCompute and TDCSGFigures
lake exe tdcsg-figure-preview --out out NAME     # every figure when no NAME is given
```

The preview tool writes `out/NAME[-narrow][-dark].{svg,png}` (light, dark, narrow and narrow
dark; for an animation its animated SVG and `NAME[-narrow]-key-K.{svg,png}`) and prints every layout
problem of the figure at both widths, whatever its checks level; it exits with status 1 when there
is one. The site build applies the same checks. `figures/lean-toolchain` must name the toolchain of
the root `lean-toolchain`. The specification theorems are not part of this workspace: they live on
the page `TDCSGFigureTheorems`, which needs Verso, and `lake build TDCSGBlueprint` checks them.

## Dependencies

The repository pins the fork of Verso Blueprint, the forks of Verso and SubVerso it builds on,
PILean (`pilean`) and its Verso adapter (`pilean-verso`, a folder of the same repository, at the
same commit), Mathlib and their dependencies in `lakefile.toml` and `lake-manifest.json`. LeAnTeX,
which sets the formulas, comes with PILean and Verso Blueprint, which pin the same revision. Verso
and SubVerso are at the commits the fork of Verso Blueprint pins; the root requires them before the
fork so that the workspace uses these revisions, `pilean` because `TDCSGFigures` imports PILean
directly, and Mathlib last so that its revisions of the packages it shares with the fork
(ProofWidgets, Plausible) win.

To move the pins, change the `rev` lines of `lakefile.toml` (both PILean lines together) and run

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update pilean pilean-verso VersoBlueprint verso subverso
```

with the packages that moved, then check in the diff of `lake-manifest.json` that Mathlib and its
packages stayed where they were. A site that others read must be built from the pins, whose commits
are on GitHub.

### Another commit of PILean, without a push

The one place to change is `.lake/package-overrides.json`, whose entries Lake takes in place of
those of the manifest. `scripts/UsePILean.lean` writes it, from the root of the repository:

```sh
lean --run scripts/UsePILean.lean ../PILean            # the current commit of a local clone
lean --run scripts/UsePILean.lean ../PILean REVISION   # a branch, a tag or a commit of it
lake build TDCSGBlueprint
lean --run scripts/UsePILean.lean --pinned             # back to the pins
```

It takes `pilean` and `pilean-verso` from the clone and LeAnTeX at the revision that this commit of
PILean pins. Lake fetches the commit into `.lake/packages` and builds it there; nothing is built or
changed in the clone, and changes not committed there are not seen. The file is not tracked and
belongs to one worktree.

GitHub Actions supplies `verification.json` after its Linux comparator run succeeds. A local
render remains usable without that file. See the
[standalone challenge](../Comparator/FiveDisk/Challenge.lean) and
[solution](../Comparator/FiveDisk/Solution.lean).
