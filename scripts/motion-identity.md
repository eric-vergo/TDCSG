# The archived animations

The sixteen animations of the site are archived files. The site serves them byte for byte, at the
addresses they had when they were first published, below `-verso-data/pilean-figures`.

| Folder | Contents |
| --- | --- |
| `blueprint/animations/published` | The 815 animation files of the site built at `747b80e6acf17aa22c69e87e6f72fa33e91ef378`, with the manifest of that build reduced to the animations. Each file records that revision. |
| `blueprint/animations/standalone` | For the browser checks, the 37 files without source records of the four renditions that the current layout checks refuse. |

The site generator (`TDCSGBlueprint.withArchive`) checks each archived file against its manifest,
writes it into the site and puts its moving picture in the page. The current PILean draws all
other figures. Their manifest, `manifest.json` in the figures folder, does not list the archived
files, because its format needs source records that those files do not have. Thus `pilean-verify`
reports them as extra files when you run it on the complete folder. `scripts/check-pages.py` runs
it on each of the two sets. The site publishes the manifest of the archive as
`archived-animations.json`.

## The refused renditions

The strict layout check of the current PILean refuses the narrow versions of
`TDCSGFigures.wordLoop1`, `TDCSGFigures.wordLoop2` and `TDCSGFigures.wordLoop3` (12, 12 and 14
labels of the legend lie over circles) and of `TDCSGFigures.Levels.terminalCrossing` (one label
lies over an edge). `TDCSGTests.Motions.archivedRenditions` records these numbers. `lake test` and
`lake exe tdcsg-motion-out` accept only this refusal: another rendition, or another number of
diagnostics, fails. Do not describe these four renditions as files that pass the current checks.

`lake exe tdcsg-motion-out DIR` draws the other 26 renditions with the current PILean and copies
the four from the archive.

## The comparisons

```sh
python3 -I -B scripts/motion_identity.py archive blueprint/animations/published
python3 -I -B scripts/motion_identity.py site _out/site/html-multi
python3 -I -B scripts/motion_identity.py standalone DIR
python3 -I -B scripts/test_motion_identity.py
```

Each command compares the SHA-256 of every file with an inventory pinned in the script. The second
is part of `scripts/check-pages.py` and the third of `scripts/check-motion.py`, so the release
workflow does not publish a site with a changed, missing or moved animation file. The third also
shows that the current PILean draws the 26 renditions with the same bytes.

An inventory is the SHA-256 of a list in the format of `sha256sum`: one line for each file, in the
order of the paths, with `/` as separator and LF after each line.
