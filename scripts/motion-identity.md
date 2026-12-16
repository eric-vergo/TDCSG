# Animation file identity

Use `archived-release` below for delivery of the unchanged archived animations with
the recorded strict refusal. The `release-bytes` comparison alone cannot authorize
that delivery. Use `release-bytes` to compare a current render on the final staged files. Supply two independent sets of three
directories in the order shown. Each option is required exactly once.

```sh
python3 -I -B scripts/motion_identity.py release-bytes \
  --archive "$ARCHIVE_OUT" "$ARCHIVE_RAW" "$ARCHIVE_FIGURES" \
  --candidate "$EXPECT" "$RAW" "$SITE/-verso-data/pilean-figures"
```

The reference revision is `747b80e6acf17aa22c69e87e6f72fa33e91ef378`. Use a clean
checkout with its pinned dependencies. Keep the archive read-only. Record its source,
toolchain and package revisions independently. Keep the candidate build separate.

| Input | Contents |
| --- | --- |
| Standalone | The 325 files from `lake exe tdcsg-motion-out DIR`, including JSON, poster images and key stills, for 16 animations and 14 narrow renditions. |
| Raw | The 815 files from the renderer before PILean inserts source records. Capture the producer output directly. Use the same relative paths as the published files. |
| Figures | In the archive, the 815 delivered files with their generated motion-only manifest. In the staged site, the exact archived bytes and historical motion records. The staged manifest can also list unrelated static figures. |

For the archive, import `TDCSGFigureTheorems` and use `site_figures%` as an array of
PILean figure entries. This includes the theorem links and all 235 dark key images.
Select the 16 motion declarations in the inventory. Build them with the registered source
entries, the actual repository and revision, and strict motion and standing checks. Verify
the manifest and embedded records with PILean. Require that inserting the source record into
each raw file reproduces the corresponding delivered file exactly.

The published file hashes come from the deployment at that revision. The standalone, raw
and motion-only manifest hashes come from a separate render of that revision. The command
checks all three inventories against independent pins. For each inventory, sort relative
paths in byte order. Write lowercase SHA-256 of the complete file, two spaces, the path
with slash separators and LF for each entry. Hash the resulting UTF-8 list with SHA-256.
The published inventory excludes `manifest.json`. The archive manifest has a separate
file hash. To bind the served records, `record_digest` hashes the complete motion records
as a JSON array ordered by path, with sorted object keys, ASCII escapes and no whitespace
between tokens. This binds the path, declaration, key count, rendition, format, source
revision and theorem associations without pinning static figures.

The file check accepts the exact manifest labels `pilean-manifest-4` (archive) and
`pilean-manifest-9` (PILean writer). The archive manifest must still match its pinned
hash. The check reserves each motion stem and its hyphenated variants in the declaration's
module directory, even when a record labels an extra file as a static picture. Other
declarations can have distinct names that start with the same letters.

## Delivery of the archived animations

The strict exporter refuses installation. The narrow versions of
`TDCSGFigures.wordLoop1`, `TDCSGFigures.wordLoop2` and `TDCSGFigures.wordLoop3`
have 12, 12 and 14 legend conflicts respectively. The narrow version of
`terminalCrossing` has one label over an edge at key 5. Keep these four originals
unchanged with the other twelve. The file check must report the refusal. Do not
describe the archived images as passing the current layout checks.

```sh
python3 -I -B scripts/motion_identity.py archived-release \
  --archive "$ARCHIVE_OUT" "$ARCHIVE_RAW" "$ARCHIVE_FIGURES" \
  --candidate "$STAGED_OUT" "$STAGED_RAW" "$SITE/-verso-data/pilean-figures" \
  --inputs "$TDCSG" "$PILEAN" "$LEANTEX" \
  --evidence "$PROJECTION" "$RECEIPT" "$SUMMARY" "$DIAGNOSTICS"
```

Stage independent copies of the historical standalone and raw inventories as
comparison material. Use the actual staged site for the third candidate directory.
The command performs the full `release-bytes` comparison. It generates no files.
The staged manifest must retain the historical `pilean-manifest-4` format. A
motion-only manifest must match the archive byte for byte. If the manifest also
lists static figures, the motion records still have to match the archive exactly.
Do not put historical motion records under a `pilean-manifest-9` label.

Supply the three source roots for the candidate. The pinned projection describes
the exporter inputs at TDCSG `9d5f101e36053e9bcd2f323304883eec41ac07cc`,
PILean `c329783faaa05745a4737103e6d6079490b5742f` and LeAnTeX
`dc3e47008bddeac29c3dcaf9d9ecf6baccf9189f`. The check hashes the 32, 208 and 190
selected files respectively. It also requires the exact projection JSON, a standalone
receipt with exit 1 bound to that projection and both log hashes, and the complete
stdout and stderr transcripts. These include all 16 summaries, the native exit,
the precise 39 diagnostics and the refusal to install. A different diagnostic,
a build failure alone or a changed source inventory cannot satisfy these checks.

Retain the evidence with the build records. Independently establish that the source
roots belong to the staged site, the build succeeded, no files were installed by
the refused export, and the evidence came from that build. An archived receipt
cannot establish those facts by itself. Check the static figures, manifest, source
records, site links, browser behavior and proof evidence separately. Keep the
strict exporter and all checks for current renders in force.

## Current evidence

A successful byte comparison establishes file identity only. A copy can satisfy the same
hashes as a fresh render. A recognized format label alone says nothing about the validity
of the entries. Require PILean to verify the complete staged manifest and embedded records.
Compare the remaining static files with an independently generated inventory. A renamed
file outside a motion's reserved names needs these separate checks.

Independently verify a clean candidate build at its own revision
and pins, PILean's source and manifest checks, current motion checks, theorem statements,
links and replay. Require exact re-embedding of the candidate's own records into its raw
outputs. Keep both sets of records and associate them by path, declaration, format, key
and rendition with both revisions and hashes. Keep current proof evidence separate from
the archived images. Never give a new render the archived revision. The command neither
performs these current checks nor deploys a site.

## Local checks

```sh
python3 -I -B scripts/motion_identity.py published "$SITE/-verso-data/pilean-figures"
python3 -I -B scripts/motion_identity.py standalone "$EXPECT" "$ARCHIVE_OUT"
python3 scripts/check-motion.py "$SITE" "$EXPECT" --reference "$ARCHIVE_OUT"
python3 -I -B scripts/test_motion_identity.py
```

The browser command with `--reference` runs the published and standalone checks before
Chromium. Without it the browser command checks standalone structure and browser behavior
only. These commands leave the complete archive and raw comparison to `release-bytes`.
