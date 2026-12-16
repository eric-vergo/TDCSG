# Animation file identity

Use `release-bytes` on the final staged files. Supply two independent sets of three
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

## Current evidence

A successful byte comparison establishes file identity only. A copy can satisfy the same
hashes as a fresh render. Independently verify a clean candidate build at its own revision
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
