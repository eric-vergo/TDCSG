# Animation file identity

Use the final site and two independent directories from `lake exe tdcsg-motion-out DIR`.
Generate the reference from a clean checkout of
`747b80e6acf17aa22c69e87e6f72fa33e91ef378` with its pinned dependencies.
Keep the reference read-only and record its source revision and toolchain.
The standalone command compares directories. It cannot attest how the reference was made.

```sh
python3 -I -B scripts/motion_identity.py published "$SITE/-verso-data/pilean-figures"
python3 -I -B scripts/motion_identity.py standalone "$EXPECT" "$REFERENCE"
python3 scripts/check-motion.py "$SITE" "$EXPECT" --reference "$REFERENCE"
```

For publication require both comparisons. The browser command with `--reference` runs both
before starting Chromium. Without that option it checks the standalone file inventory and
browser behavior only. Run `python3 -I -B scripts/test_motion_identity.py` for synthetic tests.

The published reference covers the 815 motion files of that revision under
`-verso-data/pilean-figures/`. To reproduce the digest, sort their relative paths in byte
order. For each path write the lowercase SHA-256 of its raw bytes, two spaces, the path
with slash separators and LF. Take SHA-256 of the resulting UTF-8 list. The check requires
the exact paths, compares the files with the manifest and compares the list with the
independent pin. Static figures can change. PILean must also verify the complete manifest,
source records and fresh render. The standalone inventory covers 325 files, including JSON
expectations and posters, for 16 animations and 14 narrow renditions.

Embedded source records are part of the bytes. Keep the original revision with archived
files. Assigning that revision to a fresh render would misstate its origin. File identity
alone establishes no claim about current Lean declarations or their proofs.
