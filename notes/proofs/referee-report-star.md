# Independent review of switches and star codes

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

All three results pass under their stated hypotheses. The
[independent checks](../../scripts/reviews/StarReview.lean) also give an exact
distance theorem. **Every star qubit correcting each known singleton
loss has distance two.** Some joint loss of the free bit and a prefix
bit always leaks logical information.

## Which tables transfer?

In the [switch synthesis](switch-synthesis.md), `realizable_mem_walk`
allows tied slopes. A selected endpoint projects strictly above its
partner even if the latter lies on the line. The construction
`stable_antipodal` uses strict slope order so all witnesses survive on
one open set. In `common_walk` the orbit sites and the surviving sensors
are chosen separately. The exclusion is disclosed before installation.
The construction permits repeated rows. The converse
`installed_perm_iff` uses $2m$ distinct rows and $m>0$.

In `swapped_square` the two-site star ordered $00,11,10,01$ has a
stable affine realization on every prescribed necklace orbit. Even an
empty exclusion cannot make that packet order work. The two switches
required at the first edge would occupy the same slot. In the
[rank experiment](../../scripts/tensor/SwitchSynthesis.lean), `physical_rank`
fixes the lines before the term and survivor set. A single missing
column hides a change of rank when the packet is unknown.

For the [mechanical test](star-table.md), `exchange` handles integer
ties. The cardinality bound forces the proposed distinct rows to
exhaust the phase language, which makes pair reversal necessary. At
three sites the two prefix polarities must differ and `three_control`
attains the bound. At four sites even permutations and limit words
fail by `no_permuted_limit`. The slope, taps and mask stay fixed
across rows.

## Which losses are correctable?

The [capacity proof](star-capacity.md) permits zeros anywhere in the
table. Differences of prefix tests isolate two-word fibers. A nonzero
fiber bounds dimension by two. For a qubit, `Supported.free_gram`
requires four independent flattened fibers and `Supported.adjacent`
separates their indices. Lengths $0,2,4,6$ attain the threshold.
`thresholds` rules out a qubit at six sites and a qutrit at every
width. At seven or more sites `common_qubit` places the support of
the explicit encoder inside one stable menu with a matching sensor
installation. The mechanical obstruction concerns the full menu.
The encoder supplies the amplitudes.

For `pair_leak`, fix either free-bit value $b$. Its positive weight
follows from `Supported.free_gram`. Take the least prefix length $t$
with a nonzero amplitude at $b$. Requiring free bit $b$ and, if $t<d$,
zero at prefix site $t$ isolates this one word on the support. Its
projector compresses to a nonzero rank-one matrix on a qubit, hence
cannot be scalar. The case $t=d$ would already violate recovery from
the free bit alone. Thus a pair fails, and `qubit_distance` uses
singleton recovery for the matching lower bound. A further test is to
classify exactly which pairs fail for every seven-site encoder.

## Reproduction

Run in Bash or Zsh at the repository root. The eight modules and four
scripts passed strict checks. The 54 public library declarations and
29 downstream declarations used at most `propext`, `Classical.choice`
and `Quot.sound`. The counts include definitions. These are Lean
elaboration and axiom checks. Independent kernel replay is separate.

```sh
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
check_lean() {
  caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -DmaxSynthPendingDepth=3 "$@"
}
print_roots() {
  awk '/^namespace / {n=$2} /^(theorem|def|noncomputable def) / {
    print "#print axioms " n "." ($1=="noncomputable" ? $3 : $2)
  }' "$@"
}
set -- TDCSG/Tensor/{CutDiscrepancyGeometry,SwitchSynthesis}.lean \
  TDCSG/Tiling/{StarTable*,StarCapacity*}.lean
for f in "$@" scripts/*/{SwitchSynthesis,StarTable,StarCapacity,StarReview}.lean; do
  check_lean -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true \
    -Dlinter.style.header=false "$f"
done
{ echo 'import TDCSG'; print_roots "$@"; } | check_lean --stdin
for f in scripts/*/{SwitchSynthesis,StarTable,StarCapacity,StarReview}.lean; do
  { sed '/^#print axioms /d' "$f"; print_roots "$f"; } | check_lean --stdin
done
```
