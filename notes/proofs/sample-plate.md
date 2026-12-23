# One return path and a four-site chart

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

![The fivefold return record, its eight sampled rows, and the matching four-site chart](../figures/tiling/sample-table.svg)

## The eight rows

A single legal fivefold path from phase zero at the critical radius gives the
sixteen return bits `0101101011011010`. A bit records whether the return
word has length five or six. At starts $0,5,2,7,1,6,3,8$, sample offsets
$0,2,5,7$ to obtain `0000 0001 0101 0111 1111 1110 1010 1000`.
The start of each row and all of its taps lie in that same path.
[`SampleTable.path_valid`, `prefix_eq`, `return_length_eq`, and `row_eq`](../../TDCSG/Tiling/SampleTable.lean)

In tap order $7,2,5,0$, entry $(i,j)$ is one exactly when
$j<i\le j+4$, with rows and columns indexed from zero. At every radius
at or above the fivefold necklace radius, there are four sites realizing
these same tests throughout the eight registered seed packets. Each
site can be chosen after a common erased set with arbitrarily large
holes is disclosed. The decision tree reads D, then B, then A or C.
Four installed sites and three reads in the worst case are jointly
optimal for these packets.
[`SampleTable.interval`](../../TDCSG/Tiling/SampleTable.lean),
[`chart_site`, `search_eq`, and `chart_budget`](../../scripts/plates/SamplePlate.lean)

## Coherent preparation and the rational control

The four even rows give the full support of the punctured encoder in
the original tap order. Prepare the equal positive superposition of
`0000` and `1111` for logical zero and of `0101` and `1010` for
logical one. The sampled return record supplies the words. The amplitudes
come from coherent preparation. Every known single-site erasure is
correctable.
[`SampleTable.column_eq` and `encoder_support`](../../TDCSG/Tiling/SampleTable.lean),
[`Puncture.recoverable` and `distance_eq`](../../TDCSG/Tiling/FactorLeakPuncture.lean)

The zero-intercept mechanical word at slope $8/13$ has period thirteen
and gives the same sixteen-bit prefix. It agrees through index 32.
At zero-based index 33 the golden record has a one and the rational
record a zero. The golden floor certificate uses
$61803/100000\le\alpha\le61804/100000$ at each index through 34.
The rational control concerns the mechanical word at this slope.
[`SampleTable.rational_prefix_eq`, `rational_periodic`, and `first_difference`](../../TDCSG/Tiling/SampleTable.lean)

## Replay

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tiling
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean --run scripts/plates/SamplePlate.lean --check
```

The [script](../../scripts/plates/SamplePlate.lean) imports `TDCSG.Tiling`,
checks the displayed data, and compares the figure byte for byte.
Use `--plate` to regenerate the SVG. The reported axioms are
`propext`, `Classical.choice`, and `Quot.sound`.
