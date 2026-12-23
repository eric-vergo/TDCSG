# Independent review of diffuse windows and site decoding

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I found no flaw in the Lean claims against `b8c8152`. The track sources and
public imports at `36d527d` agree with those inspected at `ab1478b`.

## Receiver, environment and scope

- **Area.** The receiver keeps the complex direct sum of one $L^2$ space of planar
  Lebesgue measure per radius. At physical input $z$, the branches are
  $P_zV$ and $(1-P_z)V$, with $P_z$ multiplying by
  $\mathbf{1}_{K_{r_i}}(z-x)$. Tracing out the copied bit dephases those two
  branches. One fixed encoder works at all $z$ and the decoder can depend
  on $z$. The construction takes any positive finite number of distinct
  radii above the first fivefold critical radius. Compact windows have
  positive area, complementary convolutions match pointwise, and
  separated supports remove logical off-diagonal entries. The swapped
  qubit has two positive origin outcome probabilities and hides the radius
  alone. Its origin-and-sector bit has a nonzero rank-one compression.
  [Diffuse window](../../TDCSG/Physics/DiffuseWindow.lean) ·
  [Diffuse decoder](../../TDCSG/Physics/SiteDecoderDiffuse.lean)
- **Counting.** Each basis vector names a distinct translated internal
  sample. At internal site $u$, the branches project according to
  $\mathbf{1}_{S_i}(u)$ and then both undergo the same unitary relabeling
  $S_i\mapsto S_i\setminus\{u\}$. This relabeling is valid because
  distinct charts remain distinct after a singleton deletion. On aligned
  rows a weight-zero label $a$ gives internal coordinate $I(a)$ and
  corresponding physical query $z=2P(a)$. The scalar compression
  obstruction uses absolute summability of pointwise inner products
  and differences of squared coefficient norms. It applies to arbitrary
  pattern index sets, with each counting vector supported on a countable
  subset. [Counting decoder](../../TDCSG/Physics/SiteDecoder.lean) ·
  [Summable chart independence](../../TDCSG/Walls/MaskSpectrum.lean)
- **Recovery.** The diagonal Gram criterion prescribes orthogonal
  syndrome slots. The impossibility proofs use the more general
  `Restores.scalar`, including overlapping syndromes. The decoder acts
  on the full coherent receiver alone. `Restores.matrix` verifies every
  rank-one matrix entry and can be applied blockwise to a finite
  reference. Arbitrary trace-class reference states and a tensor product
  of spatial sites lie beyond these statements.
  [Gram criterion](../../TDCSG/Physics/SiteDecoderGram.lean) ·
  [Channel and matrix recovery](../../TDCSG/Physics/SiteDecoderChannel.lean)

## Further checks

The [review controls](../../scripts/reviews/SiteWindowReview.lean) import `TDCSG`.

- `logical_flag` uses the full surviving aligned row to give a measurable
  bit equal to one on the chosen logical basis state and zero on the
  others, almost everywhere on their respective supports. Copying that bit
  to the environment would dephase logical superpositions. Reading the full
  row classically gives information unavailable from one copied site bit.
- `surviving_area` gives the coherent alternative. For aligned rows
  `obs` at a fixed radius and an erased set with arbitrarily large holes,
  pullback $f\mapsto f\circ\mathrm{obs}$ is a unitary from
  $L^2(\mathrm{obs}_*\mathrm{volume})$ onto the old area space. This uses
  the measurable inverse in `exists_read`. The sectorwise direct sum of
  these unitaries transports the specified one-bit receiver and its
  decoder. Implementing independent site factors and tracing out a region
  requires a channel for that receiver.
- `surviving_observation_not_counting` rules out equality even almost
  everywhere with an `ℓ²` coefficient vector indexed by the actual surviving
  observations. `finite_sample_collision` shows that every fixed finite
  menu has an exact collision among unrestricted offsets at a known
  radius. `aligned_bad_erasure` locates a counting obstruction at an actual
  weight-zero internal site.

The proof notes make the required distinction between a single copied bit,
the classically reconstructed surviving row, and a spatial erasure. A next
test with no radius flag is the probability of simultaneous occupation
at zero and a second input $z$ in the swapped code. Integrating that
probability in $z$ multiplies the origin probability by the area of the
logical letter's matching window, so strict area growth would give a
two-site witness.

## Replay

I rebuilt the eleven track modules and both public entry points
`TDCSG.Physics` and `TDCSG` with fresh `.olean` files in a private
`.lake` overlay. The three scripts reported 81 declarations using only
`propext`, `Classical.choice` and `Quot.sound`.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/physics/DiffuseWindow.lean
caffeinate -i lake env lean scripts/physics/SiteDecoder.lean
caffeinate -i lake env lean scripts/reviews/SiteWindowReview.lean
~~~
