# Decoding after one occupation bit leaks

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On the [area code](physics-diffuse-window.md), a decoder restores the
logical state after the environment learns one specified occupation bit.
A separate decoder handles an experiment that reveals the radius.
For the two-radius code, even a single bit asking whether the origin is
occupied **and** the radius is the first one defeats recovery.
On distinct translated fivefold patterns with counting measure, every
encoded qubit has a bad site.

## Receiver and environment

Let $V:K\hookrightarrow H$ be the encoder and $P$ an orthogonal
projection. Put $A_1=PV$ and $A_0=(1-P)V$.
[bit_channel](../../TDCSG/Physics/SiteDecoderBit.lean) and
[channel_iff_isometry](../../TDCSG/Physics/SiteDecoderChannel.lean)
check that $x\mapsto(A_bx)_b$ is isometric. The index $b$ leaves
with the environment. On $|x\rangle\langle y|$, the receiver gets
$\sum_b |A_b x\rangle\langle A_b y|$. The environment gets the matrix
with entries $\langle A_c y,A_b x\rangle$ at $(b,c)$.
Its off-diagonal entries vanish by orthogonality.

For nonnegative $p_b$ summing to one, the following conditions are
equivalent by [corrects_iff](../../TDCSG/Physics/SiteDecoderGram.lean).

* $\langle A_b x,A_c y\rangle=\delta_{bc}p_b\langle x,y\rangle$ for
  every pair of branches and all logical vectors.
* A single linear isometry $D:H\hookrightarrow H\oplus(K\oplus K)$
  satisfies $D A_b x=(0,\sqrt{p_b}\,\iota_b x)$ in the indicated slot.

The equivalence itself holds without normalization. Equal Gram matrices
give an isometry on finite linear combinations. Extend it to their
closed span and retain the orthogonal complement in the failure
summand. This handles $p_b=0$ without division.
`correctsFamily_iff` works for arbitrary discrete outcome sets, using
$\ell^2$ for the slots. `CorrectsFamily.channel` requires the weights
to sum to one.

The more general `Restores` allows any auxiliary index and failure
space. For every branch and input it requires zero failure amplitude
and a multiple of the input in every auxiliary slot.
`Restores.syndrome` proves that each multiplier is independent of
the input. Thus `Restores.scalar` forces every $A_b^*A_c$ to be
scalar, even for overlapping auxiliary states. `Restores.matrix`
checks all entries of $|x\rangle\langle y|$ after summing out both
indices. This applies block by block to a finite reference.
The Lean statements use vectors and convergent sums. Extension to
arbitrary trace-class reference states is outside these statements.

For context see [Knill and Laflamme, Theorems 3.2 and 3.5](https://arxiv.org/pdf/quant-ph/9604034#page=13)
and the [infinite-dimensional example of Bény, Kempf and Kribs](https://arxiv.org/pdf/0811.0421#page=25).
The orthogonal-slot requirement is specific to exclusive outcomes.
The [flip control](../../scripts/physics/SiteDecoder.lean) mixes identity and bit
flip equally. Both branch probabilities are input-independent, yet a
cross term precludes recovery.

## Applying the criterion

[corrects_bit_iff](../../TDCSG/Physics/SiteDecoderBit.lean) reduces the
test to $V^*PV=p_1 I$. In the
[diffuse model](../../TDCSG/Physics/SiteDecoderDiffuse.lean),
`corrects_site` uses the actual multiplication projection at each $z$.
The encoder is fixed and the decoder may depend on $z$.
`corrects_radius` handles the whole radius register separately.
For `Swapped`, copying both labels or just the conjunction fails by
`not_restores_joint` and `not_restores_and`. Indeed the latter event
compresses to $p(0)|i\rangle\langle i|$ with $p(0)>0$.

In [counting space](../../TDCSG/Physics/SiteDecoder.lean), let $S_i$
be distinct translated internal samples with arbitrary supercritical
radii and accepted seeds. At site $z$, `occupation` multiplies row $i$
by $\mathbf 1_{S_i}(z)$. If every site compressed to a scalar on
orthonormal columns $f,g$, then
[MaskSpectrum.eq_zero_of_chart](../../TDCSG/Walls/MaskSpectrum.lean)
would force both summable coefficient families
$\overline{f_i}g_i$ and $|f_i|^2-|g_i|^2$ to vanish. So both columns
would vanish. `exists_bad_site` gives a site obstructing all isometric
decoders, without a countability assumption on the pattern index.

## What survives a deletion

[OrbitRow.recover](../../TDCSG/Walls/OrbitRow.lean) makes the surviving
rows distinct after removing any fixed set with arbitrarily large holes.
For counting measure, `survivors` is therefore a unitary relabeling.
`erase_apply` gives the amplitudes on actual rows $S_i\setminus\{z\}$
with the deleted bit in the environment. `erase_channel` and
`exists_bad_erasure` prove the same obstruction for this channel.

For aligned area rows, `exists_read` measurably recovers the radius
and offset from surviving internal occupation coordinates.
[read_site](../../scripts/physics/SiteDecoder.lean) recovers the multiplier at
any physical input from those data outside a bounded crop.
This is classical reconstruction. The diffuse quantum theorem assumes
the receiver keeps the dephased area register. A spatial tensor
factorization for that register and joint correction of a whole
region remain separate questions.
