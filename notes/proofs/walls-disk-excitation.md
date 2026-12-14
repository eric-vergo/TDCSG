# A single excitation under independent disk words

Eric Vergo and OpenAI GPT-6.3 Astra

Fix admissible orders $m,n$, a radius $0<r<T_{m,n}$ and $N\ge1$
registers. Here $T_{m,n}$ is the threshold for every orbit in the
closed union to be infinite. The physical alphabet consists of exact
complex point labels, with a different orthogonal basis vector for
each point. Each register may undergo an independent disk word.

The [existence theorem](../../TDCSG/Walls/DiskExcitationFidelity.lean)
`TDCSG.InfiniteErasure.DiskExcitation.exists_code` chooses one encoder
and one decoder for each possible known erasure position before any
of the words are given. For every tuple of words, every erased position
and every [finite reference](walls-erasure-decoder.md) the entanglement
fidelity equals $1-1/N$. The upper bound already holds with identity
words, so the extra permutations do not reduce the optimal guarantee
in this regime.

## Which labels work

A [syndrome set](walls-syndrome-ball.md) $A$ admits a reference label
$v$ such that for $x,y\in A$ and all words $g,h$,

$$
gx=hy\quad\Longleftrightarrow\quad x=y\text{ and }gv=hv.
$$

Choose an injection of the vacuum and the countably many logical
symbols into the set. Use the physical vacuum label as $v$. Each
corrupted site then identifies both the input label and the image
of the vacuum. Distinct words with the same image of the vacuum act
identically on these labels.

Below $T_{m,n}$ the [ball theorem](../../TDCSG/Walls/SyndromeBall.lean)
gives an entire open ball of such labels inside the open union.
At and above the threshold it rules out measurable syndrome sets
of positive area inside the closed union. The injection used by the
code itself has countable image and hence zero area. The area argument
alone leaves sparse placements open. The decoding calculation applies
whenever the stated collision rule holds.

## Coherent recovery

The [isometries](../../TDCSG/Walls/DiskExcitation.lean) place a uniform
superposition of a single excitation into the disk labels and extend
the register permutations linearly. On a physical basis tuple $x$,
the error maps $|x\rangle$ to $|(g_k x_k)_k\rangle$.

If exactly one excitation survives, its corrupted tuple determines
the logical label, position and vector of surviving vacuum images.
The decoder outputs the label and retains the position and vector
as an ancillary tag. Conversely, this output determines the entire
corrupted survivor tuple by the collision rule. Every other tuple
goes to a failure flag and a separate tag recording the tuple.
This defines an injection on the full survivor basis and therefore
an isometry on all amplitudes. The erased label remains inaccessible.

For fixed words and erasure position $i$, the common successful
environment contains the erased vacuum image and the superposition
of the $N-1$ surviving locations, each with amplitude $1/\sqrt N$.
If the erased register carried the excitation, the decoder sees
only corrupted vacuum labels and signals failure. The squared norms
are $1-1/N$ and $1/N$ respectively. The first vector is independent
of the logical symbol, giving the same fidelity for every finite
reference in the specified logical basis.

## Scope and a further question

The theorem models one known erasure and a fixed tuple of disk
permutations, with no bound on word length. It assumes exact site
distinguishability. It gives no tolerance for coordinate noise,
finite-resolution measurements or uncertainty about which register
was erased.

The successful-branch identity suggests extending the equality to
arbitrary normalized reference–logical vectors. One route is to prove
the identity first for finite sums of basis tensors, then use the
boundedness of the output projection and the continuity of both
isometries. The current reference tests have finite Schmidt support
in a fixed logical basis.
