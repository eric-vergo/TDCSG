# Strict clearance for exact singleton recovery

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let the available sites lie in a closed Euclidean ball of radius $R>0$.
For a logical space of dimension $k\ge 2$, take any width $m$ and group
$4m$ distinct sites into two links per physical bit. Assume one isometric
encoder corrects the erasure of any one disclosed bit. For each binary word
occurring with nonzero amplitude, require a witnessing affine cut with every
endpoint at distance at least $\epsilon>0$ from its line. Then
$$
\epsilon < R\sin\frac{\pi}{4k}.
$$

[Clearance.FitsWith.lt](../../TDCSG/Tensor/Clearance.lean) proves this
for arbitrary centers and offsets. The namespace is
`TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance`.
[FitsWith.fits](../../TDCSG/Tensor/ClearanceBasic.lean) forgets the
margin and recovers the original placement and encoder.
[witness_iff](../../TDCSG/Tensor/ClearanceGeometry.lean) identifies
the two signed inequalities with the existing oriented half-plane test
and the Euclidean distance to the whole line.

## Counting the occupied words

[occupied](../../TDCSG/Tensor/ClearanceSupport.lean) applies to any
binary code with this recovery property. The Gram matrix of the columns
is the identity, so at least $k$ computational words occur. Choose a bit
on which two of these words differ. By exact recovery, the Gram matrix
restricted to either value is scalar. Its diagonal contains a positive
sum of squared amplitudes. Each restriction thus has rank $k$, so the
two disjoint slices together use at least $2k$ words.

## Excluding equality

Select exactly $2k$ distinct occupied words. The bound
`Encodes.width` gives $m\ge 2k$. Record the positive endpoint on each
link. Complementing all choices preserves the binary word, so choose
one normal per word in a half-circle and sort by angle. Close the list
with the negative of the first normal and the complementary choices.

Across a gap of angle $\alpha$, at least one link reverses, since
the words differ. Its two projected displacements have opposite signs
and magnitudes at least $2\epsilon$. The difference of the normals
has length $2\sin(\alpha/2)$ and the link has length at most $2R$.
Thus $\epsilon\le R\sin(\alpha/2)$. At equality the new positive
endpoint maximizes projection along the difference of normals.
The ball has a unique such point. By injectivity at most one link
can reverse there. See [gap](../../TDCSG/Tensor/ClearanceLinks.lean).

If the stated strict bound failed, every gap would be at least
$\pi/(2k)$. Their sum is $\pi$, forcing equality throughout. Every
link reverses at least once along this list. This would inject $2m$
links into only $2k$ gaps. [packing](../../TDCSG/Tensor/Clearance.lean)
gives the same strict bound $R\sin(\pi/(2n))$ for any $2\le n<2m$
distinct witnessed words, independently of recovery.

## Controls and scope

[ClearanceChecks](../../scripts/tensor/Clearance.lean) excludes equality for
a qubit in the unit ball at every width and verifies that four occupied
words suffice for the four-bit encoder. Its `some_margin` gives ordinary
`Fits` exactly when some positive margin works. Each finite set of cuts
can be shifted slightly to handle ties. In particular two integer rows
supply positive clearance at minimum width, with the margin allowed to
depend on the placement. A uniform prescribed margin is a separate
constraint. The upper bound alone gives no construction for a given
dense set and imposes no minimum spacing between distinct endpoints.
