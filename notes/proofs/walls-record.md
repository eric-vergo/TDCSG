# Prefix records depend on the word presentation

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The exterior turn fixes the closed test disk and rotates its strict exterior.
For rotation order greater than one and positive disk radius, a newly encountered
circle has an exposed arc when some point of that circle strictly avoids every
earlier test disk. At such a point the physical action through that turn jumps.

## Finite words

Given a prefix $p$ and an excursion $w$, read $p$, then $w$, then the
letters of $w$ in reverse order with each turn inverted. Each inverse turn
uses the same disk as its forward turn, and rotation preserves distance to the
disk centre. The entire word therefore has the same physical action as $p$.
There is an exterior source at which every letter of the entire word activates.
The source may depend on the word.

Any finite fivefold edge walk starting at the left centre and using the scale
and orientation of `ExteriorFive` can occur literally before the return leg
of an identity word. The construction uses the order-five edge directions
without imposing a tiling or any matching rules. This includes finite walks
taken from a Penrose tiling, as well as walks specified independently of a
tiling.

After any prefix, a repeated translation supplies test centres of unbounded
norm. For a bound above the norms of the earlier centres, take the first
crossing of that bound. The outward radial point of its circle strictly avoids
all earlier test disks. Taking successively larger bounds gives as many distinct
exposed prefix circles as desired in one word. The bound on the centre is
chosen so that the entire circle lies beyond the requested distance. Appending
the inverse of the excursion preserves the action of the original prefix,
including when the prefix is empty. Thus the physical action alone cannot
determine the exposed prefix circles of its literal presentations.

Deleting adjacent inverse turns or a full power also preserves the action. All
letters in a nonempty run around one centre use the same test circle, so a
single full power gives only one circle before deletion. At order five,
`a b b b b` gives the same physical transformation as `a bInv`. These local
identities explain cancellation within a presentation, while the excursion
construction allows arbitrarily many different tested circles in an equivalent
presentation.

## A common source for the infinite straight ray

For order $n>1$, repeat the block $a b^{n-1}$. Write $\zeta$ for the positive
rotation and $d=2(\zeta-1)$. The unrestricted block is translation by $-d$.
In source coordinates the test centres in block $k$ are
$-1+kd$ and $-1+2\zeta+kd$. Choosing a source $-Kd$ sufficiently far along the
opposite ray keeps its distance from both families above the disk radius, for
every $k$. Infinitely many exposed prefix circles follow from the unbounded
centres. At order five the left tests form a straight walk in the constant
fivefold direction `edge 5` and the literal turns are periodic.

The cut count records jumps of the action through each test. For an excursion
with empty initial prefix, the complete return leg yields the identity even
when the cut count is arbitrarily large.

The fivefold construction uses the specified edge directions. Whether the
straight walk belongs to a particular Penrose edge graph, or whether a
canonical word selection gives an invariant, are separate questions.
