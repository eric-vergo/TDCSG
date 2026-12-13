# Prefix records depend on the word presentation

The exterior turn fixes the closed test disk and rotates its strict exterior.
For rotation order greater than one and positive disk radius, a newly encountered
circle has an exposed arc when some point of that circle strictly avoids every
earlier test disk. At such a point the physical action through that turn jumps.

## Finite words

Given a prefix (p) and an excursion (w), read (p), then (w), then the
letters of (w) in reverse order with each turn inverted. Each inverse turn
uses the same disk as its forward turn, and rotation preserves distance to the
disk centre. The entire word therefore has the same physical action as (p).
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
chosen so that the entire circle lies beyond the requested distance. Closing
that word by its inverse preserves the original physical action, including
when the original prefix is empty. Thus the physical action alone cannot
determine the exposed prefix circles of its literal presentations.

Deleting adjacent inverse turns or a full power also preserves the action. All
letters in a nonempty run around one centre use the same test circle, so a
single full power gives only one circle before deletion. At order five,
`a b b b b` gives the same physical transformation as `a bInv`. These local
identities explain cancellation within a presentation, while the excursion
construction allows arbitrarily many different tested circles in an equivalent
presentation.

## A common source for the infinite straight ray

For order (n>1), repeat the block (a b^{n-1}). Write (ζ) for the positive
rotation and (d=2(ζ-1)). The unrestricted block is translation by (-d).
In source coordinates the test centres in block (k) are
(-1+kd) and (-1+2ζ+kd). Choosing a source (-Kd) sufficiently far along the
opposite ray keeps its distance from both families above the disk radius, for
every (k). Infinitely many exposed prefix circles follow from the unbounded
centres. At order five the left tests form a straight walk in the constant
fivefold direction `edge 5` and the literal turns are periodic.

The results concern jumps of the action through a test. They do not assert
that these jumps survive the return leg, that the straight walk is excluded
from every Penrose edge graph, or that a choice of canonical presentation
cannot give a well-defined invariant.
