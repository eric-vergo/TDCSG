# Jumps surviving the rest of the word

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a simple [compiled walk](walls-deep-program.md) and
$0<r<2(\varphi-1)$, **each noninitial site contributes an open arc of
discontinuities to the same completed word**. See the
[persistence theorem](../../TDCSG/Walls/DeepPersistent.lean).

At each target site take its horizontal contact. The other test disks
are strictly clear, including the ones still to come. These strict
inequalities hold in an open neighbourhood by finiteness. On its
intersection with the target circle, the preceding itinerary is active
and the suffix is active from the unrestricted endpoint of the target
run.

An interior run cannot have length five. Five turns are the identity
in the unrestricted frame, so the next test would return to the
preceding site's centre. That preceding disk is also the next disk
because the walk alternates levels. Distinct sites have distinct
centres by clearance, so a return would contradict simplicity.
The terminal letter has length one by construction.

The [block jump theorem](../../TDCSG/Walls/BranchSingle.lean) now
shows that the discontinuity persists through the suffix. At contact
the block is fixed by the boundary convention. On the exterior side
its unrestricted action is a nontrivial rotation. Injectivity of the
physical suffix keeps these outputs distinct even if the contact
itself follows a different activation history.

The first run has no preceding test to rule out a full turn. For the
[eighteen-site ring](walls-deep-ring.md), however, the first displacement
is $-2\zeta^3$, so the next centre differs from the initial opposite
centre. This excludes a full turn directly. One fixed word with
seventeen switches therefore has discontinuity arcs on all eighteen
circles throughout the strict radius range.
