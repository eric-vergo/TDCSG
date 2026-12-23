# The affine menu bound at the first finite fivefold switch

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At radius \(\sqrt{6-\sqrt5}\) the orbit from zero contains 71 sites.
If \(4m\) distinct sites from this orbit realize \(2m\) distinct
partition words by affine cuts, then \(m\le16\). The upper bound
allows thresholds through selected sites under the open-half-plane
convention. [The Lean theorem](../../TDCSG/Tensor/MovableCutBound.lean)

**Site histories.** A word determines the parity of the two link signs
in each copy. Complementing all signs preserves the word. Suppose two
sites have the same side membership in all the chosen witnesses. They
belong to different links, since the endpoints of each link are on
opposite sides. Delete one of their links. Its sign is a fixed Boolean
translate of the other link's sign across the whole menu, so the
remaining \(2m-1\) link signs up to simultaneous complement still
determine the word.

Orient each remaining link difference to have positive projection for
the first witness. Sort the differences by their slope in that frame.
For any witness, the projection of a link difference divided by its
positive first projection is an affine function of the slope. Its sign
therefore changes across at most one prefix of the sorted list, up to
global complement. The empty and full prefixes give the same sign
class. This leaves at most \(2m-1\) classes, a contradiction. This is
the projection argument behind the covering walk, applied to the
retained links before taking parities. It also works at tied slopes.
Rotating projection orders are the starting point of Goodman and
Pollack's allowable sequences. The count here is proved directly in
Lean. [Sign-history proof](../../TDCSG/Tensor/MovableCutBoundHistory.lean)
· [Covering walk](../../TDCSG/Tensor/CutDiscrepancyGeometry.lean)
· [Goodman and Pollack, 1980](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/PollackRichard/Pollack5.pdf#page=1)

**One line with four opposite pairs.** Write \(\phi=(1+\sqrt5)/2\).
The orbit certificate supplies a nonzero point \(u\) with the
multiples \(u,2\phi u,\phi^3u,2\phi^2u\) in strictly increasing
order along its ray, together with their opposites. These are entries
29, 9, 28 and 27 in the zero-indexed representative list. The
certificate checks the proportionalities in the integer cyclotomic
model. [Ray certificate](../../TDCSG/Tensor/MovableCutBoundRay.lean)
· [Finite orbit certificate](../../TDCSG/Tensor/FiniteSwitchOrbit.lean)

At width seventeen every witness picks 34 sites per side. Move its
threshold slightly so all selected sites keep their signs and are
strict, then take the side away from zero. Its 34 selected points and
their 34 opposites are disjoint. If the absolute projection of
\(2\phi u\) were at most the nonnegative threshold, then zero and
both innermost opposite pairs on that line would be outside those 68
points. This would require 73 sites in a 71-site orbit. Thus on each ray
the outer three sites all lie together for each cut. The history
argument allows at most one of each triple in the placement. At least
four sites of the orbit are omitted, leaving at most 67 for the 68
labels. Width eighteen and above already fail by site count.
[Affine cut count](../../TDCSG/Tensor/MovableCutBound.lean)

The [downstream tests](../../scripts/tensor/MovableCutBound.lean) check
site supply and menu failure at seventeen, and instantiate the
separation theorem with strict witnesses at thirteen.
