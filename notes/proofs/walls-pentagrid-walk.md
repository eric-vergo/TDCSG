# Walks with bounded physical radius

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A grid label is incident to $x$ if each height lies in the corresponding
closed unit strip. In a walk each step changes one coordinate by one.
For any internal shift, two incident labels whose physical projections
have norm at most $R$ admit a [walk](../../TDCSG/Walls/PentagridWalk.lean)
with every projection of norm at most $R+10$.

## Staying over a segment

Choose grid witnesses $x,y$ for the two labels. At a single point, any
two incident labels can be joined by changing the coordinates where they
differ, in any order. Each differing coordinate has just two possible
values, and they are consecutive integers.

Allow only steps between labels incident at the same point of the segment
$[x,y]$. For each point of the segment, either every incident label is
reachable from the initial label, or none are. Both conditions define
relatively open subsets of the segment, since sufficiently nearby points
cannot gain new incident labels. The segment is connected and the first
condition holds at $x$, so it holds at $y$.

Every label $a$ incident to a point $z$ satisfies
$|P(a)-5z/2|\le5$. In particular $5x/2$ and $5y/2$ have norm at most
$R+5$. By convexity this holds along the whole scaled segment. Applying
the estimate once more gives the stated bound.

## Reducing to the middle levels

For a generic shift the label weights belong to $\{1,2,3,4\}$. The
middle levels are 2 and 3. A step changes weight by one, so a visit to
level 1 or 4 between middle-level endpoints always forms a two-step
excursion. The [reduction lemma](../../TDCSG/Walls/PentagridDeepWalk.lean)
replaces each excursion independently. If every excursion in radius $B$
has a middle-level replacement within radius $C\ge B$, the entire
replacement walk stays within $C$ regardless of the number of excursions.
