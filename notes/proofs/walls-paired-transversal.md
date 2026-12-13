# A Borel transversal on opposite tracks

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For each $a,v\in\mathbb C$ with $v\ne0$, put $P(t)=a+tv$ and
$Q(u)=-a-uv$. There is a Borel embedding $\eta$ of $\mathbb C$ into
$(0,1)^2$ with the following two properties. If independent unrestricted
fivefold words carry both sites of one encoded pair to the corresponding
sites of another, the two inputs are equal and both words act as the
identity on the whole plane. No two encoded pairs, including a pair
compared with itself, admit such a motion with the sites exchanged.

## Choosing the phases

Write $t=1/2+s$ and $u=1/2+\alpha s$ for $|s|<1/2$. Choose
$\alpha\in(0,1)$ outside a countable set of slopes associated to pairs
of projected integer labels. The translation part of each fivefold
affine word is the projection of such a label. If two translations carry
an ordered pair onto another, their components along the common
track direction change $s$ and $-\alpha s$ by amounts in the countable
projected group. The chosen slope prevents this unless the parameter
agrees. A translation fixing
one point is the identity.

For a word with a nontrivial rotational part, the image of one track's
line intersects either target line in at most one point. This follows
by dividing the intersection equation by $v$ and taking its imaginary
part, since a nontrivial fifth root of unity has nonzero imaginary part.
Exclude every such starting parameter. For two translations exchanging
the tracks, the parameters $s,s'$ satisfy $s+\alpha s'=b_1$ and
$\alpha s+s'=b_2$ for constants determined by the translation pair.
The determinant $1-\alpha^2$ is positive, so there is at most one more
excluded starting parameter per pair of translations. The remaining
parameters form an uncountable Borel set. Its Borel isomorphism with the
plane, followed by the affine phase map, gives $\eta$.
[Lean proof](../../TDCSG/Walls/PairedTransversal.lean)

## Opposite chord tracks

At index zero the positive chord track is affine in its phase on $(0,1)$.
Every later point on the positive or negative track is reachable from its
index-zero point by an actual word at the critical radius. If points at
arbitrary indices are related by disk words, append the routes to and
from index zero. Replacing each actual segment of this motion by its
active unrestricted subword gives a pair of unrestricted words between
the starting phases. Thus two ordered orbit matches force equality
of the inputs, and two exchanged matches are impossible. The two
comparisons can use different radii. The identity conclusion for the
unrestricted maps between phase origins says nothing about the action
of the original disk words on other points.
[Chord specialization](../../TDCSG/Walls/PairedTransversalTrack.lean)
