# Full invariance and supercritical trapping on segments

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $K$ be a [minimal strict set covered by finitely many lines](strict-thickening.md)
at the critical radius $R$ of order $n$. It is a finite union of closed
segments. Choose a seed $p\in K$ whose short frame shifts are parallel
to a unit vector $V$. Put $h=\operatorname{Im}(p/V)$, and let $A$ be
the field of real algebraic numbers.

The [rigidity theorem](../TDCSG/CriticalRadius/SegmentRigidity.lean)
gives three alternatives.

1. The critical radius is algebraic.
2. A normalized switch ray from a seed in $K$ visits finitely many
   heights and has boundary heights $u>0>w$ with positive half-widths
   whose sum $\sqrt{R^2-u^2}+\sqrt{R^2-w^2}$ belongs to $A$.
3. Full moves preserve $K$, every full orbit in it is dense, and a
   uniformly locally constant root-of-unity label records the frame
   factor. Above $R$, all the orbit closures from $K$ share a finite
   line cover inside any prescribed neighborhood of $K$ at a sufficiently
   close larger radius. The intersection of the full orbit closures at
   all radii above $R$ equals $K$ for every seed in $K$. The only
   approximate spin return phases are $1$ and $-1$ throughout one
   common interval of radii starting at $R$.

When $R$ is transcendental and $R^2\in A(h)$, the
[height-pair theorem](../TDCSG/CriticalRadius/HeightPair.lean) gives
the second alternative on a normalized ray from $p$. A normalized
width support with at least three heights in $-h+A$ excludes
$R^2\in A(h)$ and gives the third alternative.

## Unique contacts and the frame label

Suppose $R^2\notin A(h)$. A [frame overlap](segment-crossings.md#limiting-frames-and-the-critical-radius)
would put $R^2$ in $A(h)$, so each point of $K$ belongs to just one
closure of frame endpoints with a prescribed factor. The
[two-contact argument](../TDCSG/Family/ContactField.lean) also puts
$R^2$ in $A(h)$ if a point $z$ of the seed orbit closure has two
distinct algebraic contact centers. Divide the vectors from the
centers to $z$ by a limiting frame direction $\alpha V$. Their
imaginary parts lie in $h+A$, and their difference has algebraic
coordinates. Subtract their squared norm equations to solve for the
real coordinate of either vector over $A(h)$. If the real coefficient
vanishes, the same equation makes the imaginary coordinate algebraic,
which contradicts the transcendence of $h$.

Each point of $K$ on an active disk boundary is
[approached inside the disk](../TDCSG/CriticalRadius/SegmentEntry.lean).
At a point of finite strict orbit, the unique contact forces a nearby
dense strict orbit into the closed disk. Only finitely many points of
that orbit lie on the circle. At a point of infinite strict orbit,
a segment extends in both directions. Its direction is algebraic,
and tangency to a circle with algebraic center would express the
point as an affine function of $R$ over algebraic coefficients. That
would force $R$ to be algebraic.

Thus one can take limits of active moves from the open disk to
[transport the label across a boundary move](../TDCSG/CriticalRadius/SegmentFrameLabel.lean).
The label at the image is the old label multiplied by the factor of the
move. The finitely many closed label classes are disjoint on the compact
set $K$, so one distance works for local constancy across all of $K$.

## Trapping above the critical radius

Write $f(x)$ for the label of $x\in K$. For a small $\varepsilon>0$,
extend each segment at both ends in the labeled direction. The result is
$$
 K_\varepsilon
 =\{x+t f(x)V : x\in K,\ |t|\le\varepsilon\}.
$$
One can [increase the disk radius slightly](../TDCSG/CriticalRadius/SegmentCollar.lean)
so that a point of an extended segment in the larger closed disk is within
$\varepsilon$ along its line of a point of the original segment in the
critical disk. Take a common increase for the finitely many segments and
both disks. Rotating the original point stays in $K$ and rotates its label,
so the extended point stays in $K_\varepsilon$. This gives a
[fully invariant extension](../TDCSG/CriticalRadius/SegmentTrap.lean) at
a larger radius. Its points lie within $\varepsilon$ of $K$ and on the
same finite collection of lines supporting the labeled segments.

A word that returns a point of $K$ sufficiently close to itself at this
larger radius can be followed on the extended segments while tracking the
label along the corresponding critical moves. If the extension is small
enough, uniform local constancy forces the returning word's frame factor
to be $1$. The spin phase squares to that factor, so only $1$ and $-1$ can
occur as approximate return phases.

## An infinite seed outside a given minimal set

The [seed theorem](../TDCSG/CriticalRadius/SegmentSeed.lean) starts
with any infinite critical orbit whose short frame shifts share a
direction. Its closure contains a minimal strict set. If the squared
radius belongs to the seed height field at a transcendental radius,
the boundary pair occurs on a normalized ray from the original seed.

Outside the height field, apply the frame label and trapping to the
minimal set using the original seed as the reference for the label.
A point of the minimal set is a limit of orbit points of the seed.
Reversing those paths at every larger radius shows that the seed lies
in the intersection of the larger orbit closures from that point.
The intersection is the minimal set itself. The seed therefore belongs
to it, and its entire critical orbit closure is that rigid minimal set.

If an infinite critical seed has no basis of arbitrarily short
independent frame shifts, the radius is algebraic exactly when its
critical orbit closure contains an algebraic point. For a seed with
parallel short shifts and a normalized width support of at least three
heights, algebraicity is also equivalent to finding an algebraic point
in the orbit closure at every larger radius. The point may vary with
the radius. In this three-height case, finding a spin return other than
a sign at every larger radius forces algebraicity, as does finding at
each larger radius a point whose coordinates lie in an odd-degree
extension of the field generated by the critical radius over the real
algebraic numbers. These criteria use points or returns in the orbit
closures specified by the [seed theorem](../TDCSG/CriticalRadius/SegmentSeed.lean).

## Open invariant neighborhoods

Each rigid minimal strict set has an [open invariant neighborhood](../TDCSG/CriticalRadius/SegmentHeight.lean)
at some larger radius. The neighborhood can be chosen inside any
prescribed open thickening of the set. Extend the frame label $f$ and
the reference height $g(x)=\operatorname{Im}(x/(f(x)V))$ to a small
neighborhood of $K$ before taking its union of images under strict
words. The finitely many joint label classes on $K$ separate uniformly.
Frame transfer ensures that the images agree on overlaps. On the
resulting open set, the continuous function
$$
 H(y)=\operatorname{Im}(y/(f(y)V))-g(y)
$$
vanishes on $K$ and is preserved by all moves up to the chart radius.
A level of $H$ lies on at most one line for each joint value of $f$ and
$g$, so each orbit closure in the chart lies on finitely many lines.
In a chart valid at the critical radius, only countably many heights
occur among the infinite critical seeds. Each connected subset of
those seeds in a single chart lies on a line.
[Chart consequences](../TDCSG/CriticalRadius/SegmentLevels.lean)

## A common radius for all infinite seeds

Suppose the critical radius is transcendental and every minimal
strict set at $R$ is covered by finitely many lines and has no switch
ray boundary pair. The rigidity theorem applies to each such set. The
closure of any infinite critical orbit contains a minimal strict set.
Reversing paths at every larger radius puts the original seed in that
set by rigidity. This allows one to cover the compact set of infinite
critical seeds by finitely many open charts.

Infinitude is closed jointly in the radius and the seed. If points with
infinite orbits outside the chart union persisted at radii approaching
$R$ from above, compactness at a fixed larger radius would give an
infinite critical seed outside the union. Consequently the same finite
family covers all infinite seeds at a single larger radius $s$, with
every chart valid at $s$. There is one upper bound on the number of
lines needed for each seed's orbit closure, and one positive distance
below which every frame return has identity linear factor. Both bounds
work for every infinite seed at $s$ and at all radii up to $s$. The
lines themselves may depend on the seed. Independent arbitrarily short
frame shifts are impossible for these seeds, and the approximate spin
phases for infinite orbits are exactly the two signs.

The [global reduction](../TDCSG/CriticalRadius/SegmentAtlas.lean) gives
four alternatives. The radius is algebraic, some minimal strict set
has no finite line cover, a line-covered minimal strict set has a switch
ray boundary pair, or there is such a finite family of charts at a
larger radius. The final three alternatives are open routes to a
general algebraicity proof.
