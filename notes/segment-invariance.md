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
