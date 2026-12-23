# Crossings and contacts in a finite union of segments

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $K$ be a [minimal strict set covered by finitely many lines](strict-thickening.md)
at radius $r$ and order $n>0$. It is a finite union of closed segments.
Write $O_r(p)$ for the full orbit and $S_r(p)$ for the strict orbit.
A **crossing** means two nonparallel segments starting at the same
point $z$. This includes a bend with just two arms.

## At any radius

Only [finitely many points of $K$](../../TDCSG/Family/SegmentContacts.lean)
have finite strict orbit. Each such orbit meets one of the two boundary
circles, since the full orbit is infinite. Finitely many lines meet
these circles in finitely many points.

An **algebraic contact** at $z$ is an algebraic centre $c$ with
$|z-c|=r$. If $S_r(z)$ is finite, then each sufficiently close $y$
with infinite full orbit satisfies $|y-c|\le r$ for some such $c$.
Indeed, the finitely many frames reachable strictly at $z$ have a
[positive gap](../../TDCSG/Family/StrictInterior.lean) to all failed
closed-disk tests. A nearby infinite orbit must leave these frames.
Its first new step uses a test at equality at $z$. Pulling that test
back gives $c$. If $z$ is interior to a straight segment in $K$, take
nearby points on opposite sides. One disk containing both would
contain $z$ strictly by strict convexity. So there are two distinct
algebraic contacts at $z$.

There is also a [local collinearity test](../../TDCSG/CriticalRadius/ContactPatch.lean).
For $y,w\in K$ sufficiently close to $z$, suppose every algebraic
contact disk at $z$ containing $y$ contains $w$ strictly. Then $z,y,w$
are collinear. To prove it, take a compact part of a relatively open
segment patch with nonempty relative interior. A bounded number of
strict moves suffices to reach it from every infinite strict orbit in
$K$. Taking preimages with **closed** disk tests covers a dense orbit
and hence all of $K$. The resulting cover may extend beyond $K$.
For $y$ in one such preimage, $w$ can follow the same rotations
strictly, so its image stays in $K$. The contact condition passes
through each rotation by pulling back algebraic centres. Near $z$
only the closed preimages containing $z$ matter, and the three images
lie on the patch line.

If $r$ is transcendental, at most two algebraic centres occur at $z$.
An arm of unit direction $u$ enters exactly the contact disks with
$\langle z-c,u\rangle<0$. Two nonparallel arms give incomparable
sets of entered disks by the local test, so each enters a different
single disk. Opposite arms cannot enter the same disk either. Thus
[three distinct arms force algebraicity](../../TDCSG/CriticalRadius/SegmentBranch.lean),
including T and X junctions.

## Limiting frames and the critical radius

Choose a [seed](../../TDCSG/CriticalRadius/ShiftLines.lean) $p\in K$
with $\overline{O_r(p)}=K$ whose short frame shifts are parallel to a
unit vector $V$. Write $E_\alpha$ for the closure of reachable frame
endpoints at $p$ with multiplier $\alpha$. These finitely many sets
cover $K$, since $\alpha^n=1$. Each segment issuing from $z$ has
[direction parallel to $\alpha V$](../../TDCSG/Family/SegmentCrossing.lean)
for some $\alpha$ with $z\in E_\alpha$. If $S_r(z)$ is infinite,
a short nonzero shift available at $z$ at a smaller radius pulls back
through every limiting frame at $z$. The pullbacks have equal length
and lie on the same line. Hence all such multipliers agree up to sign.
In particular, **every crossing has finite strict orbit**.

Now suppose $r=R$ is the critical radius and is transcendental.
Let $A$ be the field of real algebraic numbers. Then $V$ is algebraic
and $h=\operatorname{Im}(p/V)$ is transcendental by the
[height criterion](../../TDCSG/Family/FrameReturnTube.lean).
For $z\in E_\alpha$ the [height difference](../../TDCSG/Family/FrameOverlap.lean)
$\operatorname{Im}(z/(\alpha V))-h$ belongs to $A$. Nearby endpoints
of the same multiplier have identical transverse coordinates, so a
single frame with algebraic translation suffices to compute it.
Opposite multipliers would give $2h\in A$. Thus every overlap of
distinct multipliers has finite strict orbit and an algebraic contact.

For $z\in E_\alpha\cap E_\beta$ with $\alpha\ne\beta$, use a contact
centre $c$ and project $z-c$ in both frame directions. Both heights
belong to $h+A$. Since $\alpha\ne\pm\beta$, these projections determine
both coordinates of $z$ as affine functions of $h$ over $A$.
Substituting into $|z-c|^2=R^2$ gives the
[quadratic relation](../../TDCSG/Family/FrameAngle.lean)
$$
 (1+\operatorname{Re}(\alpha/\beta))R^2=2h^2+b h+d,\qquad b,d\in A.
$$
Comparing two relations shows that all overlaps for this seed have
the same relative cosine. Three distinct multipliers at one point
would make two quotients conjugate and their height equations would
give $h\in A$. In particular, [all crossings in $K$](../../TDCSG/CriticalRadius/CrossingAngle.lean)
have the same angle between their unoriented supporting lines.

Since $R^2\in A(h)$, any [overlap](../../TDCSG/Family/FramePair.lean),
including a [crossing](../../TDCSG/CriticalRadius/CrossingHeightPair.lean),
gives a normalized switch ray from $p$ with finitely many heights
and boundary heights $u>0>w$ whose positive half-widths satisfy
$$
 \sqrt{R^2-u^2}+\sqrt{R^2-w^2}\in A.
$$

## Three or more supported heights

A [normalized width support](../../TDCSG/CriticalRadius/MandatoryHeights.lean)
in $-h+A$ is a finite set of heights in that class with positive
half-widths and positive rational weights summing to one, such that
the weighted sum of the half-widths is algebraic. If such a support
has at least three heights, [frame overlaps](../../TDCSG/Family/FramePair.lean)
are impossible. In particular $K$ has no bends.

Moreover, each $z\in K$ has at most one algebraic contact. For a contact
$c$ and $z\in E_\alpha$, the vector $x=(z-c)/\alpha$ has length $R$
and $\operatorname{Im}(-x/V)\in-h+A$. A second contact would give a
nonzero algebraic translation of $x$ on the circle, contradicting
[boundary uniqueness](../../TDCSG/CriticalRadius/UniqueBoundary.lean).
Consequently [every interior point of a nondegenerate segment in $K$](../../TDCSG/Family/SegmentContacts.lean)
has infinite strict orbit.
