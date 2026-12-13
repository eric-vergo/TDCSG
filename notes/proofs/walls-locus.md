# Where an exterior word can jump

Authors: Eric Vergo, OpenAI GPT-6.3 Astra

Take $n\ge 3$ and $r>0$. Write $C_n$ for the images of the two centres
$\pm1$ under all unrestricted words. Let $L_{n,r}$ be the set of points where
at least one physical exterior word is discontinuous. Then

$$
L_{n,r} =
\left(\bigcup_{c\in C_n}\{x:|x-c|=r\}\right)
\setminus \{x:|x+1|<r,\ |x-1|<r\}.
$$

The set equality is `locus_eq` in [Locus.lean](../../TDCSG/Walls/Locus.lean).

## Why every jump lies on a test circle

Inside the open lens every word is locally the identity. Elsewhere, take the
shortest discontinuous prefix of a word discontinuous at $x$. Its preceding
prefix is continuous at $x$. If the next test were strict, it would choose
the same branch throughout a neighbourhood, preserving continuity. The test
therefore has distance exactly $r$.

At $x$ delete the inactive letters of the preceding prefix. Its endpoint is
the value of the remaining unrestricted word $g$ at $x$. If the next centre
is $a$, then $|g(x)-a|=r$, so $|x-g^{-1}(a)|=r$ with $g^{-1}(a)\in C_n$.
The deletion only needs to be correct at the single point $x$.

## Isolating one circle at a mobile point

Suppose $x$ is strictly outside at least one closed disk. Fix $c=g(a)$
with $|x-c|=r$. Write $b$ for the other generator centre. The inverse
word sends $x$ to a point at distance $r$ from $a$. The
[distance comparison](walls-escape.md) supplies a further rotation about
$a$ taking that point strictly outside the closed disk about $b$. Thus the
composite $t$ has mobile endpoints and $t(c)=a$.

By [active realization](../../TDCSG/Walls/Orbit.lean), there is a word
active at $x$ whose unrestricted map agrees with $t$ everywhere.
Agreement at $c$ ensures that its next test about $a$ pulls back to the
prescribed centre $c$. The prefix stays active on an open neighbourhood
of $x$. There, appending this test gives a discontinuity exactly on
$|z-c|=r$. On the circle the final turn fixes its input while the exterior
limit rotates it through a nonzero angle. Off the circle the final branch
is locally constant and the composed map is continuous. This proves
`exists_local_cut` even at intersections of many test circles.

## Fixed boundary points

If $x$ belongs to both closed disks and lies outside the open lens, it is
on at least one initial test circle. That single letter already gives a jump.
At such a point there is no nonempty active prefix, so the only centres
realizable after an active prefix are the two initial ones. This distinction
is recorded in `active_pull_iff`.

## Crystallographic orders

For orders three, four and six, every bounded disk contains only finitely
many unrestricted centres. To apply the exterior orbit bound, use the
auxiliary radius $-1$. Every point is then mobile and every turn is
unrestricted. Apply the bound to the orbits of both generator centres.

A circle of radius $r$ meeting the open disk of radius $R$ about zero has
centre of norm at most $r+R$. Consequently the family of circles is locally
finite, so its union is closed. Intersecting with the complement of the
open lens preserves closedness. This is proved in
[LocusClosed.lean](../../TDCSG/Walls/LocusClosed.lean).
