# Segments and uniformly wide split cubes

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol

Fix a matching order $n>0$ and let $R=r_c(n)$. The following conditions
are equivalent.

1. There is an $\varepsilon>0$ such that for every $r>R$ there is a split
   cube of width at least $\varepsilon$ with finitely many words per face.
   The word count can depend on $r$.
2. The set of seeds with infinite orbits at $R$ contains a nondegenerate
   closed straight segment.

The forward implication is formalized as
`exists_nontrivial_infinite_orbit_segment_criticalRadius_of_splitCube`.
Every point on the longer base edge of a split cube has an infinite orbit,
and compactness gives a limiting edge of length at least $\varepsilon/2$.
The reverse implication below is a paper proof and works at any radius
$R>0$ satisfying condition 2.
[Split cubes](../TDCSG/Family/SplitCube.lean) ·
[Forward implication](../TDCSG/Family/SplitCubeSegment.lean)

## Dense endpoints of one rotation factor

A reachable frame at a seed $x$ is a global affine map realized by a word
valid at $x$. Its linear part is a power of $\zeta=\exp(-2\pi i/n)$.
Its translation part belongs to $\Lambda=\mathbb Z[\zeta]$, since each
letter rotates about $-1$ or $1$. Evaluating all reachable frames at $x$
gives its orbit. Two reachable frames with the same linear part $\alpha$
and endpoints $b,c$ witness the frame shift $\alpha^{-1}(c-b)$ at $x$.
[Reachable frames and shifts](../TDCSG/CriticalRadius/FrameTile.lean) ·
[Frame coefficients](../TDCSG/CriticalRadius/FrameTileConverse.lean)

Let $I$ be a segment of infinite-orbit seeds at $R$. Suppose first that
some $x\in I$ has a $\delta>0$ such that all frame shifts at $x$ of norm
less than $\delta$ lie in a single real line $L$ through zero. The orbit
of $x$ is bounded in the two disks. Cover it by finitely many cells of
diameter less than $\delta$ and group the reachable endpoints by cell
and rotation factor $\alpha$. Any two endpoints in a group differ by a
vector in $\alpha L$, so each group lies in one affine line.

Take an infinite-range normalized switch walk based at $x$, with
pulled-back centers $a_i$ and physical centers $c_i$. It starts at
$a_0=c_0$. The frame $z\mapsto z+c_i-a_i$ is reachable at each step.
Indeed, a normalized switch of exponent $k$ first rotates by $\zeta^k$
about $c_i$ and then by $\zeta^{-k}$ about $c_{i+1}$. The switch equation
$\zeta^k(a_{i+1}-a_i)=c_{i+1}-c_i$ gives the displayed frame at the next
step. The intermediate point is
$c_i+\zeta^k(x-a_i)=c_{i+1}+\zeta^k(x-a_{i+1})$, so the two
pulled-back radius tests make the turns valid. Using rotation factor
$1$ and the two possible values of $c_i$, all $a_i$ lie in finitely many
translates of $L$.
The parallel-slice theorem therefore gives a nondegenerate segment in
the closure of the orbit of $x$.
[Existence of the normalized walk](../TDCSG/CriticalRadius/SwitchWalk.lean) ·
[Reachability calculation](../TDCSG/CriticalRadius/SmallFrameRank.lean) ·
[Segment in the orbit closure](../TDCSG/CriticalRadius/ParallelSlices.lean)

The closure of the orbit is the union of the closures of the finitely
many endpoint classes. Their intersections with the segment are closed
in it, so one has nonempty relative interior.
The corresponding group's supporting line must contain the segment.
Choose a nondegenerate closed subsegment $J$ in the relative interior of
that intersection, away from the original segment's endpoints. The
group's points in $J$ are dense in $J$. Interior points of $J$ can be
approached along the supporting line by group points still in $J$, and
the two endpoints follow by closure. Thus a single rotation factor has
reachable endpoints at $R$ dense on the exact segment $J$.

In the other case, at every $x\in I$ there are arbitrarily small pairs of
real-linearly independent frame shifts. Indeed, failure at some scale
means the shifts below that scale span a space of dimension at most one.
Fix $r>R$, put $S=(R+r)/2$ and $\Delta=S-R$, and let $E$ be the endpoints
of all valid words at $S$ from a fixed $x_0\in I$ whose global maps are
translations. We show that the open $\Delta$-neighborhood of $I$ lies in
$\overline E$.

Suppose $x\in I\cap\overline E$ and $|y-x|<\Delta$. Given any tolerance,
choose independent frame shifts $u,v$ at $x$ with $m=|u|+|v|$ arbitrarily
small, and take $a\in E$ arbitrarily close to $x$. Write
$y-x=A u+B v$ for real $A,B$. Along the segment
$t\mapsto(tA,tB)$ in coefficient space, round each coordinate toward zero
to an integer. Record the resulting lattice path as single unit steps,
ordering tied changes one at a time. Every lattice vertex has its two
coordinates each within one unit of the corresponding coordinate of
$(tA,tB)$ at some $t\in[0,1]$, including the intermediate vertex of a
tie. Applying the basis $(u,v)$ and starting at $a$ gives a finite path
with steps in $\{u,-u,v,-v\}$. Each vertex
$q$ satisfies $|q-x|\le |y-x|+m+|a-x|$, and the final vertex is within
$m+|a-x|$ of $y$.

Choose $m$ and $|a-x|$ to satisfy
$|y-x|+2m+|a-x|<\Delta$ and to make the final error smaller than the
tolerance. The frame-shift margin lemma realizes every step $h$ by a
global translation word valid at its starting point $q$ at radius $S$,
by using $q-x$ and $0$ as the two face offsets and
$|q-x|+|h|<S-R$ as the margin. Opposite shifts are witnessed by exchanging
the two frames. Concatenating with the word for $a$ puts the final vertex
in $E$. This proves $B(x,\Delta)\subseteq\overline E$. The set
$I\cap\overline E$ contains $x_0$ and is both relatively open and closed
in $I$, so it is all of $I$. The neighborhood
$U=\bigcup_{x\in I}B(x,\Delta)$ is open, and $E\cap U$ is dense in it.
[Opposite shifts](../TDCSG/CriticalRadius/FrameTile.lean) ·
[Frame-shift margin lemma](../TDCSG/Family/WordCubeThreshold.lean)

## From dense endpoints to covers

For a given $r>R$, use a dense set $E$ of same-factor endpoints at
$S=(R+r)/2$. In the first case take the endpoints in $J$ just obtained at
$R$, which are also reachable at $S$. In the second case take $E\cap U$.
For $h=c-b$ with $b,c\in E$ and $|h|<r-S$, the translation by $h$ has a
finite word cover at $r$ on every compact subset $K\subseteq\overline E$.

To see this, choose $a\in E$. Undo its reaching word and follow the word
for $c$. This takes $a$ to $c$ at $S$. Undoing the word for $b$ and
following the word for $a$ gives a translation by $a-b$ valid at $b$
at $S$. At $c=b+h$ this second word is valid at $S+|h|$ because translating
a starting point by $h$ moves each tested position by a vector of norm
$|h|$. The combined word is globally translation by $h$ and is valid
at $a$ at $S+|h|$. It therefore works at $r$ on the open ball about $a$
of radius $r-S-|h|$. These balls for $a\in E$ cover $K$, and a finite
subcover gives the claimed words.
[Validity under perturbation](../TDCSG/Family/RepeatWord.lean) ·
[Inverse and concatenated words](../TDCSG/Family/ShiftWord.lean)

The same-factor difference set $E-E$ lies in $\Lambda$. For any
real-linearly independent $v,w\in\Lambda$, the group
$\Lambda\cap(\mathbb Q v+\mathbb Q w)$ is discrete in the plane.
The additive group $\mathbb Z[\zeta]$ is torsion-free and generated by
$1,\zeta,\ldots,\zeta^{n-1}$, so it has an integral basis. In that
basis the coordinate columns of $v,w$ have a nonzero $2\times2$ minor
of determinant $D$. If $a v+b w\in\Lambda$ with $a,b\in\mathbb Q$,
the two corresponding coordinate equations give $Da,Db\in\mathbb Z$.
Thus the intersection lies in the lattice
$|D|^{-1}(\mathbb Z v+\mathbb Z w)$. For one vector $v\ne0$ the
same argument with one nonzero coordinate shows
$\Lambda\cap\mathbb Q v$ is discrete on its line.

Use $J$ in the line case and $I$ in the tube case. Let $\ell>0$ be the
length of that segment, $e$ its forward unit vector, $p$ its quarter
point, and $V=(\ell/2)e$. Choose $\eta>0$ less than both $\ell/8$ and
$(r-S)/4$, and in the tube case also less than $\Delta/4$. Choose a
positive integer $N$ with $|V|/N<(r-S)/2$. Both $p$ and $p+V/N$ lie
in the region of density, so $E-E$ contains an $h$ with
$|h-V/N|<\eta/N$. Put $v=Nh$. Then $|h|<r-S$,
$|v-V|<\eta$, and $|v|>\ell/4$.

In the line case let $w=0$. Choose $d\in E-E$ pointing forward along
the segment with $0<|d|<\eta$ and outside $\mathbb Q v$.
The difference set is dense in a neighborhood of zero on the line,
and the preceding discreteness result excludes all sufficiently small
nonzero differences in $\mathbb Q v$. Then $d=a v$ with $0<a<1$.
In the tube case the difference set is dense in a neighborhood of zero
in the plane, because the region of density contains an open ball.
Choose $w\in E-E$ with $|w|<\eta$ off the real line through $v$.
The interior of the parallelogram spanned by $v,w$ has points arbitrarily
close to zero. Choose $d\in E-E$ in that interior with $|d|<\eta$ and
outside $\mathbb Q v+\mathbb Q w$, again by discreteness near zero.
Thus $d=a v+b w$ with $0<a,b<1$. In both cases no positive multiple of
$d$ is an integer combination of $v,w$.

Let $K=\{p+t_1v+t_2w+t_3d:0\le t_1,t_2,t_3\le1\}$. In the line
case $K\subseteq J$, since $|v-V|+|d|<2\eta<\ell/4$ and $v,d$ point
forward. In the tube case every point of $K$ is within
$|v-V|+|w|+|d|<3\eta<\Delta$ of $p+t_1V\in I$, so $K\subseteq U$.
The compact set $K$ has finite covers at $r$ for the short shifts
$h,w,d$ by the construction above. The zero shift uses the empty word.
To translate the face spanned by $w,d$ by $v=Nh$, repeat the cover for
$h$ a total of $N$ times. Each intermediate starting point stays in $K$
because its coefficient of $v$ is $j/N$ at step $j$. There are only
finitely many concatenations. The covers for $w,d$ already work on their
respective starting faces.
[Repetition of a word cover](../TDCSG/Family/SplitCubeScale.lean)

This gives a split cube of width at least $\ell/4$. In either case the
segment used to define $\ell$ was fixed at $R$, so the same positive
width bound works at every $r>R$.
