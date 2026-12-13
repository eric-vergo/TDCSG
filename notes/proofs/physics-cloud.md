# Exact fivefold orbits and golden deflations

Authors: Eric Vergo, OpenAI GPT-6.3 Astra

Write $D_r$ for the union of the two closed radius-$r$ disks centred at
$\pm1$. Put $\zeta=e^{2\pi i/5}$, $E=\zeta-\zeta^2$, $p=-E$,
$\tau=\varphi-1=1/\varphi$ and $M=2E\mathbb Z[\zeta]$. Define

$$A(z)=\bigcup_{i=0}^4 \left(\zeta^i(z+1)-1+M\right).$$

The five cosets can coincide. For example $A(-1)=-1+M$.
Two different thresholds govern how much of this set the disk dynamics can reach.

* **Local.** Write $R=\sqrt{3+\varphi}$. For $r>R$, the orbit of $p$
  agrees with $A(p)$ throughout the open ball $B(p,r-R)$. Every affine
  action in this description has a word there starting at $p$ whose
  intermediate disk tests are all strict.
* **Global.** Fix any $r>0$ and any $z\in D_r$. Then

$$\operatorname{Orb}_r(z)=D_r\cap A(z)
  \quad\Longleftrightarrow\quad r\ge 2\sqrt{4-\sqrt5}.$$

  In particular every seed misses some affine endpoint below this second
  threshold. At the threshold itself even boundary contacts are included.

[Cloud.lean](../../TDCSG/Physics/Cloud.lean) proves the local statement in
`mem_orbit_iff_cyclotomic` and `strict_word_of_near`.
[CloudGlobal.lean](../../TDCSG/Physics/CloudGlobal.lean) proves the global
statement in `orbit_classification_iff`. All names below are in
`TDCSG.Five` unless otherwise indicated.

## A uniform supply of translations

The critical chord carries translations by $u=2E\tau$ and $\tau u$,
valid respectively on $[p,p+\tau u]$ and $[p,p+u]$, with a choice of
word at each point. The same pair of properties holds with $u$ replaced
by $\tau u$. Indeed, on $[p,p+\tau u]$ first move by $u$, then undo
the move by $\tau u$ from the desired endpoint. That endpoint is displaced
by $(1-\tau)u=\tau^2u$ and lies in $[p,p+u]$. The other translation
works on the shorter segment by restriction. This proves
`chordScale_word` for every $2E\tau^k$, $k\ge1$, already at $R$.

The return at $p$ with phase $\zeta$ gives four rotated copies of each
short shift after an arbitrarily small radius increase. The general
argument is `TDCSG.Family.word_of_fourShifts`. The bounded partial sums
lemma in [FrameChord.lean](../../TDCSG/CriticalRadius/FrameChord.lean)
allows arbitrary integer coefficients provided the final displacement
is short. The four copies span exactly $M$ since $\tau$ and its inverse
belong to $\mathbb Z[\zeta]$ and $1+\zeta+\cdots+\zeta^4=0$.

For **any** $0<\rho<r-R$ choose one test radius $s<r$. For each $d\in M$
there is one word translating by $d$ valid at $s$ for every starting
point $y$ with $y,y+d\in\overline B(p,\rho)$ (`cyclotomic_lens`).
To see why the full radius increment works, split $d$ into $\tau d$
and $\tau^2d$ recursively until all pieces fit the short-shift bound
at radius below $r-\rho$. The subdivision points stay on the segment.
Translating the starting test point from $p$ to each subdivision point
costs at most $\rho$ in radius. The word depends only on $d$.

The converse follows from `globalWord_form`. Each unrestricted affine
word has the form $z\mapsto\zeta^i(z+1)-1+d$ with $d\in M$, as one
checks on the four letters and under composition. Evaluation at $-1$
forces every pure translation into $M$. To realise a prescribed phase
near $p$, first take a near return of that phase. Its endpoint and the
desired endpoint differ by an element of $M$, so the translation just
proved finishes the move.

The threshold for uniform translations is sharp (`cyclotomic_words_iff`).
Even allowing closed tests, a fixed positive ball on which every small
module displacement acts would give arbitrarily short nonzero translations
valid at two fixed distinct points. [WideWord.lean](../../TDCSG/Family/WideWord.lean)
excludes this at and below $R$.

## One orbit containing every finite cyclotomic pattern

For any finite $S\subset\mathbb Z[\zeta]$ and $r>R$, all sufficiently
large $k$ give the whole pattern $p+2E\tau^kS$ in the same orbit.
One word for each directed difference works at every vertex, with a
common test radius below $r$ (`eventually_cyclotomic_patch`).
The multiplier is nonzero and tends to zero.

In particular, place one vertex of a connected finite Penrose rhomb patch
at zero, normalise the edge length to one and align a ray with the positive
real axis. Every edge vector is a power of $-\zeta^3$, so summing along
paths puts every vertex in $\mathbb Z[\zeta]$. This geometric reduction
applies equally to unmatched rhombs. The theorem supplies vertices and
words carrying one vertex to another. It imposes no matching rule and
makes no claim that intermediate turns follow the drawn edges.
See [the explicit fans](physics-rhombs.md) for separate local arrow tests.

## From dense orbits to exact orbits

Above and at the necklace radius, [FiveEndpoint.lean](../../TDCSG/Supercritical/FiveEndpoint.lean)
and monotonicity give density from every seed. Given an unrestricted
affine word $w$ taking $z$ to $q$ in the union, use valid words $a,b$ to
bring $z,q$ respectively within $(r-R)/4$ of $p$. The isometry
$b\circ w\circ a^{-1}$ moves $p$ by less than $(r-R)/2$. Realise it
at $p$ using the local theorem at radius $(r+R)/2$. There is enough
slack for the same word at $a(z)$. Prepending $a$ and appending the
inverse of $b$ gives a valid representative with exactly the original
global action (`valid_word_of_mem_closedUnion`).

Conversely, suppose the classification holds for one seed below the
necklace radius. Its dense orbit at the necklace radius lies in $A(z)$.
Restrict that orbit to the smaller open disks. It remains dense there
and the assumed classification includes every one of those points.
This contradicts the absence of any dense orbit below the threshold.

Two immediate consequences are useful. For $r$ strictly above the necklace
radius and both endpoints in the open disks, shrink $r$ slightly while
retaining the endpoints and the threshold. The representative then passes
strict tests at $r$. Also, at an endpoint in either disk, five successive
forward turns in that disk preserve the affine action and reverse the
lift sign. This follows from `bundleWord_insert` in
[SpinTransport.lean](../../TDCSG/Physics/SpinTransport.lean), applied to
the remaining word, which may be empty.
