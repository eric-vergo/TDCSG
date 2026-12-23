# A closed union of lines can leave only finite safe components

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A single forbidden set can break every orbit in a prescribed countable
family into finite components. This includes orbits dense in the
two disks when the radius allows them. Above onset the general
density guarantee for an infinite orbit covers the central disk
of radius $r-\operatorname{criticalRadius}(5)$. The forbidden
set can spare any prescribed finite set of sites. In the zero
orbit above onset, one such wall leaves banks of every width
accessible by safe paths. Their anchors must change as width grows.

## Statement

Use the closed equal disks centered at $-1,1$ of common radius $r$ and
the signed rotations of order five from [Hearn, Kretschmer, Rokicki,
Streeter and Vergo, *Two-Disk Compound Symmetry Groups*, p. 30](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=2).
A letter acts as the identity outside its disk. Write $O_r(x)$ for the
ordinary orbit and $C_r^D(a)$ for the endpoints of words from $a$ whose
every prefix avoids $D$. The empty and full prefixes count. In particular
$C_r^D(a)$ is empty for $a\in D$. Each edge can be reversed by its inverse
letter, so a surviving anchor gives the connected component in the induced
orbit graph. See [Safe and component](../../TDCSG/Walls/ThinWallBasic.lean).

**Theorem.** For any countable $S\subseteq\mathbb C$ and finite
$F\subseteq\mathbb C$ there exists a closed nowhere dense set $D$
disjoint from $F$, equal to a countable union of lines in five directions,
such that
$$
  x\in S,\qquad a\in\bigcup_s O_s(x)
  \quad\Longrightarrow\quad
  \left|\bigcup_r C_r^D(a)\right|<\infty .
$$
The finite bound may depend on $a$. Its initial access from $x$ can
pass through forbidden vertices. Both radius variables range over all
real numbers in Lean. The proof needs no lower bound on either one.

See [ThinWall](../../TDCSG/Walls/ThinWall.lean), namespace
`TDCSG.ThinWall`, `exists_common_wall`. The one-seed versions are
`exists_protected_wall` and `exists_wall`.

## The rotating lift

Put $\zeta=\exp(2\pi i/5)$ and $\varphi=(1+\sqrt5)/2$. Start at $x$
with $j=0$. At a point $z$, track $v=\zeta^jz-x$. For a turn about
$c=\pm1$ with factor $\zeta^d$, set $j'=j-d\bmod 5$. Then
$$
  \zeta^{j'} z' - \zeta^j z = c(\zeta^{j'}-\zeta^j).
$$
An idle step keeps $j$ fixed. For $i=0,1$ record $2\Re(\zeta^i v)$ as
$a_i+b_i\varphi$ with integral coefficients. The table
$$
  2\Re(\zeta^k)=2,\ \varphi-1,\ -\varphi,\ -\varphi,\ \varphi-1
  \qquad(k=0,\ldots,4)
$$
shows that each coefficient changes by at most four. The table follows
from [Cyclotomic](../../TDCSG/CriticalRadius/Five/Cyclotomic.lean).
Given the orientation, the two readings determine $z$ because
$\Im\zeta\ne0$. We need no uniqueness of the path or of its labels.

Write $P_j(z)=2\Re(\zeta^jz)$. At each step
$P_{i+j}(z)=P_i(x)+a_i+b_i\varphi$. We seek one closed countable set
$B$ of forbidden real readings such that each integer pair stays in a
finite box after the safe walk begins. This is `Traps` in
[ThinWallLift](../../TDCSG/Walls/ThinWallLift.lean).
Given such boxes, `finite_components` first lifts any access word to $a$,
then inducts along the safe word. The same two boxes and five orientations
bound every endpoint for all radii together.

## One convergent sequence for countably many shifts

First prescribe countably many shifts $t$ and finitely many protected
real readings $f$. On $\mathbb R/\mathbb Z$, choose a point $c$ and
closed neighborhood $V$ missing every $f-d\varphi$ for $d=0,\dots,4$.
Enumerate all pairs $(t,M)$ with $M\in\mathbb Z$, adding the zero shift
if needed. At index $i$ choose $N>M$ with $t+N\varphi$ in the interior
of $V$ and within $1/(i+1)$ of $c$ modulo one. Every forward tail is
dense by irrationality of $\varphi$. Lean uses Mathlib's
`AddCircle.denseRange_zsmul_coe_iff` and `denseRange_zsmul_iff_nsmul`.

These residues together with $c$ form a compact countable set $K$.
If $q$ is reduction modulo one, take
$$
  B_0=\bigcup_{d=0}^4\{u:q(u-d\varphi)\in K\}.
$$
This set is closed by continuity and countable since each fibre is an
integer translate. It misses the protected readings. For each shift $t$
there are arbitrarily large $N$ such that
$t+a+b\varphi\in B_0$ for **all** integers $a$ and $N\le b\le N+4$.
See [ThinWallBarrier](../../TDCSG/Walls/ThinWallBarrier.lean),
`exists_barrier`.

To trap both coefficients, let $H=\{\pm1,\pm(\varphi-1)\}$. Use all
shifts $sP_j(x)$ for $s\in H$, $x\in S$ and all five $j$, protecting
the same scaled readings from $F$. Put $B=\bigcup_{s\in H}s^{-1}B_0$.
The second coefficient of $s(a+b\varphi)$ runs through $b,-b,a,-a$
because
$$
  (\varphi-1)(a+b\varphi)=(b-a)+a\varphi .
$$
For each of the four signed coordinates choose a barrier above its
value at the anchor. A step crossing that threshold lands in the
forbidden band, since the increment is at most four. Thus the four
strict inequalities persist and give a finite box. The argument
does not require a physical bound on the disk radius.

Finally take $D=\bigcup_{j=0}^4 P_j^{-1}(B)$. This is closed, avoids
$F$, and consists of the lines $\zeta^{-j}(b/2+i\mathbb R)$, $b\in B$.
Each line has empty interior. Baire's theorem gives empty interior of
their countable union, hence nowhere density by closedness. See
`walls_lines`, `walls_closed` and `walls_nowhereDense`.

## Which quantifiers can change?

* **Changing anchors.** For $r>\operatorname{criticalRadius}(5)$ and
  $O_r(x)$ infinite, `bank_separation` applies
  [bank_any](../../TDCSG/Walls/PrefixSafe.lean) to the same wall.
  In every positive central crop and at every positive width $m$ there
  is a surviving anchor in the crop whose component supplies a
  [bank](censored-sweep.md) of $4m$ sites in the crop. Intermediate
  prefixes can leave the crop. At any fixed anchor even pooling safe
  endpoints over all radii gives a finite supply and a width cutoff by
  `bank_cutoff`. The grouping and affine tests remain supplied data.
* **Changing seeds.** For any meagre $D$, `residual_uncut` in
  [ThinWallDual](../../TDCSG/Walls/ThinWallDual.lean) gives a residual
  set of seeds with $C_r^D(x)=O_r(x)$ simultaneously for all positive
  common orders and all radii. Indeed the preimages of $D$ under the
  countably many unrestricted words are meagre, and discarding idle
  letters represents every orbit point by such a word. At five above
  onset `exists_uncut` gives such an infinite orbit arbitrarily near
  zero, dense throughout the central ball of radius
  $r-\operatorname{criticalRadius}(5)$.
* **Dropping closedness.** Restrict the wall to the union of the
  selected orbits over all radii. The same word argument makes this a
  countable set, and radius monotonicity keeps every tested prefix in
  that union. See `countable_saturation` and `exists_countable_wall`.
* **Repeats.** Finite components exclude an infinite simple path.
  Protect both endpoints of a turn to retain arbitrary repetitions of
  that turn followed by its inverse. The [public checks](../../scripts/walls/ThinWall.lean)
  prove `zero_banks`, `repeated_return` and `nearby`.

## Further questions

The [first-exit construction](wall-price.md) gives a closed wall of
finite length on every bounded disk. It retains finitely many exits
per anchor and includes the limiting lines. The [lower bound](wall-lower.md)
matches its order at large radii. Can analogous coefficient bounds
for orders eight, ten and twelve give the same simultaneous result?
