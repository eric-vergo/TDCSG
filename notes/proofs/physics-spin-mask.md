# Spin signs and permutation words on strict disk registers

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

[Signed words](../../TDCSG/Physics/SpinMaskWord.lean) ·
[Strict geometry](../../TDCSG/Physics/SpinMaskGeometry.lean) ·
[All-radius spin masks](../../TDCSG/Physics/SpinMask.lean) ·
[One-contact compiler](../../TDCSG/Physics/SpinMaskCompiler.lean) ·
[Actual disk replay](../../scripts/physics/SpinMask.lean)

Let $A,B$ have orders $N,M\ge2$, common radius $r$, and centres
$-1,1$. Products act rightmost first. Positive lifts use the
clockwise half-angle. A negative power uses the inverse lift.
A strict test uses an input away from the rim.

## Spin selection at every overlapping radius

A full lifted turn about a disk fixes the plane and negates its
fibres, including the rim. After an access word $u$, perform a
full turn and undo $u$. The sign tests membership at the transported
point. The access phases cancel because the fibre maps are linear
and the sign is scalar. Products of signs take the symmetric difference
of their supports. [Full turns and conjugation](../../TDCSG/Family/SpinLift.lean)

Take a left cycle $P_i=-1+v e^{-2\pi i i/N}$ with $v$
approaching $2-r$ from the side where $|v|>|2-r|$.
At tangency, the difference of the right squared distance and
$r^2$ is $4(2-r)(1-\cos(2\pi i/N))$, strictly nonzero for $i\ne0$.
The perturbation makes the result at $i=0$ opposite to the others.
Thus the right full turn, or its product with the left full turn
above two, negates a singleton. The entire cycle stays strictly
inside the left disk.

At $r=2$, centre a circle of radius $\rho>0$ on an angular block
of $b$ sites with $2b\le N\le 2(b+1)$ and $b>0$. The smallest
cosine on the block is $\cos((b-1)\pi/N)>0$. Off the block the
cosine is at most $\cos((b+1)\pi/N)\le0$. For small $\rho$,
the right test $\rho<4\cos\theta$ selects exactly the block.
In particular $b=\lfloor N/2\rfloor$ always works. Put
$D=B^{\lfloor M/2\rfloor}$ and $C=DAD^{-1}$. The corresponding
rigid right moves displace the left centre by
$d=4\sin(\pi\lfloor M/2\rfloor/M)\ge\sqrt{12}$. When
$\rho<\sqrt{12}-2$, both signed right powers move every marked
$P_i$ strictly outside the left disk. On the unmarked sites
both powers are idle. Thus $C$ fixes the marked sites and sends
an unmarked $P_i$ to $D P_{i+1}$. The sole left-cycle site
whose image leaves the left disk immediately precedes the block.
The word $A^N C^{-1} A^N C$ flips its sign. This includes
width three at $N=6$, where the cyclic flag matrix is singular.

Shifting the access words by powers of $A$ gives every singleton.
Composing them realizes each sign pattern with global planar
identity. All tests are strict and the signs persist on open
neighborhoods. Lean's `exists_masks` gives an injective cyclic
register and one word for every subset, for both orders at least
two and all $r>1$. At $r=1$ the strict overlap is empty.

## One marked site and one spare

For $1<r<2$, use the radial placement with marked $z=P_0$.
Write $D=B^k$, $k=\lfloor M/2\rfloor$. The same argument uses
any $k$ with $\cos(2\pi k/M)\le0$, including an exact right
angle. With $t=2-v>0$, the squared left distance of
$B^{\pm k}z$ is $4+t^2-4t\cos(2\pi k/M)>r^2$. Set $y=Dz$,
$y'=D^{-1}z$, and $K_i=DA^iD^{-1}A^{-i}$ for $1\le i<N$.

| Input | After $A^{-i}$ | After $D^{-1}$ | After $A^i$ | After $D$ |
| --- | --- | --- | --- | --- |
| $z$ | $P_{-i}$ | $P_{-i}$ | $z$ | $y$ |
| $y$ | $y$ | $z$ | $P_i$ | $P_i$ |
| $P_i$ | $z$ | $y'$ | $y'$ | $z$ |
| $P_j$, $j\notin\{0,i\}$ | $P_{j-i}$ | $P_{j-i}$ | $P_j$ | $P_j$ |

The equations hold for arbitrary spinors in the frames transported
by $A^i$ at $P_i$ and $D$ at $y$. For example, the left powers
on $P_j$ are literal inverses on the bundle even when a path
wraps past zero. On $P_i$, both cancellations occur at their specified
frames. Strict tests persist over sufficiently small neighborhoods,
where the same calculation preserves local offsets in the corresponding
rigid frames. Replacing $A^{-i}$ by $A^{N-i}$ fixes the position
map and adds one full-turn sign at inputs in the left disk.
Lean's `positive_completion` gives the general block identity.

For $i\ne j$, $K_i^{-1}K_jK_i^{-1}=(z\,y)(P_i\,P_j)$.
A supplied permutation of $s$ distinct working sites uses at most
$s-1$ such swaps, each using at most $6(N-1+k)$ signed single
turns. The spare swap is forced for odd target permutations
among words in the $K_i$ preserving the working and spare subsets,
since each $K_i$ is an even permutation of the whole register.
At an odd prime $p$, the unit multiplier's sign is $(u/p)$ by Zolotarev's
lemma and the spare's left membership reads it. Averaging uniformly
over unit words gives the nonunit value zero by pairing with
a nonsquare. At two the sole unit has positive sign and the average
is one. This compiler accepts a stride permutation as input.
The pulse table supplies arithmetic by a separate construction.
A spin sign requires a coherent phase reference. Spare parity
is an ordinary membership reading.
[Zolotarev](https://www.impan.pl/en/publishing-house/journals-and-series/colloquium-mathematicum/all/171/1/114830/a-remark-on-zolotarev-s-theorem) ·
[Pulse table](../../TDCSG/Physics/PulseMatrix.lean)

## Larger strict registers at and above two

Lean verifies the two plane actions on the enlarged register,
strict geometric preparation at two, and preparation in the
uniform interval $2<r<1+\sqrt3$. The permutation group and sharper
radial interval below have written proofs. The replay checks
small cases on the actual disks.

Write $X_j$ for the marked block, $U_i$ for its contiguous
complement, and $Y_j=DX_j$, with $|U|=a$ and $|X|=|Y|=b$.
Order the left cycle starting at the first unmarked site after
the block. The two cycles of $A,C$ are
$(U_0,\ldots,U_{a-1},X_0,\ldots,X_{b-1})$ and
$(U_0,\ldots,U_{a-1},Y_0,\ldots,Y_{b-1})$.
If $a=1$, commutators of their nontrivial powers are three-cycles
through the common site and one site in each private side. These
generate the alternating group. To adjoin a triple sharing two
sites with an already generated alternating group, conjugate by
the latter. For a triple sharing just one site, first conjugate
by a permutation moving that site and compose with the original
triple or its inverse to obtain one sharing two sites.

If $a\ge2$, the commutator is $(U_0\,U_1)(X_0\,Y_0)$.
Its conjugates by $A^i$ are $(i\,i+1)(i+a\,Y_0)$ in cyclic left
indices. Two disjoint translates of $\{0,1,a\}$ yield a single
three-cycle in the commutator of those double transpositions.
At most seven shifts are forbidden and $N=7,a=4$ also works
with shift two. The group is primitive. Any block in the group
action containing $Y_0$ is preserved by $A$. If it meets the
left cycle it contains that entire cycle, which has more than
half the points. Thus a proper block containing $Y_0$ lies in
the $Y$ sites. Two sites in such a block agree on membership
in $Y$ after every $C$ shift. The contiguous binary record has
a single rising edge, so those two sites coincide. Transitivity
gives primitivity. Jordan's theorem gives the alternating
group. The image is alternating for odd $N$ and symmetric
for even $N$.
[Jordan's three-cycle theorem](https://imperialcollegelondon.github.io/FLT/docs/Mathlib/GroupTheory/GroupAction/Jordan.html)

| $N$ | Chosen $b$ | Three-cycle word in order of execution |
| --- | --- | --- |
| 2 | 1 | AC |
| 3 | 1 | A |
| 4 | 1 | AAAC |
| 5 | 2 | AACAAC |
| 6 | 3 | AAAACAACAACAAC |
| 7 | 3 | AAAAAACAAACCAAAC |

At $N=4,b=2$ label $(U_0,U_1,X_0,X_1,Y_0,Y_1)$ by
$(1,2,4,3,\infty,0)$ in the projective line over $\mathbb F_5$.
Then $A(x)=2x$ and $C(x)=3/(x-2)$ in those labels.
The product $C^3ACA$ is translation by one, and
$AC(C^3ACA)^2$ is inversion. Translations, nonzero scalings
and inversion generate the entire projective linear group
by division of linear fractional functions. Its order is
$(25-1)(25-5)/4=120$. A nonidentity projective linear map
fixes at most two points, so there is no three-cycle on the
six-point register. Width one works on arbitrarily small
fourfold circles at two and removes this exception.

Transport frames along $A$ on $U,X$ starting at $U_0$, then
transport the $X$ frames along $D$ to $Y$. The common $U$
frames agree because $D$ is idle there. Each generator has one
negative edge at its cycle wrap. It follows that its $N$-th power
negates its entire support. Conjugate this mask by a three-cycle
with two selected sites and one unselected site. Their two masks
differ on two sites. The alternating action on unordered pairs
gives all two-site masks. At odd $N$ the odd-support mask gives
all masks. At even $N$ the parity of the number of signs equals
positional parity for both generators and hence for all their
words. The subgroup supplies precisely the even masks, which
suffice to clear every even permutation on the entire register,
including an odd working permutation accompanied by a spare swap.
At $M=2$, $B$ itself preserves this enlarged register. It swaps
each $X_j,Y_j$ with one reverse-edge frame sign, so its parities
agree as well. At even $N$ this is an obstruction for the whole
disk group on the enlarged register in that case.

For $2<r<(2+d)/2$ the complementary singleton gives $a=1$.
Choose the circle radius $\rho$ just above $r-2$ and below $d-r$.
A sharper sufficient interval comes from evaluating the limiting
circle at $s=r-2$. Put $\eta=e^{-2\pi i\lfloor M/2\rfloor/M}$,
$c=2(1-\eta)$, $d=|c|$, and let $g$ be the maximum of
$\Re(c\,\overline{\eta\zeta})$ over nontrivial $N$-th roots
$\zeta$. The smallest squared left distance of a marked image
is $d^2+s^2-2sg$. Reflection gives the same minimum for the other
direction. It exceeds $r^2=(s+2)^2$ when
$$
r < 2+\frac{d^2-4}{4+2g}.
$$
The root closest to the extreme direction gives $g\ge0$.
A small outward perturbation keeps the strict exits and opens
the omitted rim test. Here $g=d$ precisely when the extreme
direction is a root. At even $M$ this means even $N$. At odd
$M$ the direction has argument $\pi-\pi/(2M)$, giving exactly
$4M\mid N$. The resulting bounds include $r<3.5$ at
$(N,M)=(3,2)$ and $r<2.8$ at $(6,3)$. The interval concerns
this radial contact and its one conjugate reservoir.

## Reproduction and next tests

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.SpinMaskCompiler
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/SpinMask.lean
~~~

The script checks exact downstream instances for the sixfold mask,
the fivefold compiler and the right-angle exit. Its ten axiom
reports list only propext, Classical.choice and Quot.sound.
The numerical replay rejects every rim test in its floating-point
examples. It verifies all 64 sixfold sign patterns at radius
two for right orders two and three, the fivefold and sevenfold
spare readings, positive completion, the small three-cycles, the
fourfold width-two obstruction and the larger-radius examples
$r=3.4$ and $r=2.79$. Test an off-axis omitted singleton at
threefold order and right order two beyond $3.5$, and then a
second conjugate reservoir while keeping both spare sites.
Track the cost of compiling a supplied arithmetic permutation
separately from recovering the permutation from one pulse.
