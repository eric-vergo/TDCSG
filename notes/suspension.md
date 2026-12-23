# Square-tiled returns at the critical radius of two disk rotations

Eric Vergo and OpenAI GPT-6.3 Astra

**Theorem 1 (sharp threshold).** Fix $n\in\{5,8,10,12\}$ and any gluing
of $d>0$ unit squares by horizontal and vertical permutations. The following
are equivalent.

1. For some irrational $0<s<1$, the labelled bottom-edge return in direction
   $(s,1)$ can be realized by finitely many legal disk words at radius $r$.
2. The two-disk group $GG_n(r)$ is infinite.
3. $r\ge r_c(n)$, the critical radius of that group.

**Uniform form.** For each $n,d$ as above, a single irrational speed $s$,
a single injective placement $P(i,u)=a+(i+u)D$ in the plane and one finite
set of words work for **all** pairs of gluing permutations on $d$ labels.
For each gluing and each state we can choose the word once and use it at
**every** $r\ge r_c(n)$. Thus the first radius of infinitude already
supports selected returns from connected surfaces of every positive genus.

The theorem concerns a choice of word at each placed point. Other words
remain free to reach other points. Even a chosen word may visit the section
before its last letter. The sharp implication is the existence of these
specific dynamics at equality. We prove this by placing every labelled
edge along one chord that already carries an irrational rotation.

[Sharp threshold proof](proofs/suspension-threshold.md) ·
[Lean statements](../TDCSG/Suspension/Threshold.lean) in
`TDCSG.Suspension.Origami`, especially `realized_iff`,
`realized_iff_infinite_GG`, `realize_affine_uniform` and `realize_above_uniform`.

## 1. What is realized

In the system of [Hearn, Kretschmer, Rokicki, Streeter and Vergo](https://arxiv.org/abs/2302.12950),
$a,b$ rotate the closed disks of radius $r$ about $-1,1$, respectively,
clockwise by $2\pi/n$. Each fixes the complement of its disk. We read
words left to right, writing $A,B$ for inverses. A word is **legal** at
a point if the input to each letter lies in that letter's disk. The
**cost** is the largest required distance to a centre along the sequence
of unrestricted plane rotations, with cost zero for the empty word.
Legality guarantees that the affine motion computed on the plane gives
the actual endpoint. It persists as the disks expand, since all the
same intermediate points still pass the tests.

Glue the right side of square $i$ to the left side of $h(i)$ and the
top to the bottom of $v(i)$ by translations. Write $\{x\}$ for fractional
part. On labelled bottom edges $X_d=\{0,\ldots,d-1\}\times[0,1)$ set

$$
F_s(i,u)=\left(v h^{\lfloor u+s\rfloor}(i),\{u+s\}\right).
$$

On regular trajectories the next bottom edge occurs at time one by the
vertical coordinate. The path crosses a right edge first if $u+s>1$.
At $u+s=1$ take the right-hand limit, crossing right then up. A point
$(i,0)$ records an outgoing sector even if several corners coincide on
the surface. At a singularity this convention supplies a continuation
where the flat flow has no canonical one. The completed map is bijective.
Recover $u$ by subtracting $s$ modulo one, then undo $v$ and the known
power of $h$. See [the corner and inverse proofs](../TDCSG/Suspension/Origami.lean).

This is the skew product over a rotation in
[Johnson, Lemma 2](https://arxiv.org/pdf/1605.05659#page=8), with his
slope $1/s$ and integer part of the horizontal displacement zero.
For the general construction of a surface by suspending an interval
exchange see [Boissy and Lanneau, §3.2](https://arxiv.org/pdf/1005.4148).
Here the gluing is given. The additional question is whether two specified
disk rotations can execute its return, including the selected boundary
values, at the smallest possible radius.

A [realization](../TDCSG/Suspension/OrigamiRealize.lean) consists of an
injection $P:X_d\to\mathbb C$ and a finite word set $W$ such that for every
$p\in X_d$ some $w\in W$ is legal at $P(p)$ and sends it to $P(F_s p)$.
The definition imposes no regularity on $P$. The affine placement in the
uniform result is a conclusion of the construction.

**Necessity.** From any state the successive phases are $\{u+ks\}$.
Irrationality makes them pairwise distinct. Concatenation therefore puts
infinitely many distinct points in the disk orbit of **each** placed point.
For positive degree this gives an infinite group, hence $r\ge r_c(n)$
by definition of the infimum. This argument works at every order.
At degree zero the empty placement works at every radius.
[Lean proof](../TDCSG/Suspension/ThresholdBasic.lean)

## 2. From one rotation to every gluing

Suppose an injective chart $Q:[0,1)\to\mathbb C$ carries
$R_\tau x=\{x+\tau\}$ by a finite set of legal words, with $\tau$
irrational. By density choose a positive integer $k$ and put

$$
0<L=\{k\tau\}<\frac1{d+1},\qquad
N=\lfloor 1/L\rfloor+1,\qquad s=N-1/L.
$$

Then $s$ is irrational in $(0,1)$. Place $(i,u)$ at $Q(L(i+u))$.
The half-open intervals are disjoint, and an affine $Q$ gives the
stated affine placement. For $(j,w)=F_s(i,u)$ write $f=\lfloor u+s\rfloor$
and $m=N+j-i-f$. The key identity is

$$
L(i+u)+mL=1+L(j+w).
$$

Indeed $w=u+s-f$ and $L(N-s)=1$. Since $N>d$ and $f\in\{0,1\}$,
we have $1\le m\le N+d$. Thus $mk$ forward rotation steps reach the
required point even when $j<i$. Concatenating at most $(N+d)k$ members
of a finite set yields a finite set independent of $h,v$. Each word
starts at the endpoint of the previous one, so every intermediate
disk test holds. Running this construction at the critical radius
proves the uniform assertion once we supply the four charts below.
[Arithmetic of the packing](../TDCSG/Suspension/OrigamiPack.lean) ·
[Concatenation proof](../TDCSG/Suspension/OrigamiRealize.lean)

**A skipped visit (written example).** Take $\tau=(\sqrt5-1)/2$, $d=5$, $k=5$. Then
$L=5\tau-3$, $N=12$ and $s=4-5\tau$. On the staircase with
$h=(0\ 1)(2\ 3)$ and $v=(1\ 2)(3\ 4)$, start at $(0,1/2)$.
Here $f=1$, $j=2$, $m=13$. The selected step takes 65 original
rotations. After just five it already passes through $(1,1/2)$ in
packed coordinates. Thus the first return on the square surface can
be represented by a later visit in the disks. The definition allows
any intervening visits. Each fixed packing has a uniform bound on
the number of original steps. Variable bounded advances are also
studied as [bounded speedups by Alvin, Ash and Ormes](https://arxiv.org/abs/1610.03537).
Their setting involves minimal Cantor systems. Here we advance on
a union of half-open intervals inside a rotation.

## 3. The four critical charts

Put $\varphi=(1+\sqrt5)/2$. The last two columns describe the original
chord before packing. The [critical radius theorems](../TDCSG/CriticalRadius/Statements.lean)
supply the second column.

| Order | $r_c(n)$ | $\tau$ | Number of listed words |
|---|---|---|---:|
| 5 | $\sqrt{3+\varphi}$ | $\alpha=1/\varphi$ | 3 |
| 8 | $\sqrt{10-5\sqrt2}$ | $2-\sqrt2$ | 5 |
| 10 | $\sqrt{4-\varphi}$ | $\beta=1/(\varphi+2)$ | 3 |
| 12 | $\sqrt{40-22\sqrt3}$ | $\sqrt3/3$ | 4 |

At five and ten the chart is $Q(x)=(2x-1)HV$. With
$\zeta=\exp(2\pi i/5)$ take $(H,V)=(1,\zeta-\zeta^2)$ and
$(\sqrt5,\zeta^2)$ respectively. Split at $(1-\tau)/2$ and $1-\tau$,
taking the right branch at equality. The lists are
`AABAB`, `ababb`, `abaBAB` and `bbAB`, `abAA`, `aaaBBB`,
respectively. For $D_0=2HV$ the first two words translate by
$\tau D_0$ and the third by $(\tau-1)D_0$. The first switch changes the
itinerary even though the displacement stays fixed. At the second
switch the physical representatives $HV$ and $-HV$ are distinct.
For instance, the middle fivefold word reaches $HV$ there with slack.
The chosen last word reaches $-HV$ and touches the boundary.

At eight and twelve the original tables of partial returns have
overlapping domains of positive length on which slopes $+1$ and $-1$
compete. Selecting all rows would give multiple values. One or two
rows at a time suffice to assemble translations on consecutive
pieces of a chord based at the critical seed $p^*$. For a chart
$Q(x)=p^*+xD_0$, the first two pieces realize $+\tau D_0$ and all
remaining pieces realize $-(1-\tau)D_0$. At all four orders the check
uses closed endpoints. Each prefix acts affinely on the plane, so
convexity supplies all intermediate disk tests on the whole piece.
This gives $R_\tau$ on the half-open chart and completes Theorem 1.
[Five and ten, including contact at each letter](proofs/suspension-itinerary.md) ·
[Eight and twelve, including the exact row lists](proofs/suspension-partial.md)

**Relation to split chords.** The earlier
[split-chord criterion](../TDCSG/Family/WordCover.lean) supplies finite
word covers translating $[p,p+v]$ by $u$ and $[p,p+u]$ by $v$, where
$u\ne0$ and $v=cu$ for irrational $c>0$. On $p+[0,1)(u+v)$ use the
first cover before $p+v$ and reverse the second on its translated image
from $p+v$ onward. Reversal is legal because each turn preserves
distance to its centre. This gives the rotation $1/(1+c)$, hence the
same packing argument.

Conversely, **at any order a finite legal realization of an irrational
rotation on an affine chord at the critical radius forces that radius
to be algebraic**. For $Q(x)=p+xD$ with $D\ne0$, take $u=\tau D$ and
$v=(1-\tau)D$. Reverse the wrapping words to obtain the second cover.
At any point of either closed branch, some word works on a sequence
of distinct phases approaching it, by finiteness. The disk tests are
closed, and agreement at two points determines a complex affine map. This gives
the split chord and the [algebraicity corollary](../TDCSG/Suspension/Split.lean)
`AffineReturn.isAlgebraic_criticalRadius`.

The [quartic split chords](../TDCSG/Family/SplitChordOrders.lean) were
used to establish algebraicity. The proof of Theorem 1 uses explicit
charts, so it also retains the chosen coordinates and words. A general
[algebraic slice walk](critical-radius/interval-slices.md) only has to visit infinitely
many parameters. Realization requires a rule at every phase.

**Strictness.** Above $r_c$ all selected words from the critical
construction have slack. A stronger requirement asks for two fixed
translations, both strictly legal throughout the closed ball of radius
$|D_0|$ about the chart origin. This forces $r>r_c$ in any order.
Compactness bounds both continuous costs strictly below $r$, giving
an infinite orbit at a smaller radius. At eight and twelve this
stronger requirement is attained at every larger radius, with
respective speeds $1/\sqrt2$ and $1/(3-\sqrt3)$. The
[geometric orbit argument](proofs/suspension-geometric.md) pairs
repeated rotation factors along a sequence $p+\varepsilon^i V$ to
produce arbitrarily small translations in ratio $-\varepsilon$.
This distinction leaves room at equality for the closed tests on
separate pieces used above.

## 4. Sufficient radii at other orders

**Theorem 2.** Every finite square gluing admits an irrational selected
return at order seven for $r\ge1.623576492$, and at every order $n\ge7$
for $r\ge29$. These are sufficient bounds. In particular the exact
value of $r_c(7)$ remains open.

Write $c=2\cos(2\pi/n)$ and $v=2(1-\exp(-2\pi i/n))$. At radius 29
the words `Ab` and `ABaaaB` translate by $v$ and $-cv$ on the segment
$t(1+c)v$, $0\le t<1$. The algebraic integer $c$ lies strictly between
1 and 2, so the resulting rotation by $1/(1+c)$ is irrational.
At seven the [close pair](order-seven/seven-close-pair.md) allows two successive
scaled copies of the action, first to radius $1.62361$ and then to
$1.623576492$. A finite list of words simulates each model word,
with the choice depending on the point. The scale multiplies the
chord vector and leaves the normalized step unchanged.

There is a subtlety in passing to larger disks. A simulated letter
that acts as the identity outside its disk may start moving its input.
At each phase erase all letters whose disk tests fail during the
simulation at the bound. The remaining subword is legal and has the same endpoint.
There are finitely many subwords to consider. Now enlargement preserves
the chosen action, so §2 applies. See [the proof with margins](proofs/suspension-seven.md)
and [`Origami.realize_seven` and `Origami.realize_of_seven_le`](../TDCSG/Suspension/Seven.lean).

Together with the [classification of orders](../TDCSG/CriticalRadius/Nonempty.lean),
this gives a written corollary for any fixed nonempty gluing. Some radius admits
an irrational realization exactly at $n=5$ and $n\ge7$. The remaining
sharp question is whether infinitude at a *given* radius suffices
outside the four orders of Theorem 1.

## 5. Genus and a second placement

For $g\ge0$ take $d=2g+1$ labels modulo $d$ and set $h(i)=i+g$,
$v(i)=-i$. These are permutations of the labels. Every edge is glued
by translation. Traversing four consecutive corner sectors takes a
bottom-left corner to the bottom-left corner labelled

$$
h v h^{-1}v^{-1}(i)=i+2g=i-1\pmod d.
$$

There is one cycle. Thus the gluing is transitive and there is one
vertex. With $2d$ edges and $d$ faces the Euler characteristic is
$1-d=-2g$. Lean verifies the side pairings, link traversal, transitivity
and counts in [OrigamiCells](../TDCSG/Suspension/OrigamiCells.lean)
and [OrigamiExamples](../TDCSG/Suspension/OrigamiExamples.lean).
The theorem `dihedral_realized_iff` joins these conclusions to Theorem 1.

The topological interpretation is a written argument. The glued edge
interiors have disk neighborhoods. At the vertex a circular link
gives a disk with flat angle $2\pi d$. Translation charts orient the
surface and transitivity connects it. The compact surface therefore has
genus $1-\chi/2=g+1$. This uses the standard commutator calculation of
[Ralston and Troubetzkoy, Theorem A.1](https://arxiv.org/pdf/1201.3738#page=18),
up to choice of starting sector and orientation. The genus belongs to
the surface whose return we selected. The same two disks admit all
these choices at once.

At order five and $d\le5$ we can keep the original speed $\alpha$
by using [five rotated sections](proofs/suspension-sheets.md).
Put $E=\zeta-\zeta^2$ and $S_j(t)=1+\zeta^j(tE-1)$ for $-1\le t<1$.
Distinct labels could meet only at parameters $(\varphi-1,1)$ or
$(0,\varphi)$ up to swapping the sections. Both are excluded. From
label $i$ take $i$ clockwise right turns, apply the chord word at
$t=2u-1$, then take $j$ inverse right turns to the destination label.
The literal length is $i+5+\lfloor u+\alpha\rfloor+j$. The cost is the
maximum over the three blocks. The affine multiplier $\zeta^{j-i}$
telescopes along a journey. This gives extra data for the three-square
L and five-square staircase. The genus formula gives two and three respectively.
[Word and cell calculations](proofs/suspension-origami.md)

## 6. Three clocks on the golden chords

**One tick per return.** On the unit torus let
$F_\tau^t(x,y)=(x+\tau t,y+t)$ modulo one. The first return to $y=0$
is at $t=1$. Since $\alpha+5\beta=2$, the map
$C(x,y)=(-5x+2y,y)$ takes the tenfold flow to the fivefold flow at
equal times. It is a five-sheeted covering with deck transformations
$(x,y)\mapsto(x+j/5,y)$. Each of the three marks
$0,(1-\tau)/2,1-\tau$ goes to its counterpart. Exactly one lift of
each target mark is marked.

**One tick per disk letter.** Set $(a,b,\tau)=(5,1,\alpha)$ or
$(4,2,\beta)$. Without cancelling letters, $k$ prescribed returns from
phase $x$ take

$$
\ell_k(x)=ak+b\lfloor x+k\tau\rfloor
=k(a+b\tau)+b(x-R_\tau^k x).
$$

Each wrap contributes the difference of consecutive floors. With
$M=a+b\tau$ the flow $G^t=F_\tau^{t/M}$ on the same torus has first
return time $\ell_1(x)$ to the displaced section $G^{-bx}(x,0)$.
This uses a half-open coordinate with a jump at the seam. The fivefold
length exceeds the tenfold length by more than $k-3$ for any starting
phases. The cover changes letter time by $M_5/M_{10}$. No integral
matrix intertwines the two letter flows at unchanged time. Its bottom
row $(c,d)$ would require
$c\beta+d=M_{10}/M_5=(6+34\beta)/19$, impossible by irrationality.

**One tick per induced return.** Induction records the first positive
visit of a rotation to a smaller interval. If $1/t=a+\sigma$ with
$a\ge1$ integral and $0<\sigma<1$, the first return of $R_t$ from
$tu$ to $[0,t)$ takes $a+\mathbf1_{u<\sigma}$ steps and gives
$R_{-\sigma}u$ after rescaling. The negative step gives $R_\sigma$
in $a+\mathbf1_{u+\sigma\ge1}$ steps. The digits
$1/\alpha=1+\alpha$ and $1/\beta=3+\alpha$ yield $R_{-\alpha}$
after three inductions on bases of lengths $\alpha^3$ and
$\beta\alpha^2$. Each subsequent triple in the golden tail reverses
the sign and contracts by $\varphi^{-3}$. The extra word switch
appears at normalized coordinate $(1+\alpha)/2$ in the fivefold base
and one rotation above that coordinate in the tenfold tower. This
explains a one-dimensional scale. Planar similarity of the disk
boundaries would require additional information.
[Signed induction and letter sums](proofs/suspension-induction.md)

**The obstruction on the disks.** Under the section projection
$x\mapsto\{-5x\}$, the tenfold phases $0,1/5,4/5$ all map to zero.
The first two prescribe the same word with different costs. The last
uses six letters in place of four and gives a different translation.
At criticality the left generator fixes the point at phase zero and
the right generator fixes the point at phase $4/5$. Any extension
intertwining these generators with two target functions would make
both functions fix the common image. The fiber then contains the
whole orbit of the point at phase zero, since the generators have
finite order. That orbit reaches phase $\beta$, which projects to
$\alpha\ne0$. This rules out any such extension of the specified
projection. [Covering, letter flow and obstruction](proofs/suspension-torus.md)

## 7. Transport of analytic elements

A germ records a holomorphic function near a marked base point up to
local equality. A word of cost strictly below $r$ acts on a neighborhood
by its affine motion. If the multiplier is $q$, composing the germ with
the inverse motion multiplies the centered Taylor coefficient of order
$j$ by $q^{-j}$. Thus the golden chord translations preserve every
centered coefficient. A boundary contact certifies only the endpoint
test for that letter. The cost pertains to the prescribed path, with
no minimization over words realizing the same motion.

For the golden chord of vector $D_0$ the displacement after $k$ steps
from $x$ is $\rho_\tau(\lfloor x+k\tau\rfloor,k)$, where

$$
\rho_\tau(m,k)=(k\tau-m)D_0.
$$

On the full integer lattice this is injective with dense image along
its line. The selected displacements stay bounded. The lift of $C$
sends $(m,k)$ to $(2k-5m,k)$, so the scalar $k\tau-m$ changes by a
factor $-5$ from $\beta$ to $\alpha$. The real-linear function
$(\tau\Im z-\Re z)D_0$ has exactly these lattice increments and is
constant along the lifted flow. An entire function with these increments
would have doubly periodic derivative, hence constant derivative by
Liouville. Its slope would have to be both $-D_0$ and $\tau D_0/i$.

Analytic continuation uses a separately specified continuous path and
a lift through germs locally represented by a common function. See
[Rainer, §6](https://www.mat.univie.ac.at/~armin/lect/Riemann_surfaces.pdf#page=25)
and [the path algebra of germs](holonomy.md). For a comparison where
a class of admissible paths determines a universal Riemann surface,
see [Kamimoto and Sauzin](https://arxiv.org/pdf/1610.05453). Here the
disk tests constrain a discrete list of turns. They supply no such path.
The plane covers the suspension torus, so a torus loop can lift to
distinct plane endpoints separated by a lattice vector. A loop testing
branch change in the plane must end at its initial base. In fact there
is no continuous open map from the compact torus to the space of
analytic elements, since projection would give a nonempty compact open
subset of the plane.

Let a strict chord path translate $z$ to $z+\Delta$. When continuation
of $[u]_z$ along a given plane path reaches $[v]_{z+\Delta}$, it agrees
with the motion exactly when all centered Taylor coefficients match.
Once one path works, another works precisely when following the second
and reversing the first lifts back to the starting germ. Two useful
specializations follow.

1. For entire $u$, agreement means that $\Delta$ is a period by analytic
   uniqueness. Agreement for both possible one-step displacements forces
   constancy by density on a line and the identity theorem.
2. For a branch $q\circ u=f$ with $q,f$ entire and $q$ locally injective
   at $u(z)$, the test reduces to $v(z+\Delta)=u(z)$ and periodicity of
   $f$ by $\Delta$. The period gives equal compositions near the endpoint.
   Equality at the center lets us cancel $q$ locally. As a written
   example, for logarithms $q=\exp$ and $f$ is the identity, so every
   nonzero displacement fails even along a path avoiding zero.

[Analytic proofs and Lean references](proofs/suspension-analytic.md)

## 8. Experiments and open questions

The [reproducible search](proofs/suspension-partial.md#reproducing-the-search)
at eight and twelve fixes the left endpoint and tests translation pairs
from the tabulated rows. At both orders a single row per path gives
no pair. Allowing up to two gives two pairs, or four with inverses.
These counts describe that finite search. The Lean proof separately
checks the chosen words at closed endpoints. Minimality among
arbitrary words remains open.

Three extensions would clarify the scope of the threshold. Can the
order-seven chord reach the exact critical radius? Can one preserve a
prescribed irrational direction for unbounded degree? Can one impose
avoidance of the section at every proper nonempty word prefix? The
[research directions](planning/suspension-plan.md) give concrete tests for each.
