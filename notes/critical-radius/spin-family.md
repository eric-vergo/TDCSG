# Spin lifts and the two-disk family

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

A full turn fixes every point of a disk. In the spin lift, each clockwise step
of angle $2\pi/n$ has phase $e^{-\pi i/n}$, so after $n$ steps the lifted matrix
is $-I$ on the disk. Outside the disk it is $I$. This sign records membership
in the closed disk on the vector over each point. Conjugating the full turn
lets the sign test membership after an arbitrary word in the two-disk group.
[Matrix lift](../../TDCSG/Family/SpinMatrix.lean) · [Lifted words](../../TDCSG/Family/SpinLift.lean)

## Disk tests and algebraicity

A disk test asks whether $gp$ lies in one of the two closed disks, for a group
element $g$ and a point $p$. The signature of $p$ is the set of tests that answer
yes. The lifted word first moves by a lift of $g$, then turns $n$ times about
the tested centre, then undoes the lift of $g$. It fixes the base point and
negates the vector exactly when the test answers yes. Such sign permutations
commute, square to the identity, and distinguish distinct tested subsets of
the plane.
[Separating tests](../../TDCSG/Family/Separation.lean) · [Lifted words](../../TDCSG/Family/SpinLift.lean)

The algebraicity criterion is **finite isolation**. If a finite list of tests
has a unique solution in the plane, the positive radius is algebraic over
$\mathbb Q$ for nonzero integer order. Along those finitely many words each
active membership test pulls back under an affine map with algebraic
coefficients. The resulting centres form a finite set in the radius-$r$ disk
about the seed. If a smaller disk encloses the centres, moving the seed slightly
toward its centre preserves the active tests. Inactive tests persist in a
neighbourhood. Thus at a transcendental radius every finite list of answers
is shared by distinct points arbitrarily close to the seed.
[Finite isolation criterion](../../TDCSG/Family/FiniteTests.lean)

A compact set with a positive minimum enclosing radius has either antipodal
contacts or at least three distinct contacts. Two algebraic antipodes determine
the radius as half their distance. Three distinct algebraic contacts determine
it through their circumcircle. For an infinite orbit at the critical radius
the minimum enclosing disk is for the closure of the pulled-back active
centres. Limit contacts can escape the algebraic numbers, and general
critical-radius algebraicity remains open. Finite isolation is proved at the
known critical radii for chord seeds at orders five and ten and the boundary
seeds at orders eight and twelve. In each certificate two active word paths
give antipodal contact tests at the seed, forcing its uniqueness.
[Enclosing disk](../../TDCSG/CriticalRadius/EnclosingDisk.lean) · [Algebraic contacts](../../TDCSG/CriticalRadius/AlgebraicContacts.lean) · [Finite isolation examples](../../TDCSG/Family/IsolatedExamples.lean) · [Accumulation of isolation radii](isolation-radii.md)

If some radius gives an infinite group, the critical radius is attained and
has an infinite orbit. At this radius every infinite-orbit point $p$ is
separated from every other point $q$ by a test that contains $p$ and excludes
$q$. Otherwise both points would follow the same affine map along each
active word, keeping their separation $d=|p-q|$. Whenever their images lie in
a disk of radius $r$, the midpoint lies in its concentric disk of radius
$\sqrt{r^2-d^2/4}$. It would inherit infinitely many reachable affine frames
at a smaller radius, in conflict with subcritical finiteness.
[Attainment](../../TDCSG/CriticalRadius/Attainment.lean) · [Reachable frames](../../TDCSG/CriticalRadius/FrameThreshold.lean) · [Pairwise separation](../../TDCSG/Family/Separation.lean)

At any radius an orbit is infinite exactly when it sees infinitely many
signatures. An active word acts by one affine isometry on a signature class,
and classes that meet a disk are bounded. Two returning words with the same
rotation factor would give a translation preserving the class. Boundedness
forces the translation to vanish. Finitely many rotation factors therefore
give only finitely many points of any one signature in an orbit. The group is
infinite exactly when it has infinitely many distinct conjugate disks, or
equivalently infinitely many distinct conjugate sign permutations. For positive
radius and nonzero order these signs are realized by words in the lift. In
particular there are infinitely many such kernel elements at and above an
attained critical radius, and finitely many distinct conjugate signs below it.
[Orbit signatures and sign permutations](../../TDCSG/Family/SignatureOrbit.lean)

## Normalization and simultaneous evaluation

For distinct centres $a,b$, the similarity
$$
z\longmapsto \frac{2(z-a)}{b-a}-1
$$
sends them to $-1,1$ and scales each radius by $2/|b-a|$. It conjugates the
generators and carries physical orbits onto normalized orbits. At coincident
centres the integer-order generators commute and generate a finite group,
including for unequal radii.
[Normalization and coincident centres](../../TDCSG/Family/Similarity.lean)

Each pair of integer orders indexes a normalized family with two real radius
parameters. The equal-order, equal-radius case leaves one real parameter per
order. With arbitrary angles and positive radii there are four real
parameters, one radius and one circle angle per disk. A complex parameter
$w$ packages these as $|w|^2$ and the square of its unit phase, with $w=0$
giving the identity. Changing $w$ to $-w$ preserves the plane permutation.
The choice $w=\sqrt r\,e^{-\pi i/n}$ recovers the original clockwise
generator for positive integer $n$ and $r\ge0$.
[Spin parameters](../../TDCSG/Family/Spin.lean)

The two generators are sections of the product of permutation groups over
$\mathbb C^2$. A word in these sections evaluates at all parameter pairs,
and each individual evaluation maps onto the corresponding two-disk group.
On the space of finitely supported functions of $(\text{parameter},z)$, the
universal group permutes the point basis within each parameter slice. The
span of the orbit of a basis vector is finite-dimensional exactly when
the corresponding disk orbit is finite. On the encoded diagonal a slice
contains an infinite-dimensional cyclic span exactly at and above an
attained critical radius.
[Universal evaluation](../../TDCSG/Family/Universal.lean) · [Linear representation](../../TDCSG/Family/UniversalLinear.lean)

## One quartic extension for all orders

Fix $R\ge0$ and let $H_R$ be the
[common field of circle coordinates](height-degree.md#a-single-valuation-for-all-the-slice-fields).
It contains the complex algebraic numbers and $R^2$. For each $n>0$, write
$z_n=\sqrt R\,e^{-\pi\mathrm i/n}$. The half-angle factor is a root of
unity, so every order generates the same extension.
$$
 H_R(z_n)=H_R(\sqrt R).
$$
Its degree is one exactly when $R$ is algebraic, and four exactly when
$R$ is transcendental. These conclusions use the
[common field membership criterion](../../TDCSG/CriticalRadius/CommonRadiusField.lean#L175).
The same degree dichotomy holds over the subfield generated by one signed height,
the squared radius and all admissible translated half-widths of an infinite
critical switch walk on finitely many parallel slices.
[Degree at a single slice](../../TDCSG/Family/SpinDegree.lean#L194) ·
[Degree over the common field](../../TDCSG/Family/CommonSpinDegree.lean#L63)

For transcendental $R$, put $x=\sqrt R$. The polynomial $X^4-R^2$ splits
over $H_R(x)$ with distinct roots $x,\mathrm i x,-x,-\mathrm i x$. The
extension is Galois. Since $x^2=R\notin H_R$, some automorphism moves
$x^2$ to $-x^2$. It takes $x$ to $\mathrm i x$ or $-\mathrm i x$. Taking
its inverse if necessary gives an automorphism $\sigma$ with
$\sigma(x)=\mathrm i x$. Its fourth power fixes the generator and its
square negates it. Thus the degree is a multiple of four, and the quartic
polynomial bounds it above by four. The same $\sigma$ satisfies
$$
 \sigma(R)=-R,\qquad \sigma(z_n)=\mathrm i z_n,\qquad
 \sigma^2(z_n)=-z_n\qquad(n>0).
$$
[Quartic argument](../../TDCSG/Family/SpinDegree.lean#L106) ·
[Simultaneous action](../../TDCSG/Family/CommonSpinDegree.lean#L85)

The field automorphism $\sigma^2$ replaces an encoded parameter by its
negative. The radius and squared unit phase stay the same, so the resulting
plane permutation agrees at every point. A lifted full turn keeps the
parameter fixed and negates the vector over a point exactly when that point
lies in the disk. The automorphism $\sigma$ acts on field elements. Its
action on $R$ already shows that it cannot preserve the ordering used in
disk tests.
[Parameter sign](../../TDCSG/Family/Spin.lean#L98) ·
[Lifted full turn](../../TDCSG/Family/SpinLift.lean#L168)

## The two lifts and the Hopf coordinates

A unit phase $s$ has determinant-one lift
$$
M_c(s)=
\begin{pmatrix}s&(\overline{s}-s)c\\0&\overline{s}\end{pmatrix}.
$$
Its projective action is $z'=c+s^2(z-c)$. On a disk of positive radius the two
determinant-one matrices implementing this action are $M_c(s)$ and $-M_c(s)$.
The continuous square-root path starting at $1$ selects $s=e^{-\pi i/n}$ for
the encoded clockwise step. The $n$-th power of the resulting lift is $-I$
on the disk and its $2n$-th power is $I$. The opposite lift on the disk has
$n$-th power $-I$ when $n$ is even and $I$ when $n$ is odd. The canonical
disk lift is $I$ outside. For $U(z)=\begin{pmatrix}1&z\\0&1\end{pmatrix}$,
the moving-frame identity
$M_c(s)U(z)=U(z')\operatorname{diag}(s,\overline{s})$ separates the
base motion from the phase in homogeneous coordinates.
[Matrix formulas](../../TDCSG/Family/SpinMatrix.lean) · [Continuous phase and classification](../../TDCSG/Family/SpinPath.lean)

The Hopf coordinates of $(u,v)$ are
$$
(t,z,x+iy)=(|u|^2+|v|^2,\ |u|^2-|v|^2,\ 2u\overline v).
$$
They satisfy $t\ge0$ and $t^2=x^2+y^2+z^2$, and recover both radii as
$(t+z)/2$ and $(t-z)/2$. They identify exactly pairs related by common unit
phase, which can change both rotation multipliers. A single sign flip
reverses the transverse coordinates $x,y$ and preserves both disk
permutations. The order-one, order-four and order-five diagonal encodings at
$r_c(5)$ have identical Hopf coordinates and give a trivial, a finite
quarter-turn, and an infinite group respectively.
[Hopf invariance and finiteness examples](../../TDCSG/Family/Hopf.lean)

## Kernel phases and splitting by parity

For $n>0$ and $r>0$, a lifted word with planar action $g$ sends
$(z,U(z)v)$ to
$$
\bigl(gz,\,U(gz)\operatorname{diag}(s(z),\overline{s(z)})v\bigr),
\qquad s(z)^{2n}=1.
$$
For each $z$, finitely many disk tests determine this phase and the affine
formula $g(y)=g(z)+s(z)^2(y-z)$ at every $y$ with the same answers. If the
word fixes the plane and $s(z)^2\ne1$, the formula forces $y=z$. These
tests therefore isolate $z$, which forces the radius to be algebraic.
When no point is finitely isolated, every element in the kernel of
the projection acts by fibrewise signs. This holds at every
transcendental radius.
[Phases and the kernel](../../TDCSG/Family/SpinKernel.lean) · [Finite isolation radii](isolation-radii.md)

The projection splits if there is a group homomorphism choosing one
lift of each planar group element with that element as its base
action. When no point is finitely isolated, the projection splits
exactly for odd $n$. At odd order, taking the $(n+1)$-st power of each
canonical generator gives lifts of the same planar generators with
phases that are $n$-th roots of unity. The lifts with these phases
surject onto the planar group. A pure sign lift with phases that are
$n$-th roots of unity is the identity at odd order, which makes this
choice of lift unique. At even order, the obstruction uses only
non-isolation of the left centre. Every lift of the left generator
has $n$-th power $-I$ on its fibre there, whereas the planar
generator has $n$-th power $I$. Thus at a transcendental positive
radius the splitting criterion is exactly odd order.
[Parity of splitting](../../TDCSG/Family/SpinSplitting.lean)

## Returns to one point

For $n>0$ and $r>0$, a lift $G$ gives a reachable affine frame at $p$ with
linear coefficient $s(p)^2$ and translation $Gp-s(p)^2p$. An inverse
generator can be written as a positive power because the $2n$-th power is
the identity. This gives a forward word, with inactive steps omitted. Each
reachable frame in turn comes from a lifted word.

Two distinct frames evaluating to the same point give a return by following
one path and reversing the other. The return has multiplier different from
one. Conversely, such a return and the identity frame give a collision.
Thus a frame collision at $p$ is equivalent to a lift fixing $p$ with
$s(p)^2\ne1$. If the orbit meets a boundary circle, that returning rotation
and a pulled-back boundary contact force finite isolation. At a critical
radius outside the infinite isolation radii, every lift fixing a seed in a
boundary-touching infinite orbit therefore has phase $1$ or $-1$ there.
[Returning lifts](../../TDCSG/Family/SpinReturn.lean) · [Collision and finite isolation](../../TDCSG/Family/CollisionIsolation.lean)

At the fivefold critical radius, the isolated chord orbit contains a seed
on a boundary circle. It is finitely isolated, its orbit is infinite, and
every lift returning to it has phase $1$ or $-1$. A collision at this seed
would make $5r_c(5)/2$ an algebraic integer. This scaled radius is nonintegral.
[Fivefold return phases](../../TDCSG/Family/SpinReturn.lean) · [Scaled radius at order five](../../TDCSG/CriticalRadius/SplitExamples.lean)

## Frame thresholds from a seed in the rotation field

Suppose $R=r_c(n)$ admits an infinite orbit seeded at $p\in K=\mathbb Q(q)$,
where $q=e^{-2\pi i/n}$ and $2m=\varphi(n)$ with $m\ge2$. A frame
collision at a seed in an infinite orbit supplies this field-membership
hypothesis. Write $f_k=\operatorname{frameThreshold}(n,k)$. For every
$\varepsilon>0$ there is a constant $c>0$ such that
$$
R-f_k\ge c(k+2)^{-2(m-1)-\varepsilon}.
$$
If $R^2\in K$, the same conclusion holds with $\varepsilon=0$.
[Field membership from a collision](../../TDCSG/CriticalRadius/FrameCollision.lean) · [Switch walks](../../TDCSG/CriticalRadius/SwitchWalk.lean)

For a written proof, take an injective switch walk $(a_i,c_i)$ for this
orbit, starting from a physical centre and passing to an injective walk
on the visited pairs if necessary. Each $a_i-a_0$ is a sum of signed
doubles of roots of unity, so all $a_i$ lie in $K$. Each value of $a_i$
occurs at most twice. Set $z_i=p-a_i$, and choose a fixed positive integer
$D$ with $Dz_i$ integral for all $i$. Only finitely many states lie on
$|z_i|=R$, because the integral points of a fixed field on any circle
centred at zero form a finite set. Start after these states. For the first
$N$ remaining positions, every conjugate of $Dz_i$ is $O(N)$ since each
step adds a signed double of a root of unity before scaling.

Each block of $b=2(k+2)$ states contains a hit with $f_k\le |z_i|<R$.
Distinct squared hit norms differ by at least $c_1N^{-2(m-1)}$ for a
constant $c_1>0$. Indeed, $D^2(|z_i|^2-|z_j|^2)$ is an algebraic integer
in the real subfield of $K$, of degree $m$, and its other conjugates
are $O(N^2)$. For each fixed squared norm, the ideal divisor count bounds
the number of hits by $O(N^\alpha)$ for every $\alpha>0$, with constants
uniform over the norms in this prefix. Take $N$ comparable to
$b^{1+\varepsilon/(2(m-1))}$ and choose $\alpha$ small enough that
$\lfloor N/b\rfloor$ grows faster than $N^\alpha$. There must then be
two different hit norms in the interval $[f_k,R)$. Their separation
bounds $R^2-f_k^2$ below. When $R^2\in K$, enlarge $D$ to make $D^2R^2$
integral and compare a hit in the first block directly to $R^2$ by the
same norm argument. This gives the exponent $2(m-1)$. In both cases,
$R+f_k\le2R$ converts the squared gap to the radius gap, and strictness
of $f_k<R$ covers the finitely many initial indices.
[Hit in each block](thin-annulus.md#overlapping-windows-along-a-critical-walk) · [Ideal divisor count](polynomial-convergence.md#counting-boundary-points-and-bounding-repeated-thresholds)

## A closed half-turn loop

At order two and radius two, let $A$ and $B$ be the canonical left and
right half-turn lifts, with $B$ applied first in $AB$. Starting at the
left centre, two pairs trace the real planar loop
$$
-1\xrightarrow{B}3\xrightarrow{A}3\xrightarrow{B}-1\xrightarrow{A}-1.
$$
Only the turn about the left centre at $3$ is inactive. In particular,
the last turn contributes phase $-i$ even though it fixes its centre.
The three active turns give phase $i$ to the first frame vector
$e_1=(1,0)$ after the two pairs. That vector returns after a positive
number of repeats precisely when the number is a multiple of four.
[The two-pair loop and vector return](../../TDCSG/Family/SpinException.lean)

Six pairs fix the entire plane. At $-1$ they traverse the two-pair loop
three times, so they take the first frame vector to $-i e_1$. Their
action on arbitrary frame coordinates is $(v_1,v_2)\mapsto(-iv_1,iv_2)$.
The first frame vector again requires four repeats to return. This
word lies in the projection kernel, has phase square $-1$ at the left
centre and gives finite isolation there.
[The pure lift at radius two](../../TDCSG/Family/SpinException.lean) · [The affine-frame action](../../TDCSG/Family/SpinKernel.lean)

## The first nonsign phase at orders five and higher

For every $n\ge5$, the first positive radius admitting a lift that fixes the
plane and has a phase other than $\pm1$ is
$$
\alpha=\frac{2}{|1+q|}=\sec(\pi/n),\qquad q=e^{-2\pi i/n}.
$$
Write $A,B$ for the planar left and right turns and $\widehat A,\widehat B$
for their canonical lifts. An active forward turn has moving-frame phase
$s=e^{-\pi i/n}$, and an active inverse turn has phase $s^{-1}$.

For $0<r\le\alpha$, suppose $z$ and $A^kz$ lie in both closed disks with
$k\not\equiv0\pmod n$. Write $x=z+1$ and $\rho=|x|\le r$. The right-disk
tests $|x-2|,|q^kx-2|\le r$ each bound the real part of the corresponding
left-centred displacement below by $(4+\rho^2-r^2)/4$. Adding gives
$$
4+\rho^2-r^2\le 2\operatorname{Re}((1+q^k)x)
\le 2|1+q^k|\rho\le 2|1+q|\rho=4\rho/\alpha\le4\rho/r.
$$
The difference between the leftmost and rightmost expressions is
$(r-\rho)(4/r-r-\rho)$. Since $\alpha^2<2$, the second factor is positive.
Thus equality holds throughout, $r=\rho=\alpha$, and $\operatorname{Re}x=1$.
The only possible points are $p,-p$, where $p=(q-1)/(q+1)$ is purely
imaginary and $|p+1|=|p-1|=\alpha$. The same conclusion holds for right
rotations by symmetry. Both points are active for both turns, with
$Bp=-p$ and $A(-p)=p$. The same radius is denoted $r_A(n)$ for the orders
covered by the analytic-radius theorem.
[Geometry of the necklace radius](../proofs/analytic-radius.md#1-setting-and-notation)

Below $\alpha$, each nontrivial rotation cycle meets the other disk in at
most one point. A planar orbit comprising two intersecting cycles therefore
has one shared point. Label each cycle by $\mathbb Z/n$ from that point,
with each forward turn increasing the label by one. On a single cycle
choose any point as label zero. Every returning word has signed active-turn
count divisible by $n$, hence phase $\pm1$. At either disk centre, a small
neighbourhood inside its disk and outside the other follows the same active
turns as the centre. A word fixing the plane must have a count divisible by
$n$ on that neighbourhood as well. Outside the disks all phases are $1$.

At $\alpha$, the exceptional orbit $O$ comprises two $n$-cycles meeting in
$p,-p$ in opposite orders. All other orbits are single cycles, fixed points,
or pairs of cycles meeting at one point. Put $F=AB$, applying $B$ first. On
two cycles meeting at one point, $F$ traverses the points of the right
cycle and then the left, making one $(2n-1)$-cycle. On $O$, it fixes $p$
and traverses the remaining $2n-3$ points in one cycle. Thus for
$m=(2n-1)(2n-3)$, $F^m$ fixes the plane on all orbits meeting both disks.
On the other orbits it is a power of the sole active generator, or the
identity.

Let $\widehat F=\widehat A\widehat B$. At $p$, every pair in $\widehat F^m$
has two active turns, giving phase $q^m=q^3$. One circuit of $O\setminus\{p\}$
has $n-1$ active right turns and $n-1$ active left turns. Each generator
acts on $n$ points of $O$, and the fixed pair at $p$ accounts for one turn of
each. The $2n-1$ circuits in $\widehat F^m$ thus give phase
$q^{(n-1)(2n-1)}=q$ at all points of $O\setminus\{p\}$. On a pair of cycles
with one shared point, each circuit has $2n$ active turns, so the phase of
$\widehat F^m$ is constant there.

The commutator $\widehat F^m\widehat A\widehat F^{-m}\widehat A^{-1}$ fixes
the whole plane. Its phase on $O$ is the phase of $\widehat F^m$ at $z$
divided by that at $A^{-1}z$. It is $q^2$ at $p$, $q^{-2}$ at $Ap$, and
$1$ elsewhere. It has phase $1$ on the other orbits since the phase of
$\widehat F^m$ is constant on the intersecting cycles and the lifts
commute on each single-disk orbit. The phase $q^2$ differs from $\pm1$
for $n\ge5$.

Conjugating by powers of $\widehat A$ moves the two phases around adjacent
pairs of the left cycle. Conjugating by powers of $\widehat B$ keeps $Ap$
fixed and moves the $q^2$ phase around the right cycle. These pairs connect
$O$. Multiplying the corresponding pure lifts and their inverses gives
$q^2$ and $q^{-2}$ on any prescribed ordered pair in $O$ and phase $1$
elsewhere. In particular, every assignment of powers of $q^2$ on $O$
whose exponents sum to zero modulo $n/\gcd(n,2)$ occurs with identity
phase off $O$.

This phase calculation is a written proof. The orbit bound $2n-1$ at
$\alpha$ gives a finite planar group by the bounded-orbit criterion.
When some radius has an infinite planar group, attainment gives
$\alpha<r_c(n)$.
[Bounded-orbit criterion](../../TDCSG/Monotonicity.lean) ·
[Attainment](../../TDCSG/CriticalRadius/Attainment.lean)

## A finitely isolated point with only kernel signs

A necessary condition for a nonsign kernel phase at positive integer order
$n$ is that $n^2r^2/4$ be an algebraic integer. To see this, put
$q=e^{-2\pi i/n}$ and work in the coordinate $z+1$. Each branch of every
generator and its inverse multiplies this coordinate by a power of $q$
and adds an element of $2\mathbb Z[q]$. If a word fixes the plane and has
phase square $\lambda\ne1$ at $x$, tracing its branches gives
$$
(1-\lambda)(x+1)\in 2\mathbb Z[q].
$$
Since $\lambda^n=1$ and $\lambda\ne1$, the sum
$\sum_{j=0}^{n-1}(1-\lambda^j)=n$ is divisible by $1-\lambda$ in
$\mathbb Z[q]$. Hence $n(x+1)\in2\mathbb Z[q]$.

At least one disk test along this word must touch its boundary. Otherwise
the finitely many tests would have the same answers in a neighbourhood of
$x$, by continuity of the affine maps along those branches. The word
would fix that neighbourhood with affine multiplier $\lambda\ne1$, which
is impossible. Let $y$ be a tested point on the boundary about $c\in\{-1,1\}$.
The branch formulas give $n(y+1)\in2\mathbb Z[q]$, and subtracting $n(c+1)$
gives $n(y-c)/2\in\mathbb Z[q]$. Complex conjugation preserves
$\mathbb Z[q]$, so its squared norm $n^2r^2/4$ belongs to $\mathbb Z[q]$
and is an algebraic integer.

At order five, $r_c(5)^2=3+\varphi$, where $\varphi=(1+\sqrt5)/2$.
The norm of $3+\varphi$ in $\mathbb Q(\sqrt5)$ is $11$, so
$25r_c(5)^2/4$ has norm $625\cdot11/16$. This is nonintegral, which rules
out nonsign phases throughout the kernel at $r_c(5)$, even on the
finitely isolated seed with an infinite orbit. The projection splits
there by the odd-order argument above, since that argument uses only the
sign condition on the kernel.
[Integral displacement and radius](../../TDCSG/Family/SpinIntegral.lean) ·
[Fivefold kernel and splitting](../../TDCSG/Family/SpinFive.lean) ·
[Fivefold critical radius](../../TDCSG/CriticalRadius/Five.lean) ·
[Isolated infinite-orbit seed](../../TDCSG/Family/IsolatedOrbits.lean) ·
[Odd-order splitting argument](../../TDCSG/Family/SpinSplitting.lean)

## Transfer for nested disks

Let $n\ge2$, $q=e^{-2\pi i/n}$, $m=\operatorname{lcm}(n,2)$, and let $r,R$
be the normalized radii. If $R\ge r+2$, the right disk contains the left.
In the coordinates $(z+1)/(1-q)$ the left disk becomes a disk about zero
of radius $s=r/|1-q|$. An inverse left turn followed by a right turn gives
a translation by $2$. Conjugating by left turns and reversing the steps
gives displacements $\pm2q^k$, which lift the equal-radius model's
infinite walks to physical orbits. The order $m$ arises from the signed
plane steps independently of the spin lift.
[Infinite model walks lift to orbits](../../TDCSG/Family/NestedLift.lean)

In the chart shifted so the left centre stays at $-1$, right steps become
left rotations with factor $-q$ followed by negation. Finiteness of the
order-$m$ model gives a uniform bound on left-disk return sets. The lens
return lemma bounds whole physical orbits for every right radius. Under
nesting the two directions combine to give
$$
\mathrm{GG}(n,n,r,R)\text{ infinite}
\quad\Longleftrightarrow\quad
\mathrm{GG}(m,m,s,s)\text{ infinite}.
$$
[Left-disk returns](../../TDCSG/Family/Return.lean) · [Rescaled finiteness](../../TDCSG/Family/NestedBound.lean)

The nested threshold is $r\ge|1-q|r_c(m)$ when the model admits an infinite
group. If the model has no infinite-group radii, every nested configuration
is finite. Orders zero and one act trivially. At original order five the
model has order ten, and the nested left threshold for $R\ge r+2$ is
$\lvert1-e^{-2\pi i/5}\rvert\sqrt{4-\varphi}$, where $\varphi$ is the
golden ratio.
[Nested threshold](../../TDCSG/Family/NestedLift.lean) · [Orders admitting infinite groups](../../TDCSG/CriticalRadius/Nonempty.lean) · [Known exact radii](../../TDCSG/CriticalRadius/Statements.lean)

## Open questions

1. At the remaining orders with an attained critical radius, do finitely
   many signs isolate a point in an infinite orbit?
2. Which other finitely isolated points carry a phase with square
   different from one in a lift fixing the plane?
3. Is there a universal faithful lift over all angles?
