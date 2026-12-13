# Spin lifts and the two-disk family

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

A full turn fixes every point of a disk. In the spin lift, each clockwise step
of angle $2\pi/n$ has phase $e^{-\pi i/n}$, so after $n$ steps the lifted matrix
is $-I$ on the disk. Outside the disk it is $I$. This sign records membership
in the closed disk on the vector over each point. Conjugating the full turn
lets the sign test membership after an arbitrary word in the two-disk group.
[Matrix lift](../TDCSG/Family/SpinMatrix.lean) · [Lifted words](../TDCSG/Family/SpinLift.lean)

## Disk tests and algebraicity

A disk test asks whether $gp$ lies in one of the two closed disks, for a group
element $g$ and a point $p$. The signature of $p$ is the set of tests that answer
yes. The lifted word first moves by a lift of $g$, then turns $n$ times about
the tested centre, then undoes the lift of $g$. It fixes the base point and
negates the vector exactly when the test answers yes. Such sign permutations
commute, square to the identity, and distinguish distinct tested subsets of
the plane.
[Separating tests](../TDCSG/Family/Separation.lean) · [Lifted words](../TDCSG/Family/SpinLift.lean)

The algebraicity criterion is **finite isolation**. If a finite list of tests
has a unique solution in the plane, the positive radius is algebraic over
$\mathbb Q$ for nonzero integer order. Along those finitely many words each
active membership test pulls back under an affine map with algebraic
coefficients. The resulting centres form a finite set in the radius-$r$ disk
about the seed. If a smaller disk encloses the centres, moving the seed slightly
toward its centre preserves the active tests. Inactive tests persist in a
neighbourhood. Thus at a transcendental radius every finite list of answers
is shared by distinct points arbitrarily close to the seed.
[Finite isolation criterion](../TDCSG/Family/FiniteTests.lean)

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
[Enclosing disk](../TDCSG/CriticalRadius/EnclosingDisk.lean) · [Algebraic contacts](../TDCSG/CriticalRadius/AlgebraicContacts.lean) · [Finite isolation examples](../TDCSG/Family/IsolatedExamples.lean) · [Accumulation of isolation radii](isolation-radii.md)

If some radius gives an infinite group, the critical radius is attained and
has an infinite orbit. At this radius every infinite-orbit point $p$ is
separated from every other point $q$ by a test that contains $p$ and excludes
$q$. Otherwise both points would follow the same affine map along each
active word, keeping their separation $d=|p-q|$. Whenever their images lie in
a disk of radius $r$, the midpoint lies in its concentric disk of radius
$\sqrt{r^2-d^2/4}$. It would inherit infinitely many reachable affine frames
at a smaller radius, in conflict with subcritical finiteness.
[Attainment](../TDCSG/CriticalRadius/Attainment.lean) · [Reachable frames](../TDCSG/CriticalRadius/FrameThreshold.lean) · [Pairwise separation](../TDCSG/Family/Separation.lean)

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
[Orbit signatures and sign permutations](../TDCSG/Family/SignatureOrbit.lean)

## Normalization and simultaneous evaluation

For distinct centres $a,b$, the similarity
$$
z\longmapsto \frac{2(z-a)}{b-a}-1
$$
sends them to $-1,1$ and scales each radius by $2/|b-a|$. It conjugates the
generators and carries physical orbits onto normalized orbits. At coincident
centres the integer-order generators commute and generate a finite group,
including for unequal radii.
[Normalization and coincident centres](../TDCSG/Family/Similarity.lean)

Each pair of integer orders indexes a normalized family with two real radius
parameters. The equal-order, equal-radius case leaves one real parameter per
order. With arbitrary angles and positive radii there are four real
parameters, one radius and one circle angle per disk. A complex parameter
$w$ packages these as $|w|^2$ and the square of its unit phase, with $w=0$
giving the identity. Changing $w$ to $-w$ preserves the plane permutation.
The choice $w=\sqrt r\,e^{-\pi i/n}$ recovers the original clockwise
generator for positive integer $n$ and $r\ge0$.
[Spin parameters](../TDCSG/Family/Spin.lean)

The two generators are sections of the product of permutation groups over
$\mathbb C^2$. A word in these sections evaluates at all parameter pairs,
and each individual evaluation maps onto the corresponding two-disk group.
On the space of finitely supported functions of $(\text{parameter},z)$, the
universal group permutes the point basis within each parameter slice. The
span of the orbit of a basis vector is finite-dimensional exactly when
the corresponding disk orbit is finite. On the encoded diagonal a slice
contains an infinite-dimensional cyclic span exactly at and above an
attained critical radius.
[Universal evaluation](../TDCSG/Family/Universal.lean) · [Linear representation](../TDCSG/Family/UniversalLinear.lean)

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
[Matrix formulas](../TDCSG/Family/SpinMatrix.lean) · [Continuous phase and classification](../TDCSG/Family/SpinPath.lean)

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
[Hopf invariance and finiteness examples](../TDCSG/Family/Hopf.lean)

## Transfer for nested disks

Let $n\ge2$, $q=e^{-2\pi i/n}$, $m=\operatorname{lcm}(n,2)$, and let $r,R$
be the normalized radii. If $R\ge r+2$, the right disk contains the left.
In the coordinates $(z+1)/(1-q)$ the left disk becomes a disk about zero
of radius $s=r/|1-q|$. An inverse left turn followed by a right turn gives
a translation by $2$. Conjugating by left turns and reversing the steps
gives displacements $\pm2q^k$, which lift the equal-radius model's
infinite walks to physical orbits. The order $m$ arises from the signed
plane steps independently of the spin lift.
[Infinite model walks lift to orbits](../TDCSG/Family/NestedLift.lean)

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
[Left-disk returns](../TDCSG/Family/Return.lean) · [Rescaled finiteness](../TDCSG/Family/NestedBound.lean)

The nested threshold is $r\ge|1-q|r_c(m)$ when the model admits an infinite
group. If the model has no infinite-group radii, every nested configuration
is finite. Orders zero and one act trivially. At original order five the
model has order ten, and the nested left threshold for $R\ge r+2$ is
$\lvert1-e^{-2\pi i/5}\rvert\sqrt{4-\varphi}$, where $\varphi$ is the
golden ratio.
[Nested threshold](../TDCSG/Family/NestedLift.lean) · [Orders admitting infinite groups](../TDCSG/CriticalRadius/Nonempty.lean) · [Known exact radii](../TDCSG/CriticalRadius/Statements.lean)

## Open questions

1. At each attained critical radius, do finitely many signs isolate some
   point?
2. Can the kernel of the lift contain other phases localized at exceptional
   points?
3. Is there a universal faithful lift over all angles?
