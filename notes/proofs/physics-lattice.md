# When the fivefold orbit escapes every bounded window

Authors: Eric Vergo, OpenAI GPT-6.3 Astra

Each point of the orbit of zero has a unique integer label on the
sum-zero lattice $A_4$. Its physical coordinate stays in a bounded disk.
Its second, or *internal*, coordinate is unbounded exactly when
$r\geq\sqrt{3+\varphi}$. At that threshold and above, even a finite
collection of bounded windows with separately chosen scales, orientations
and origins misses infinitely many orbit points.

The proof is in [Lattice.lean](../../TDCSG/Physics/Lattice.lean), principally
`Five.orbit_zero_lift`, `Five.orbit_zero_internal_escape_iff` and
`Five.infinite_outside_windows` in the `TDCSG` namespace.

## The two projections

Write $\zeta=e^{2\pi i/5}$. For $a\in\mathbb Z^5$ define

$$w(a)=\sum_j a_j,\qquad P(a)=\sum_j a_j\zeta^j,
\qquad Q(a)=\sum_j a_j\zeta^{2j}.$$

A layer fixes $w(a)$, and $A_4$ is the layer $w(a)=0$. A window selects
labels whose $Q(a)$ lies in a specified region of the internal plane.
Projecting the selected labels by $P$ gives a point set in the physical
plane. The other two nonconstant Fourier modes are the complex conjugates
of $P$ and $Q$. Parseval's identity therefore gives

$$w(a)^2+2\bigl(|P(a)|^2+|Q(a)|^2\bigr)=5\sum_j a_j^2.$$

At fixed weight, simultaneous bounds on both projections bound every
integer coordinate. Only finitely many labels survive
(`Five.Label.parseval_five` and `Five.Label.finite_window`).

The physical projection alone is injective on each layer. If the difference
$c$ of two labels has $w(c)=P(c)=0$, set $d=c_{j+1}+c_{j-1}$, with indices
read modulo five. Twice the real part of $P(c)\zeta^{-j}$ gives

$$(2c_j-d)+(c_j+2d)\varphi=0.$$

Irrationality forces both integer coefficients to vanish, hence $c_j=0$
for every $j$ (`Five.Label.eq_of_weight_proj`).

## From moving centres to orbit points

The [frame theorem](../../TDCSG/CriticalRadius/Five/Labels.lean) gives each
point $y$ in the orbit of zero a moving centre label $n$ of weight zero
and a direction $j$ satisfying $1-2P(n)=\zeta^j(y+1)$. Thus
$m=e_0-2n-e_j$ has weight zero and $P(m)=\zeta^j y$. Cyclically shifting
to $a_k=m_{k+j}$ gives $P(a)=y$. Injectivity makes this label independent
of the chosen word. The construction uses the orbit's own coordinates.
It assigns no Penrose tile or vertex index to $y$.

Every such $y$ satisfies $|y|\leq 1+|r|$ since the generators preserve the
union of their disks and fix points outside it. Below the threshold,
[confinement](../../TDCSG/CriticalRadius/Five/Confinement.lean) makes the
group finite, so the unique labels form a finite set. At and above it,
[the critical chord](../../TDCSG/CriticalRadius/Five/Chord.lean) gives an
infinite orbit. Each bound $|Q(a)|\le B$ retains only finitely many points.

More generally fix finitely many layers $w_i$, complex numbers $c_i,u_i$
and bounds $B_i$. Consider all points

$$y=c_i+u_iP(a),\qquad w(a)=w_i,\qquad |Q(a)|\le B_i.$$

For $u_i\ne0$ the orbit bound forces
$|P(a)|\le(1+|r|+|c_i|)/|u_i|$. A zero multiplier contributes at most
one point. Hence the union meets the orbit in only finitely many points.
This applies to any fixed bounded Penrose windows in this representation,
since a disk contains each bounded window. It leaves open what can be
achieved by changing the scale or window for successive finite patches.

## A local control with the same reachability test

At $r\ge\sqrt{79-46\varphi}$ the [six matched fans](physics-rhombs.md)
coexist with a patch X whose vertices are all reachable but whose interior
arrows cannot match. Use the same centre zero and scale $k=1$ as fan A.
The rays $4,5,8,1$ have cyclic gaps $1,3,3,3$. The following words run
from zero, with uppercase letters denoting inverses. The radial column
reaches the first ray's endpoint. The outer column reaches the sum of
the two side vectors.

| Sector | Radial | Outer |
|---|---|---|
| 4, 5 | `BABAA` | `babABABABAbAA` |
| 5, 8 | `babaa` | `babABABa` |
| 8, 1 | `babABABABAB` | `babABABABAABAbb` |
| 1, 4 | `BABabababab` | `BABababA` |

Both ray parities occur, so a central index of 1 or 4 puts a neighbour
outside the allowed range. At index 2 the red edge on ray 4 separates
an obtuse and an acute sector. At index 3 the same conflict occurs on
ray 5. [Rhomb.lean](../../TDCSG/Physics/Rhomb.lean) checks the intermediate
disk tests and rules out every integer index in `Five.Rhomb.unmatched_patch`.
Reachability alone therefore cannot certify arrow matching.

## Other orders

For a primitive $n$th root $\omega$, define
$F_k(a)=\sum_j a_j\omega^{jk}$. Summing the geometric series in
$\omega^{i-j}$ gives Fourier inversion and Parseval for $n$ coefficients
(`Lattice.inversion` and `Lattice.parseval`). For seven directions the
three conjugate pairs give
$w^2+2(|F_1|^2+|F_2|^2+|F_3|^2)=7\sum_j a_j^2$.

For a label with just $m$ coefficients, evaluation at $m$ distinct powers
of $\omega$ is an invertible Vandermonde matrix. Bounding all evaluations
bounds every coefficient by the triangle inequality applied to the inverse
matrix. Conjugation supplies the negative frequencies for free.

| Order | Coefficients in ascending powers | Physical mode | Internal modes |
|---|---:|---:|---|
| 7 | 6 | 1 | 2, 3 |
| 8 | 4 | 1 | 3 |
| 12 | 4 | 1 | 5 |

The table gives the finite-window results `Lattice.finite_seven` and
`Lattice.finite_eight_twelve` from `Lattice.finite_modes`. These statements
concern integer labels. The orbit lift and exact escape threshold proved
here are specific to order five.
