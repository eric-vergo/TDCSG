# Exterior spin, logistic odds and the marked chord

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## What the fivefold move reads

Take the strict exterior of one disk. Fix a ray from its center, an exterior
point on it and one of its two angular lifts. A positive mathematical move
at order five carries the half-angle coordinate through $\pi/5$. Its tenth
power coordinate winds once about zero. Five moves return to the starting
site on the opposite sheet. Ten return to the marked lift.

Four of these ten continuations, reached after $1,3,7,9$ positive moves,
are necessary and sufficient for polynomial synthesis of the quadratic
character kernel. A separate measurement of the five squared chords from
the starting site gives the same kernel at the **original odds**. Averaging
the two spin sheets instead gives its negative at **squared odds**. One
more loop sends the four indices to $2,4,8,0$. The selected space changes.

The [Lean entry point](../../TDCSG/Walls/SpinOdds.lean) imports the
[geometry](../../TDCSG/Walls/SpinOddsBasic.lean) and the
[branch and trace theorems](../../TDCSG/Walls/SpinOddsBranch.lean).
The namespace is `TDCSG.Exterior.SpinOdds`. The chart construction,
dimension count and comparison between centers below include written
arguments. No measurement apparatus is inferred from the disk motion.

## The marked observation

Fix $R\ge0$, width $h>0$, radius $r>R$, center $c$ and marked direction
$|e|=1$. Use a separate, normalized, squared-distance logistic sensor
on a copy of the state. Its real reading and odds are
$$
 U=\frac{1}{1+\exp((r^2-R^2)/h)},\qquad
 x=\frac{U}{1-U}=\exp(-(r^2-R^2)/h).
$$
The lift consists of pairs $(r,q)$ with $|q|=1$. The projection,
spin coordinate and base coordinates are
$$
 z=c+erq^2,\qquad q=e^{i\theta/2},\qquad y=xq,\quad
 \xi=y^2,\quad w=\xi^N .
$$
Use $q=1$ for the positive lift of the ray. There are exactly two
choices $q,-q$ over each site by square roots on the unit circle and
`point_eq_iff`. The map to $0<|y|<1$ has continuous inverse
$r=\sqrt{R^2-h\log|y|}$ and $q=y/|y|$. This gives a global complex
coordinate by declaration. Radius decreases outwards, so this choice
reverses the plane orientation. The quotient coordinate $\xi$ has
the same orientation reversal. Conjugating the angular factors reverses
the signs of all windings.

Write $F(y)=y/(1+y)$. By `marked` and `radial_inverse` the measurements
on that lift specify $F$ throughout the positive interval. The identity
theorem gives the unique analytic extension on any connected open
subdomain of the unit disk containing this interval (`marked_unique`).
The value off the ray is a complex observation. Reading the real
radial sensor at each step just gives $U$ every time. Choosing a sheet
experimentally requires a phase reference or an equivalent calibrated
record of the path. An isolated spinor and its negative give the same
projective state.

## A literal word gives the continuation path

In [Exterior](../../TDCSG/Physics/Exterior.lean) the test is $R<|z-c|$.
On the closed disk, including its rim, both site and phase are fixed
(`inactive`). Put $s=\exp(i\pi/N)$ for $N>0$. The inverse letters
`.aInv` and `.bInv` rotate positively with phase $s$. Their forward
letters use $s^{-1}$, the clockwise convention of
[SpinPath](../../TDCSG/Family/SpinPath.lean). The clock is fixed by
the continuous square root starting at one. The alternate convention
of $N-1$ clockwise steps reaches the positive step's site with phase
$-s$ (`Positive.inverse_sign`). In particular the two choices even
differ at odd order. Using the negative of the canonical generator
would give an $N$th power of $+1$ at odd order.

For either orientation let $b$ be its half-angle. The recursion `carry`
tests the current site at every letter. On a single center
`repeat_step` proves that the literal exterior word of $k$ repeats
passes every test and sends $q$ to $e^{ikb}q$. This is the first
moving-frame line of the shear construction in
[spin transport](physics-spin.md) with the exterior test. For mixed
words one may multiply the moving phases in this order, with the
earliest gate acting first. There is no identification of the radial
coordinates of two different centers in that rule.

For $0\le t\le1$ interpolate by $q(t)=e^{itkb}q$. The point stays
strictly exterior throughout. At times $m/k$ for $0\le m\le k$,
$k>0$, these are exactly the word prefixes. The equations are
$$
 z(t)-c=e^{2itkb}(z-c),\quad y(t)=e^{itkb}y,\quad
 w(t)=e^{\pm2\pi i k t}w .
$$
The base is nonzero, so the displayed change of argument gives signed
winding $\pm k$. The theorems `interpolation` and `winding` check the
full path. The [analytic element transport](holonomy-thermal-cover.md)
in `transport_word` and `marked_word` identifies the continued germ
in the initial inverse coordinate as $F(e^{ikb}y)$. In particular
this is a statement about analytic elements along the projected
path, beyond agreement of endpoint values. The positive multiplier
has exact order $2N$, with $s^N=-1$ (`Positive.period`, `Positive.turn`).
At $N=1$ the endpoints of one projected physical turn coincide even
though the chosen path still exchanges sheets.

## Which branches are needed

Put $E(j)=\exp(2\pi i j/N)$, $H_c(y)=\sum_{n\ge1}c(n)y^n$ for an
$N$-periodic table and $R_j=N^{-1}\sum_a E(ja)c(a)$. Here $c$
denotes a table. The library's `bose` has **positive** numerator
$ay/(1-ay)=-F(-ay)$. Thus the pole indexed by $j$ uses the exponent
$N-2j$ modulo $2N$. With this convention `synthesis` gives
$$
 H_c(y)=-\sum_{R_j\ne0}R_j F(s^{N-2j}y).
$$
Each required index is necessary even for constant-coefficient
polynomial combinations agreeing just as germs (`reads_slots`).
Indeed, omitting that branch leaves every polynomial regular at the
corresponding pole. Division can introduce a new pole and changes
the question.

For odd $N$, $j\mapsto N+2j$ is odd and reduces to $2j$ modulo $N$.
Its restriction to units is injective and both groups have size
$\varphi(N)$, so it identifies precisely the units modulo $2N$.
A primitive character has $R_j\ne0$ exactly at the units. This proves
`reads_primitive` and gives the four branches at five (`five_slots`).
The minimum positive loop degree allowing polynomial readout from
**positive Fermi branches** is $\operatorname{lcm}(N,2)$ by the
[thermal cover theorem](holonomy-thermal-cover.md), hence $2N$ at
odd conductor (`degree`). At even conductor $N$ suffices. The
double cover still exists and the necessary slots then have even
exponents.

### Monodromy of the synthesized germ

One loop adds one to every branch index. For odd $N$ it takes all
required branches to even slots. The two linear spans intersect
trivially by their disjoint simple poles. The same operation on
the Taylor coefficients multiplies coefficient $n$ by $s^n$.
Regard the $N$-periodic table as $2N$-periodic (`kernel_doubled`).
For any character at odd level the coefficients at one and two are
both nonzero, so a scalar return after $k$ steps requires
$s^k=s^{2k}$, or $2N\mid k$. This is `spin_projective`. A full
physical turn changes the sign of the **root**. It does not
multiply the synthesized germ by a single sign.

The dimension of the span of these translates is $2\varphi(N)$.
Indeed each unit residue modulo $N$ has two lifts modulo $2N$,
and these are precisely the nonzero Taylor classes. Apply
`ThermalCover.orbit_dimension`. This last count is a written
corollary. At five, eight dimensions and ten distinct rays arise
from an initial synthesis using only four branches.

## Trace to the plane

The normalized trace takes both sheet values over the same $\xi$.
For any unit multiplier $a$, `trace_fermi` gives
$$
 \frac{F(ay)+F(-ay)}2=-\frac{a^2\xi}{1-a^2\xi}.
$$
On the initial ray at $a=1$ this is $-U^2/(1-2U)$, finite because
$0<U<1/2$. This rational conversion changes the allowed observer.
More generally `trace_kernel` and `trace_character` give
$$
 \frac{H_c(y)+H_c(-y)}2=\sum_{n\ge1}c(2n)\xi^n,\qquad
 D_2H_\chi(\xi)=\chi(2)H_\chi(\xi).
$$
At even modulus the character trace therefore vanishes.
At five the scalar is $-1$. The trace projects onto even degrees
before reindexing. A positive loop acts on the descended variable
by $\xi\mapsto E(1)\xi$. This explains the ordinary degree-$N$
monodromy after descent.

## An independent readout on the marked orbit

Take $N\ge3$. From the marked start let $z_j$ be the actual site
after $j$ positive moves. The squared chord
$d_j=(|z_j-z_0|/r)^2=2-E(j)-E(-j)$ is checked in `chord_run`.
Use $w_j=d_j(3-d_j)=d_{2j}-d_j$ and
$P_x(d)=(1-x^2)/((1-x)^2+xd)$. The chord measurement uses a
marked start and a multiset of distances. Once the normalization
and sensor have been chosen it needs no order of acquisition.

For the table
$$
 c_N(n)=[n=1]+[n=-1]-[n=2]-[n=-2]\quad(\bmod N),
$$
with repeated classes counted, `residue_row` gives $R_j=w_j/N$.
The weights sum to zero since $c_N(0)=0$. The identity
$P_x(d_j)=1+\operatorname{bose}(E(j),x)+\operatorname{bose}(E(-j),x)$
and $w_{-j}=w_j$ give `chord_kernel`,
$$
 \frac{1}{2N}\sum_j w_jP_x(d_j)=H_{c_N}(x).
$$
At five the table is $(0,1,-1,-1,1)$, multiplicative and primitive
(`five_primitive`). Summing by periods gives
$(x-x^2-x^3+x^4)/(1-x^5)$. In fact $c_N(1)=1$ and
$c_N(4)=c_N(2)^2$ together characterize $N=5$ (`detects_five`).
Three fails normalization, four has $c_4(2)=-2$, and above five
$c_N(2)=-1$ while $c_N(4)\le0$. At five the chord readout at
$x^2$ is minus the sheet average at $x$ (`five_trace`).
The chord protocol and phase-sensitive continuation thus agree
before averaging, with a precisely specified change after averaging.

## One center versus two

Here is a **written local obstruction** for this particular chart.
In the ordinary orthonormal radial and tangential directions the
absolute stretches of $y$ are $2rx/h$ and $x/(2r)$. Thus their
ratio is $4r^2/h$. The squared coordinate has the same ratio.
Away from the circle $4r^2=h$ the metric pulled back from the chart
has two distinct principal axes, the radial and tangential lines.
Changing sheet or marking ray does not alter those axes.

Two such charts at distinct centers cannot have even a local
conformal transition on an open overlap, for arbitrary positive
widths. Proportional metrics would have to share their unordered
principal axes. Outside the two exceptional circles, this requires
the radii to be parallel or perpendicular. That happens only on
the line of centers or the circle with the centers as diameter.
Their union has empty interior. The same argument applies to any
local sheet choices, including on an unramified cover.

More directly, take a nonidentity rotation $g$ about the second
center and any open patch where both endpoints lie in the first
exterior and the second test passes. The first metric pulled back
by $g$ has radial center $g^{-1}c\ne c$, so it cannot be conformal
to the original metric there. Even keeping just the first chart
and asking for holomorphic second moves fails. This obstruction
needs no arithmetic assumption on the two orders.

The broader “One center versus two” argument in the research
map concerns **arbitrary** atlases. Its written rigidity conclusion
for the noncrystallographic common-radius problem forces the
ordinary plane atlas or its conjugate on the mobile domain, under
the full strict-generator hypotheses. For unequal radii its escape
condition matters. The direct calculation above only excludes the
specific odds atlas. In the ordinary atlas with real centers and
axis marking, the single-ray continuation instead has the formula
$1/(1+\exp(((z-c)^2-R^2)/h))$ wherever finite. On the connected
preimage of an exterior in a cover with pulled-back complex
structure, uniqueness forces that same pullback. The radial
measurement agrees along the initial ray and need not do so
elsewhere. A next test for mixed words is to prescribe transitions
between different analytic elements over an overlap and verify
the identity for a letter followed by its literal inverse,
including the transported sheet. Treating physical positions alone
as the common complex coordinate already fails the local test.

## Reproduction

```sh
lake build TDCSG.Walls.SpinOdds
lake env lean scripts/walls/SpinOdds.lean
```

The [downstream checks](../../scripts/walls/SpinOdds.lean) use the public
import, including a rim start, a five-step exterior return, both
winding signs, the four versus shifted branches, the chord formula,
a nonprojective sheet exchange and a conditional check at seven.
They print the axioms of the main results.
