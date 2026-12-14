# Analytic continuation by scalar residues

Eric Vergo and OpenAI GPT-6.3 Astra

Fix a continuous complex path $\gamma$ from $x$ to $y$. Two tests recover
the entire [continuation isomorphism](holonomy-bridge.md), including its
domain. Each uses finitely many disks with separate commutative complex
algebras. No topology, completeness, functions or approximation sequences
are required in these algebras.

* [Scalar residues](../../TDCSG/Continuation/Residue.lean),
  `lift_iff_residueTransport`. For arbitrary prescribed endpoint germs,
  compare scalar readings throughout each required overlap. At each end
  the readings must represent the prescribed germ.
* [Jets](../../TDCSG/Continuation/ResidueJets.lean),
  `lift_iff_jetTransport`. Given analytic representatives at the two
  ends, use their Taylor coefficients. On each required overlap compare
  the two elements at **one point** modulo **every power** of the
  coordinate difference. The two rings can be unrelated.

All declarations below are in `TDCSG.Continuation.AnalyticPath`.
The tests quantify over complex scalars, ring elements and points or
powers. They give no finite algorithm and impose no polynomial equation
over $\mathbb C(z)$.

## A local algebra test

On $D=B(d,r)$ with $r>0$ take a commutative unital complex algebra $A$
and $Z,a\in A$. Write scalars for their images in $A$.
[ResidueChart](../../TDCSG/Continuation/ResidueChart.lean) requires

1. At each $c\in D$, $Z-c$ is a nonunit and for every $b\in A$ there
   are $w\in\mathbb C$, $q\in A$ with $b=w+(Z-c)q$.
2. For every $b\in A$ there is a scalar $u\ne0$ such that
   $d+uw\in D$ whenever $b-w$ is a nonunit.

The second condition puts every exceptional scalar in an affine copy of
the supplied disk. Allowing an arbitrary translated copy gives the same
condition since any such copy lies in a sufficiently large disk about
zero. The first identifies $A/(Z-c)A$ with $\mathbb C$. Indeed two
distinct remainders would make $Z-c$ divide a unit. Reduction preserves
sums, products and constants, so the remainder $\chi_c(b)$ is a character
(`character`). The quotient $q$ need not be unique.

Since $Z-z$ divides $b-\chi_z(b)$, the latter is a nonunit. Hence
$|\chi_z(b)|\le r/|u|$ throughout $D$. Dividing $a$ and then its quotient
$q$ at $c$ yields

$$
 \chi_z(a)=\chi_c(a)+(z-c)\chi_c(q)+(z-c)^2\chi_z(s).
$$

The last reading is bounded. Equivalently, one division gives continuity
of every reading, including that of $q$, and the difference quotient
for $a$ equals the reading of $q$ off $c$. Thus $\chi_c(q)$ is the
complex derivative (`hasDerivAt`). This works at every interior point,
so every reading is analytic (`analytic`).

**Why bound every element?** In the ring of all functions $D\to\mathbb C$
with $Z(z)=z$, divide $f-f(c)$ pointwise off $c$ and assign the quotient
any value at $c$. The first test holds even for the indicator of a
singleton. That function is bounded and discontinuous. The ring fails
the second test since the function $1/(z-c)$, given value zero at $c$,
has unbounded range and every value makes its translate a nonunit.
This counterexample is a direct argument.

## Getting charts and gluing them

For the converse take the restrictions to $\overline D$ of functions
analytic on a neighbourhood of $\overline D$. Every exceptional scalar
is a value there and conversely. Evaluation proves one direction, and
a nowhere-zero restriction has the reciprocal of its extension analytic
near each point of the disk. Compactness bounds the range. In particular
the exceptional scalars of the coordinate itself are exactly $\overline D$
(`exists_closedDisk`). The divided difference extends analytically across
its centre by the derivative. This gives one chart representing all such
restrictions. Every analytic germ admits a sufficiently small disk of
this kind.

A patch specifies this kind of algebraic data, with any chart satisfying
the two tests, and a relatively open time set $U$. Require a finite
cover of $[0,1]$ and $\gamma(U)\subseteq D$ for each patch. Whenever
$U_i\cap U_j\ne\varnothing$, require the two scalar functions for
$a_i,a_j$ to agree on $D_i\cap D_j$. At times zero and one require
every active patch to give the specified germ.

From a lift choose a representative around each time and shrink to a
disk with analytic extension across its closure. Use the times for which
the lift lies in that representative's sheet over the open disk.
Compactness supplies a finite subcover. Simultaneous representatives
agree as germs at a shared path point, so the identity theorem extends
their agreement over the convex intersection. Conversely take the germ
of any active reading at each time. The overlap test makes this
independent of the choice and one active patch represents the result
throughout a time neighbourhood. This is a continuous lift.

The resulting graph is exactly that of the path algebra isomorphism
(`continuation_iff_residueTransport`). Existence of a final germ
satisfying the test characterizes its domain
(`mem_domain_iff_residueTransport`). Separate visits to the same point
may carry different germs.

## How many coefficients?

At $c\in D$, let a jet of depth $n$ have coefficients $v_0,\ldots,v_{n-1}$.
Its ring test is

$$
 (Z-c)^n\mid a-\sum_{j<n} v_j (Z-c)^j .
$$

In Lean `HasJet` accepts a sequence and ignores terms from $n$ on.
First, $(Z-c)^n\mid b$ exactly when $\chi_z(b)$ has vanishing order at
least $n$ at $c$ (`pow_dvd_iff`). Evaluation proves the forward direction.
Conversely positive order gives zero residue, hence $b=(Z-c)q$. The
order of the product reading equals one plus the order of the quotient
reading, including infinite order. Induction finishes without cancelling
a possible zero divisor in $A$. Applying this to the difference in the
display shows that $v_j$ must equal $\chi_{\cdot}(a)^{(j)}(c)/j!$
for $j<n$, and these coefficients always work (`hasJet_iff`).

Thus matching the same jets to all orders at a single overlap point
gives equal Taylor coefficients there and hence equal analytic germs.
Convexity again extends equality to the entire overlap. This also
justifies using the given Taylor jets at the ends. For arbitrary
nonanalytic endpoint data the Taylor coefficients need not determine
the germs.

Two elements of one chart agree modulo every power at one point
exactly when every interior character reads them alike
(`all_pow_dvd_iff`). This leaves an invisible ideal. For example, in the
closed-disk model adjoin a direct factor $\mathbb C$ and replace $Z$
by $(Z,v)$ for a boundary point $v$. The exceptional scalars of the
coordinate remain the same. Every interior $v-c$ is invertible, so even
all powers miss the extra factor. This example is a direct argument.
A faithful realization by the readings must quotient out their common
kernel.

[ResidueHolonomy](../../TDCSG/Continuation/ResidueHolonomy.lean) gives
two limits on truncation.

* At every point of every chart, $0$ and $(Z-c)^n$ have the same depth
  $n$ jet but different germs (`indistinguishable`). For example depth
  eleven reads through degree ten, the range used in the
  [Taylor tensor](tensor-taylor.md). That tensor's detection of strict
  return orders concerns a prescribed finite alphabet and affine input
  transport.
* For a [loop family](holonomy-finite.md) closed under reversal and
  concatenation and containing the constant loop, take a germ in its
  common domain integral over the fixed algebra. Its orbit is finite.
  For each pair of distinct returns some Taylor coefficient differs.
  A depth beyond all those indices separates every pair in arbitrary
  representing charts (`LoopFamily.exists_separating_depth`). This
  depth can depend on the germ.

### A sharp discriminant bound (written argument)

Write $b_1,\ldots,b_d$ for the distinct returning germs. The orbit
polynomial splits over the common algebra. Its discriminant
$\Delta=\prod_{i<j}(b_i-b_j)^2$ is a nonzero germ. Write $m$ for its
vanishing order at the base. Orders add in a product, so

$$
 m=2\sum_{i<j}\operatorname{ord}_x(b_i-b_j).
$$

Each summand is nonnegative. Agreement to depth $k$ forces the
corresponding summand to be at least $k$. Hence $m/2+1$ coefficients
always separate the branches.

For sharpness take the loop below, close it under reversal and
concatenation and include the constant loop. The square root and its
negative lift along every such loop since both directions of the
generator exchange them. Multiply by the entire factor $(z-1)^n$.
There are exactly two returns, $\pm(z-1)^n\sqrt z$, so the discriminant
is $4(z-1)^{2n}z$. Its order is $2n$, and the first differing coefficient
has degree $n$. Thus even a fixed orbit size of two permits arbitrarily
large required depth. A further question is whether a bound can be
computed from a supplied relation that may have repeated factors.

## Branch change and obstruction

[ResidueExamples](../../TDCSG/Continuation/ResidueExamples.lean)
imports the results above. In `squareRoot_jetTransport` a loop from
$1$ back to $1$ avoids zero. A square root $f$ with $f(1)=1$ passes the
jet test with output $-f$ and fails the scalar test with output $f$.
The loop projects a clockwise half-turn under squaring. Forcing agreement
whenever spatial disks meet would equate the first and last readings
at $1$, excluding this genuine continuation.

For any path from a nonzero point hitting zero,
`no_residueTransport_inv` excludes every terminal germ for the reciprocal.
Restrict a putative lift to the segment of time ending at zero.
Multiplication by the coordinate forces its product to continue the
constant one. At the endpoint that product has value zero.
