# Independent review of thermal readout, exterior spin and chord multiplication

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The abstract thermal detector and the spectrum observer are public through
[TDCSG.Continuation](../../TDCSG/Continuation.lean). The one-center spin
and marked chord observer are public through [TDCSG.Walls](../../TDCSG/Walls.lean).
The main interfaces also elaborate through [TDCSG](../../TDCSG.lean).

## Degree with reversed probes

In the normalized variable $x=e^{-u}$, the plain slow reading and its
reverse gain $0<\rho<1$ are
$U=x/(1+x)$ and $W=\rho x/(1+\rho x)$. The second reading uses the
meromorphic distance-ray formula. At radius $r$ with $r^2=R^2+u$, its
argument is $ir$ and the affine complement gives $W$ with
$\rho=e^{-2R^2a}$ at inverse width $a$. A real turn about the physical
center leaves the distance unchanged. The bisector marking uses a common
positive radius and $d^2/4\le R^2$ to supply the same squared excess
for every $u>0$. The formulas at both centers follow by changing the sign
of $d$. The bank grants access to the reverse ray observations.

The fast reverse probe does not lower the degree bound. Let $D$ be the
slow denominator, $B=(1+X^m)(1+\tau X^m)$ the fast denominator and
$k=d+1$ the degree budget. Clearing denominators leaves
$PB^k+X^m DQ$, because a monomial with any fast factor has an unused
slow denominator. The first summand has $\deg P\le k\deg D$. With
$F=p/(1+X^m)$ the cleared left-hand side is divisible by $D$. Coprimality
gives $P=DA$ with $\deg A\le d\deg D$. Dividing by $D$ and reducing
modulo $X^m$ now gives $pD^d\equiv A$. All these steps use an infinite
regular chart, since equality of the cleared polynomials is checked
there. In the other direction the two slow readings and constants span
$1/D,X/D,X^2/D$ at degree one if $\rho>0$. At $\rho=0$ only the first
two are required. Splitting $pD^d$ at degree $m$ supplies the synthesis
using just the plain fast probe. The first strictly positive coefficient
gives the missing coefficient at $d\deg D+1$ when this index is below
$m$. This yields $m$ and $m/2+1$ at even $m$ for positive tables.

For complex $p$ with $p(0)=0$, nonzero linear coefficient and a
surviving pole at $e^{i\pi/m}$, the first frequency and this pole
force rates $(1/h,mn)$ for $h>0$ integral and $n>0$ odd. The rate
argument clears a finite exponential identity using samples on the
positive exterior. The proof of slow-width uniqueness uses invariance
of the rescaled block under multiplying by an $h$th root. The
cross-product polynomial has its top coefficient cancel at the boundary
$M=2m$, which is needed for $h=2,n=1$. Coprimality with the rotated slow
denominator would then force the block constant. With $h=1$, a fast
multiple $n>1$ instead implies that $1+X^m$ divides $pD^d$, contradicting
the pole. These arguments support uniqueness at the optimal budget,
including complex coefficient cancellations. The single-mark example
shows why a finite chart can lose the lower bound. A nonzero first
entry also precludes an odd periodic table of period $N$. Shifting
by $Nm$ would preserve the value by periodicity and negate it by the
alternating block law. The prime polygon character belongs to a
different observer.

Independent rational polynomial multiplication gave the two optimal
degrees for positive examples at every even length from two through
24 with three reverse gains. It also reproduced the slow rate $1/2$
control of degree eight, the three-factor plain table $X-X^3$ and the
two-factor reverse table $X-X^3/2$ at gain $1/2$.
[Proof and statement scope](holonomy-thermal-tensor.md) ·
[Lean checks](../../scripts/continuation/ThermalTensor.lean)

## The physical spin chart

Fix a strict exterior point, a unit ray and a lift with $q=1$ on
that ray. The path $z=c+erq^2$ has fixed radius during repeats of a
single centered letter. The separate normalized radial sensor gives
$x\in(0,1)$, and $y=xq$ maps the lifted exterior bijectively to the
punctured unit disk. The inverse uses $r=\sqrt{R^2-h\log|y|}$ and
$q=y/|y|$. At other angles, phase-sensitive observations require the
marked lift. The scalar radial reading stays constant on this orbit.

A positive mathematical move uses an inverse-direction exterior letter.
The multiplier $s=e^{i\pi/N}$ satisfies $s^N=-1$. The continuous
interpolation has base $y^{2N}$ and makes one positive winding per
letter. Forward clockwise letters give the opposite winding. Using
$N-1$ clockwise letters for a positive move reaches the same site
but gives the opposite sheet. Strict exterior testing fixes the rim.
Lean connects the lifted word with analytic element transport. For the
positive Fourier residue $R_j$, the synthesis uses Fermi exponent
$N-2j$ modulo $2N$, since $\operatorname{bose}(a,y)=-F(-ay)$.
At primitive odd modulus the required slots are the units modulo $2N$.
At five they are $1,3,7,9$ and the next loop gives $2,4,8,0$.
The first two nonzero coefficients give projective period $2N$ for
any character of odd modulus. The normalized sheet trace keeps the
even coefficients and gives $\chi(2)H_\chi(y^2)$. In particular it
vanishes at even modulus. The vanishing condition concerns the
modulus at which the character is evaluated.

The physical chord formula uses differences from a marked starting
site. The weight is $D(3-D)$ at normalized squared chord $D$. Its
Poisson sum gives the character kernel at the original odds $x$,
and the fivefold sheet trace gives the negative of that chord reading
at $x^2$. An independent Lean client checked that the actual
`SpinOdds.five` produces this same pointwise weight in
the spectral observer.

On either sheet the radial and tangential stretches have ratio
$4r^2/h$. The square coordinate keeps this ratio. Outside each
exceptional circle $4r^2=h$, conformal transitions would preserve the
unordered principal axes. For distinct centers the radial directions
can share those axes only on the line of centers or the circle with
the centers as diameter. A second-center rotation pulls the first
chart metric back to one with radial center $g^{-1}c$, and the same
test applies on any open patch where the step is active and both
endpoints lie in the first exterior. The local written obstruction
applies to these prescribed odds charts and to local sheet choices.
Claims about arbitrary atlases require a separate rigidity argument.
[Spin, chords and the two-center calculation](walls-spin-odds.md) ·
[Lean checks](../../scripts/walls/SpinOdds.lean)

## Complete multiplication from a weighted distance table

The canonical observer prescribes a nonprincipal even character before
reading the array. The diagonal weight vanishes and the ordered
off-diagonal pairs give at most $p(p-1)$ nonzero frequencies. Each
frequency and its reciprocal encode the same squared distance. All
contributions in a frequency fiber have the same weight, so a visible
pair survives grouping even at a coincident reciprocal root. The actual
normalization $a(1)=1$ is part of the test and supplies the unit
in the arithmetic reduction.

First fix one factor. The multiplication defect is supported on the
original frequencies and their powers. Twice the frequency count
bounds the Vandermonde test in either factor. Iterating the two tests
shows how the cutoff on factors decides the complete law. For a prime
powering exponent avoiding the orders of all nontrivial torsion ratios,
the frequencies have distinct images. The complete law makes the
images permute the support by uniqueness, proving every frequency has
finite order. Their order lcm is the least period. A nontrivial divisor
of that period must give a zero value, since a nonzero value there
would yield a smaller period.

Reducing the algebraic integers $p^2 a(n)$ in characteristic $\ell$
removes the $\ell$-part of the period. A multiple of $\ell$ congruent
to one modulo the remaining period then has value zero and value $p^2$
in the residue ring. Hence the only possible prime divisor is $p$.
A primitive root of the resulting prime-power order brings its full
unit orbit into the support. The count permits at most exponent two.
At exponent two every pair is used once per orientation, so each
coefficient has modulus at most $(p-1)/p^2$. Parseval demands modulus
$1/p$ on this single orbit, a contradiction. Lean checks these steps
from the measured array, giving least period $p$ and a witness on the
prime root grid for each visible distance. The reusable prime-period
lemmas also give exact frequency support and squared modulus $1/p$.

The written finish compares with the regular polygon, for which finite
Fourier orthogonality gives the prescribed character. The reference
modulus is $\sqrt p$ for every nonzero grid weight. The measured
coefficient moduli require $p$ unordered pairs per distance class,
exhausting all pairs. The mean squared distance is two under the
stated centering and normalization. Applying the odd chord-grid
geometry gives the regular polygon. The reference evaluation, this
exhaustion and geometric step are written in the spectrum proof.
For distinct sites at composite orders the modified weight keeps its
grid values and forbids invisible off-grid distances. The exponent
choice in the proof rotates an occupied off-grid frequency to one
whose corrected weight has modulus above $N^2$. All contributions
there have that same weight, so the coefficient would have modulus
above one, contradicting Fourier inversion. The short test is
written as well. Its two combinations are $\mathbb E|w|^2$
and $\mathbb E[|w|^2G_p]$. The latter vanishes only when visible
distances are on the grid, and the former then exhausts the histogram.
These statements use the specified observer and do not require a
physical word generating the sites.

I independently evaluated the regular pentagon and heptagon through
two periods by exact character arithmetic and recovered $a(1)=41/16$
and $A=577/32$ on the square with its center. Distances above four
remain valid polynomial evaluations. The finite multiplication theorem
supplies exact identification, and the local squared-distance law
for the two short combinations is a separate written conditioning
result.
[Complete proof and Lean boundary](holonomy-multiplicative-spectrum.md) ·
[Lean checks](../../scripts/continuation/MultiplicativeSpectrum.lean)

## Replay

The aggregate library and all 23 example modules built with
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2`. The
build reported the existing unused-tactic warnings in the order-eight
and order-twelve modules. The test driver passed 4,654 self-tests and
all 16 animation checks. All three downstream scripts elaborated,
including the physical and formal boundary controls above. Fresh topic
and aggregate clients checked the types and axioms of all 302 public
declarations, with 161 in thermal readout, 79 in exterior spin and
62 in the spectrum observer.

The default Lean kernel accepted the 370,487,801-byte export in
format 3.1.0 from an empty environment. The 302 roots included 208
theorems, 55 definitions, seven inductive types, 25 constructors and
seven recursors. The export contained 41,903 theorem names, 10,862
definitions, 996 inductive types, 1,115 constructors and 998 recursors.
Only `propext`, `Classical.choice` and `Quot.sound` occur in the
export or the aggregate axiom checks. Use the
[replay recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this defining-module selector.

```lean
  let selected (m : Name) :=
    m.toString.startsWith "TDCSG.Continuation.ThermalTensor" ||
    m.toString.startsWith "TDCSG.Walls.SpinOdds" ||
    m.toString.startsWith "TDCSG.Continuation.MultiplicativeSpectrum"
```
