# Loop residues and a single logistic germ

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## Statements

Fix a positive integer $N$, put $E(j)=\exp(2\pi i j/N)$ and choose any
table $c:\mathbb Z/N\to\mathbb C$. Write
$$
 U(x)=x/(1+x),\qquad B_j(x)=-U(-E(-j)x),\qquad
 H_c(x)=\sum_{n\ge1}c(n)x^n.
$$
Here $B_j$ is the **negative** of the transported probe and its index
is the phase of its pole. Start with any $0<|x|<1$, in particular
$x=\exp(-u)$ for positive real $u$.

1. Above $w=x^N$, transport the inverse germ and its observations on an
   explicit circular arc, through any real angle upstairs. An angle
   $\pi+2\pi k/N$ gives the logistic branch at $-E(k)x$. With the
   angle $2\pi k/N$ the base closes and $H_c$ becomes the germ
   for $n\mapsto E(kn)c(n)$.
2. The residue $R_j$ at one of the continued Dirichlet series of this
   twist equals $\lim_{u\to0}u H_c(E(j)e^{-u})$ and
   $N^{-1}\sum_a E(ja)c(a)$. On the open disk,
   $H_c=\sum_j R_j B_j$. Thus the residues recover the germ.
3. A polynomial in selected branches agrees with this germ exactly
   when the selection contains every index with $R_j\ne0$. Those
   branches already suffice linearly. For primitive $c=\chi$ the
   required indices are the units, and $R_j=\chi^{-1}(j)R_1$.
4. With only loops and no change of basepoint at degree $D>0$, the
   exact criterion is $c(n+D)=(-1)^D c(n)$. For a primitive character
   it is $\operatorname{lcm}(N,2)\mid D$.
5. The dimension of the span of the translates counts nonzero
   **Taylor classes** of $c$, whereas the synthesis cost counts nonzero
   **Fourier coefficients**. For any Dirichlet character the dimension
   is $\varphi(N)$ and the ray stabilizer consists of $2j=0$ modulo $N$.

The [public import](../../TDCSG/Continuation/ThermalCover.lean) proves
these results in `TDCSG.Continuation.ThermalCover`. The principal statements
are `loop_residues`, `recovery`, `reads_iff`, `pure_primitive`,
`orbit_dimension` and `character_projective`.

## The marking and the two paths

In [ThermalCoverDisk](../../TDCSG/Continuation/ThermalCoverDisk.lean),
`exterior` uses the actual squared-distance profile
`Smoothing.logisticTurns` at unit width and normalized gain.
For centres $c_0\pm de/2$ with $|e|=1$ the marking
$$
 c_0+i e\sqrt{R^2-d^2/4+u}
$$
has squared distances $R^2+u$ when $d^2/4\le R^2$ and $u>0$.
Use either sign of $d$ in the lemma. The more general
`fermi_logistic` divides the squared excess by the width.
The equation $U^N=w(1-U)^N$ follows in `fermi_relation`.

[ThermalCoverPath](../../TDCSG/Continuation/ThermalCoverPath.lean)
uses the surface of analytic elements in the [bridge](holonomy-bridge.md).
At every time the inverse branch over $w(t)$ has prescribed value
$x(t)=xe^{it\theta}$ and $w(t)=x^Ne^{itN\theta}$, inside the punctured
unit disk. The nonvanishing derivative supplies the inverse germ
continuously. A second continuous path applies the observable to
these inverse elements. The theorem `terminal` also classifies independently
lifted observations on any supplied path of inverse germs over a loop
with root values inside the disk. Their endpoint must be one of the
unshifted branches, all attained by `unshifted`.

For the shifted observation, use $\theta=\pi+2\pi k/N$, with $k$
the least nonnegative representative. Compare germs over $(-x)^N$
in the local inverse coordinate near $-x$, then substitute $-z$ for
that coordinate. This gives $U(-E(k)z)$ near $z=x$. At odd $N$ the
basepoint has changed. At even $N$ it returns. The theorem
`view_eq_iff` ensures that the local inverse coordinate reflects
germ equality. No holomorphic extension of squared distance in the
original plane is used.

## Residues in two complex coordinates

[ThermalCoverSeries](../../TDCSG/Continuation/ThermalCoverSeries.lean)
uses the positive-sign inverse discrete Fourier transform for $R_j$.
The coefficient of $z^n$ in $B_j$ is $E(-jn)$ for $n\ge1$. Fourier
inversion and a finite sum of geometric series prove `hasSum_kernel`.
Rotating the argument multiplies coefficient $n$ by $E(jn)$, giving
the twist in `loop`. Its mean is $R_j$. Applying the
[periodic series theorem](holonomy-periodic-series.md) to that table
gives the ordinary Dirichlet series for $\Re s>1$, the cleared analytic
function at one and the residue. For primitive characters,
`character_path` allows a visit to one precisely on nonunit translates.

Independently, [ThermalCoverPole](../../TDCSG/Continuation/ThermalCoverPole.lean)
takes the complex limit of $(1-z)H_c(E(j)z)$ at $z=1$. Only the
summand indexed by $j$ contributes. As $u\to0$,
$u/(1-e^{-u})\to1$ by the derivative at zero. This proves the same
residue for the exponential kernel. The theorem `recovery` accepts
any list of the Dirichlet limits and reconstructs the full convergent
power series from translated logistic measurements. The exponential
residue and the Dirichlet residue coincide by calculation. Neither
is the residue homomorphism of a disk chart.

## Sharpness and the odd degree obstruction

In [ThermalCoverSupport](../../TDCSG/Continuation/ThermalCoverSupport.lean),
`Reads` uses the complex subalgebra generated by $az/(1-az)$ for
$a$ in a specified subset of the unit circle. Membership requires
only agreement of germs at the marked point. The identity theorem
propagates agreement throughout the disk. A polynomial omitting
$E(-j)$ is continuous at $E(j)$ and therefore gives zero after
multiplication by $1-z$ and radial passage to the limit. This is
impossible for $R_j\ne0$. The proof works even with unrelated extra
unit phases. The linear formula attains the bound. Division by a
nonconstant expression would invalidate the continuity argument.

[ThermalCoverCharacter](../../TDCSG/Continuation/ThermalCoverCharacter.lean)
uses Mathlib's Fourier transform of a primitive character. Its
proportionality factor is nonzero by inversion at coefficient one,
without evaluating a Gauss sum. Thus `primitive_count` gives
$\varphi(N)$ and `residue_primitive` gives the normalized pattern.
The unshifted logistic list at degree $D$ has multipliers $a$ with
$(-a)^D=1$. Hence every supported index must satisfy
$E(Dj)=(-1)^D$. Transforming back gives `pure_shift_iff`.

Here is a direct proof that **odd $D$ cannot work for a primitive
character**. In that case $E(Dj)=-1$ on every unit. Twisting by $D$
therefore negates the character, since its other values vanish.
Translation of the residue list gives $R_{1+D}=-R_1\ne0$, so $1+D$
is a unit. But
$$
 E(D(1+D))=E(D)E(D)^D=(-1)(-1)^D=1.
$$
Cancel the unit $1+D$ to obtain $D=0$ modulo $N$, contradicting
$E(D)=-1$. For even $D$, index one forces $N\mid D$ and that
divisibility suffices. This proof avoids a separate classification
of possible primitive conductors.

[ThermalCoverOrbit](../../TDCSG/Continuation/ThermalCoverOrbit.lean)
embeds the whole table space linearly in germs by synthesis.
Injectivity follows from the pole limits. Fourier inversion spans
all multiples of the table by arbitrary pointwise factors, giving
one independent coordinate for every nonzero Taylor class. For a
character, comparing the classes $1,-1$ forces $2j=0$ on a
projective return. Conversely a unit fixes every element of order
at most two. The scalar on the returning ray is $E(j)$. For example
the constant table has synthesis cost one and orbit dimension $N$.

## Checks and scope

Run the [downstream examples](../../scripts/continuation/ThermalCover.lean) with

```sh
lake build TDCSG.Continuation.ThermalCover
lake env lean scripts/continuation/ThermalCover.lean
```

They construct the same nonprincipal character modulo three as
`PeriodicSeries.chiThree`, prove primitivity, check two required
branches, exclude degree three for pure loops and verify degree six.
Other tests include a projective half-turn at four, actual transport
at five and a conditional primitive-character check at seven.

The choice of cover and coefficients is supplied. The results do
not derive the character from unmarked dynamics. They establish
the two residue limits independently of a Mellin integral identity.
An application to the five- and seven-site inverse problems would
need to identify the pair-histogram observable on regular orbits
with these periodic tables and control its polynomial extension
on irregular configurations. Tests on regular orbits alone cannot
establish that inverse.
