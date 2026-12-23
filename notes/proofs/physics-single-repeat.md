# Zero-total mixture weights from graph gaps

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At order 49 a calibrated graph gap subtracts the cyclic-table contraction
from the product-table contraction at the same unknown rational weights
and the same positive replica count. Write $p=abc$, $E=a^2+b^2+c^2$ and
$K=p^5E$ for weights with $a+b+c=0$. For every graph with at most
seventeen entries the gap is a known scalar multiple of $K$. A single
column repetition reads $4116K$. The dependence therefore holds across
arbitrary wirings, including loops and parallel edges.
[Graph proof](../../TDCSG/Physics/SingleRepeatGraph.lean)

For two zero-total weight triples with the first product nonzero,
`separates_weights_iff` gives the exact minimum possible graph size.
The minimum is seventeen if their values of $K$ differ. If their values
of $K$ agree but their unordered weights differ, the minimum is eighteen.
The fixed joint row and difference repetition attains eighteen by
reading $605052p^6$. If the weights agree up to permutation, every graph
gap agrees. Whether a distinct rational pair actually requires eighteen
remains open. [Joint recovery](physics-mixture-recovery.md)

## Why every graph has the same weight dependence

Below seventeen all gaps vanish at zero total. For seventeen entries,
every colouring with nonzero coefficient has at least five of each colour.
Its counts are therefore a permutation of $(7,5,5)$ or $(6,6,5)$.
The coefficients are invariant under cycling colours. After the common
factor $p^5$ is removed, summing the monomials over a cyclic orbit gives
$E$ in the first case and $ab+bc+ca=-E/2$ in the second. This gives the
coefficient in `gap_factor` by summing the coloured coefficients with
the corresponding multipliers and dividing by three.
[Colour count theorem](../../TDCSG/Physics/TorsionSignedColour.lean)

The same equality test holds for gaps of graph sums over distinct full
states. Partition ordinary assignments by equality of full states and
subtract proper identifications inductively. The calibrated 17-entry
column repetition remains a witness because its nine vertices preserve
the normalized gap under injectivity. This concerns polynomial moment
gaps. Exact observations of mixed entries, such as individual transcript
events with a weight-dependent reply alphabet, are a separate experiment.
[Anonymous graph model](physics-anonymous-graph.md)

## Primitive directions and prime exponents

Up to permutation every zero-total rational triple with nonzero product is
$s(a,b,-(a+b))$ with $a,b$ positive coprime integers and $s$ a nonzero
rational. Let $P=ab(a+b)$, $Q=a^2+ab+b^2$ and $F=P^5Q$.
Then $K=-2s^{17}F$. Also $P$ and $Q$ are coprime. Modulo each of
$a,b,a+b$, the norm $Q$ is the square of a coprime integer.
Two primitive directions can have equal readings at nonzero rational
scales exactly when their values of $F$ differ by a rational seventeenth
power. Equivalently, at every prime $\ell$ their values of
$5v_\ell(P)+v_\ell(Q)$ agree modulo seventeen.
[Arithmetic proof](../../TDCSG/Physics/SingleRepeatArithmetic.lean)

This criterion proves recovery for two primitive directions whose
products are fourth-power-free and whose norms are fifth-power-free.
More generally, in each direction the product exponents may range
through sixteen if their positive residues after multiplication by five
lie in $5,\ldots,16$. The norm exponents lie in $0,\ldots,4$.
Coprimality lets each residue recover the originating factor and its
exponent. The two factors then agree across the directions. Equality of
the readings fixes the common scale by the odd seventeenth power, and
the scaled product and energy recover the unordered weights.
Independently the norm is always odd and its exponent at three is
at most one. Prime three rules out a rational scaling collision between
$(1,1,-2)$ and $(1,2,-3)$, whose residues are one and five.
[Recovery proof](../../TDCSG/Physics/SingleRepeat.lean) · [Exact controls](../../scripts/physics/SingleRepeat.lean)

## A curve for each nonzero reading

Put $C=K/2$ and $D=(a-b)(b-c)(c-a)$, now using the actual rational
weights. The discriminant identity
$D^2+27p^2=4(E/2)^3$ yields, with $x=1/p$ and $y=D/p$,
$$
y^2=4C^3x^{17}-27.
$$
At fixed $K\ne 0$ the coordinate $x$ recovers $p$, then $E$ and the unordered
weights. Conversely a nonzero rational $x$ comes from such weights
exactly when $T^3-Cx^5T-x^{-1}$ splits as three rational linear factors.
Their roots give the weights. The two signs of $y$ correspond to the two
orientations of the difference product when it is nonzero. The replay
checks the split point $K=-192$, $x=-1/2$ from $(1,1,-2)$. It also checks
$K=6$, $x=1$, $y=9$, where the cubic $T^3-3T-1$ has no rational root.
[Curve reduction in Lean](../../TDCSG/Physics/SingleRepeat.lean) · [Exact controls](../../scripts/physics/SingleRepeat.lean)

The degree-seventeen polynomial is squarefree for $C\ne 0$. Its derivative
can vanish only at $x=0$, where the polynomial equals $-27$. The smooth
projective model has genus eight, so Faltings' theorem gives finitely many
unordered rational triples on any fixed nonzero level. This is a written
corollary using Faltings externally. It gives neither an effective height
bound nor uniqueness. Stewart and Xiao's representation theorem assumes
nonzero discriminant of the binary form itself, whereas $F=P^5Q$ has
repeated factors. [Faltings](https://doi.org/10.1007/BF01388432) ·
[Stoll on hyperelliptic curves](https://www.mathe2.uni-bayreuth.de/stoll/papers/CAR-2014-01.pdf) ·
[Stewart and Xiao](https://arxiv.org/abs/1605.03427)

On the repeated-weight level $K=-192$, put $u=-2x$ and $v=y/9$.
The curve becomes $u^{17}=1+3v^2$. With $u\ne0$, a rational point
must also split $T^3-3u^5T+2/u$ to give weights.
The [primitive integer systems](physics-repeat-fibre.md) characterize
exactly when there is a second unordered triple. Their exclusion
uses two results of Darmon and Merel as explicit hypotheses in Lean.
The general question for other nonzero levels remains open.

```sh
export GIT_ALLOW_PROTOCOL=file
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.SingleRepeat
lake env lean -DwarningAsError=true scripts/physics/SingleRepeat.lean
```
