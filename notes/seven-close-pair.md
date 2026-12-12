# A strict upper bound for the order-seven critical radius

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Lean proves
$$
r_c(7)\le 1.6235766 < \texttt{Seven.candidate}
= 1.62357803128285\ldots.
$$
The candidate comes from thresholds of the origin's orbit. The proof uses an
infinite orbit of another seed at the candidate as a model. Two folded walks
with close endpoints realize both generators of a scaled copy of that orbit
at the smaller radius. The exact critical radius and its algebraicity remain
open.
[Lean upper bound](../TDCSG/CriticalRadius/SevenClosePair.lean) ·
[Origin thresholds](seven-candidate.md) ·
[Model infinite orbit](seven-upper.md)

## From two endpoints to a scaled orbit

Put $\zeta=\exp(2\pi i/7)$. A folded switch with digit $k$ maps
$z$ to $\zeta^k-z$. A word is valid in a folded disk if the start, the end
and every intermediate point lie in the disk. The conversion to physical
coordinates on the left disk is $z\mapsto 2z-1$, so physical radius $r$
gives folded radius $r/2$.
[Folded walks](../TDCSG/CriticalRadius/FoldedWalk.lean)

The two words start at $\zeta^6/2$ and $\zeta/2$ and have lengths $58{,}470$
and $59{,}472$. Write $P$ and $Q$ for their exact folded endpoints.
Each word has even length, so adding an offset to its start adds the same
offset to its endpoint. For a seed with folded coordinate $1/2+x$, apply
each initial rotation to the whole seed. The two endpoints as functions of
$x$ then have the forms
$$
P+\zeta^6 x,\qquad Q+\zeta x.
$$
Following the first word and reversing the second relates $x$ to the
offset $y$ for which these endpoints agree. Solving the equality gives
$$
y=c+\zeta^5(x-c),\qquad c=\frac{P-Q}{\zeta-\zeta^6}.
$$
Four repetitions give the clockwise turn by $\zeta^{-1}$. Negation
gives the same turn about $-c$.

The two fixed words are valid at folded radius $s=0.81178713$. A perturbation
of magnitude at most $r/2-s$ preserves their validity at physical radius $r$
because each switch is an isometry. For a model radius $R=\texttt{Seven.candidate}$,
points in either disk of radius $R|c|$ about $\pm c$ have norm at most
$(1+R)|c|$. This bound fits in the available margin at $r=1.6235766$:
$$
(1+R)|c|
\le (1+1.63)\frac{0.000000665}{1.55}
< r/2-s = 0.00000117.
$$
Here Lean bounds $|\zeta-\zeta^6|$ below by $1.55$ and proves
$0<|P-Q|\le 0.000000665$. The positive gap makes $c\ne0$, so the physical
embedding $z\mapsto 2cz$ is injective. The proof checks membership in
the union of the physical orbits of the scaled seed and its negation,
conjugate and negated conjugate. Both generators of the scaled model
preserve this union along the embedded orbit. Its infinitude gives an
infinite physical group at radius $r$.
[General close-pair criterion](../TDCSG/CriticalRadius/LocalCopy.lean) ·
[Order-seven margin](../TDCSG/CriticalRadius/SevenLocalCopy.lean)

## How the kernel checks the words

The certificate stores folded positions on a dyadic grid of scale $2^{62}$.
An integer coordinate $a$ represents $a/2^{62}-2$, so the updates use
natural-number arithmetic. The checker compares squared radii by integer
arithmetic, checks that each coordinate subtraction is defined without
truncation, and requires the final grid point of each block to match the
start of the next. It checks the start, every intermediate grid point
and the end of each word against the closed disk of radius $0.81178712$.
Every block is checked by `decide +kernel`.
[Grid and block checker](../TDCSG/CriticalRadius/SevenClosePair.lean)

There are seven valid switch digits, $0$ through $6$, stored in three bits
each. A `.block size (pack [...])` combines its hexadecimal limbs as a
single integer, with limb $j$ shifted left by $256j$ bits starting at $j=0$.
Starting with the least significant bits, read the integer modulo $8$ and
then divide it by $8$. Repeat for exactly `size` digits, including any zeros
in the high bits, and require the remaining integer to be zero. The
chronological word of an `.append` is its left word followed by its right
word. Each full block has $512$ digits.
[Packed certificates](../TDCSG/CriticalRadius/SevenClosePair.lean)

The grid proof encloses the first root of unity using the real cyclotomic
cubic and the positive imaginary part of the unit complex number. A power
estimate and rational calculations give a norm error at most
$\varepsilon=8\cdot10^{-15}$ for every grid root and each half-root start.
Each exact switch subtracts the input from the corresponding root, so it
increases the bound on the norm error by at most $\varepsilon$.
Through $60{,}000$ switches the error is at most $60{,}001\varepsilon$.
The checked grid radius plus this error is below $0.81178713$.

The final grid coordinates have the same imaginary component. Exact
arithmetic bounds their distance between $0.000000663$ and $0.000000664$.
Including the endpoint errors $58{,}471\varepsilon$ and
$59{,}473\varepsilon$ proves the stated positive gap for the exact
endpoints. All disk and gap bounds in the certificate are rational
inequalities checked in Lean.
[Root bounds, error propagation and endpoint check](../TDCSG/CriticalRadius/SevenClosePair.lean)

## Consequences at the candidate radius

Since the candidate is strictly above $r_c(7)$, there is an infinite
injective normalized switch walk there whose centres lie in finitely
many translates of a subgroup with a proper integer height. Properness
means that any simultaneous bound on the norm and on the absolute
height allows only finitely many subgroup elements. There is also a
single coset bound for all prefix lengths in the bounded-coset threshold
criterion. Signed switch balance fails at the candidate, and some positive
tolerance admits no bounded folded potential for the unit weight.

The conditional coset obstructions that assume equality with the candidate
are vacuous. The contact obstruction at the candidate still holds, and
the two-window descent assumptions cannot all hold there because they
would imply equality.
[Lean consequences](../TDCSG/CriticalRadius/SevenConsequences.lean) ·
[Candidate contacts](seven-candidate.md#boundary-contacts-at-the-candidate-radius) ·
[First-return tests](seven-induction.md)
