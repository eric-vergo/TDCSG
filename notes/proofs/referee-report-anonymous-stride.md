# Independent review of anonymous stride reconstruction

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The [anonymous stride reconstruction](holonomy-anonymous-stride.md) passes.
One full repeated entry block determines the ratio and labelled operator
law at its least period. The only modulus ambiguity is a descent from
$2M$ to odd $M$ when the discarding idempotent acts as the identity.
Lean checks the parity correction on the operators and the nonzero
determinant residue at one. The primitive factor reconstruction,
cotangent correction and general derivative bound have written proofs.

## Period, ratio and parity

For a coefficient in row $x$ and column $y$, normalizing the row gives
the ratio $w=y/x$. The translation of the column delta is by $w/y$
because translations act on functions by precomposition. At an arbitrary
entry $(r,t)$ the appropriate stride multiplier is therefore $wr/t$.
For a row period $d$, any natural representative of this unit multiplies
$d$ to another period. Covariance then makes every operator $d$-periodic.
The shift from one to $1+d$ gives identity, so the invisible-offset
test forces $N\mid 2d$. If $d<N$, this gives $N=2d$. Were $d$ even,
its residue would be divisible by two and the same test would force
$N\mid d$. Equality on a repeated positive block also gives the value
at zero by periodicity. At the least level the unit positions have a
single one. That location recovers the ratio before the other entries
are reconstructed. At an odd doubling, reduction on the units is a
bijection and the smaller law acts on precisely the reduced labels.

I independently enumerated the permitted line selections and evaluated
their entries in cyclotomic arithmetic at levels 1 through 16. The
1,599 law and ratio pairs gave distinct blocks at each fixed level.
Exactly 25 descended, at levels 2, 6, 10 and 14 with counts 1, 4, 8 and
12 respectively. Each descended block matched the reduced ratio and
the smaller law. This includes level one and the constant block.

At $2M$ the CRT coordinates of an even stride are $(0,\bar n)$.
Thus its operator is $C_{\bar n}P$, where $P=B_{1+M}$, while the odd
stride is $C_{\bar n}$. This gives the subtraction by $I-P$ on even
strides, including zero. On a killed line the even ordinary sum is
$2^{-s}c_\chi(2)F_{C,\chi}(s)$ by multiplicativity. On the signed
cotangent side use $n=2k$ after the subtractions. The series is
absolutely summable and $\Delta_{2k}(u)=\Delta_k(u/2)/2$. In the finite
cotangent block the same dilation accounts for the regular constant by
the prefactor, and the zero-site pole changes by $-i r(0)/u$. At level
six the sign projection can change the least period while the zero-site
coefficient stays zero. [Coefficient and analytic formulas](holonomy-anonymous-stride.md#parity-corrections-in-the-coefficients-cotangents-and-l-functions)

## Primitive factors and finite tests

The realizing line character lives on a divisor of the level and
induces the prescribed original character by agreement on units.
The original and realizing Dirichlet series agree after clearing the
factors at the primes lost on increasing the character level. Passing
to the common primitive character shows that the primes dividing its
conductor are forced zeros. Every other prime dividing the level either
has the primitive value or contributes one deleted Euler factor. The
full block sees those choices individually. For $\Re s>0$ all finite
factor denominators are nonzero by the strict modulus bound. At one
Mathlib's nonprincipal nonvanishing applies after clearing the factors.
The principal mean is positive since its coefficients are zero or one
and the coefficient at one is one. Together these give a nonzero
punctured determinant residue.

A first different coefficient dominates its tail as the real argument
tends to infinity, so a single suitably chosen real centre works for
each finite known menu. At a prescribed centre with a nonvanishing
common primitive factor, cancel that factor and the shared optional
factors. The remaining nonempty squarefree products from the two
prime sets yield distinct frequencies. A Vandermonde matrix then
gives the stated derivative budget. This argument uses labelled
character lines. At level 66, the quadratic line modulo eleven has
values $-1$ and $1$ at two and three. The two local factors give
$(1+1/2)(1-1/3)=1$. Their logarithmic derivative at one equals
$-\log 2/3+\log 3/2>0$. The nonprincipal difference persists in each
entry with a nonzero Fourier weight. The finite parts therefore
collide at one and their first derivatives separate.

At level 14 all six unit ratios have exactly three positive
difference coefficients per period. At ratio three they occur at
strides 2, 4 and 8, each with gap $1/3$. At level 24 and ratio five
the difference on strides $3m$ with $m$ odd has four values
$(-1/4,1/4,0,0)$ in the successive odd classes modulo eight. All
other strides agree. Pairing $8k+1$ with $8k+3$ gives one strict sign
at every positive real argument, with a locally convergent series
in the positive half-plane. Thus each determinant pair needs and
admits one extra labelled stride entry. The written proof does not
assume stochasticity at 14. [Finite collision calculations](holonomy-anonymous-stride.md#the-determinant-ties-at-14-and-24)

## Verification and replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/continuation/AnonymousStride.lean
~~~

The library and all 23 example modules built in 11,824 jobs. The
20 unused-tactic warnings came from the existing eightfold and twelvefold
critical-radius files. All 4,654 self-tests passed. The engine found
no errors in 16 animations and no labels closer than three pixels.
The replay script passed. Fresh clients imported `TDCSG`,
`TDCSG.Continuation`, and the topic modules.
They tested the unit coefficient and unequal ratios at five, reduction
from six to three, the correction at stride zero, the determinant
residue at level one and single-factor extraction at level two.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with the [public root kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Continuation.AnonymousStride"
~~~

All 25 public roots passed `#check` and `#print axioms`. I matched 21
theorems and four definitions by name and kind. Lean 4.36.0 accepted the
483,844,163-byte export from an empty environment with the default
kernel. The declaration closure contained 52,230 theorems, 13,032
definitions, 1,217 inductive types, 1,324 constructors, 1,219 recursors
and two opaque constants. Its only axioms were `propext`,
`Classical.choice` and `Quot.sound`. The three modules and replay script
contain no proof placeholders, native decision shortcuts or new axioms.
I parsed all eleven role files, checked 355 local links including 18
anchors, and compared the portable goal byte for byte.

The reconstruction uses exact repeated data. Finite-precision recovery
and disk-word preparation for these general extensions remain open.
