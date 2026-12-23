# Independent review of fivefold loop powers and signed determinants

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The sharp fivefold word, literal history powers, exact letter stretch
and phase evaluation are verified Lean results. The construction
starts from the logistic rim, uses a chosen projection and
substitution, and gives two written determinant identities and a
common continued Dirichlet series. I checked the written arguments
and reproduced their finite controls. The operator and analytic
continuation arguments are outside the Lean proof. The phase proof
needed the division lemma for a commutative group. I corrected the
lemma application before checking the final source.

[Loop guide](holonomy-loop-growth.md) · [Determinant proof and controls](physics-orbit-determinants.md)

## Loops, clocks and the torsion readout

The two histories are strings of five inverse generator letters, each
starting at zero. The pre-letter tests all have distance one and the
unrestricted affine word is the identity. The strict radius cutoff
for a nonempty history is exactly $r>1$. The arc interpolation has
winding pairs $(1,0)$ and $(0,1)$ about the two centres. Each chord
replacement is homotopic within a cap avoiding both centres. The
circle character in Lean is defined from two phases. The written
winding calculation identifies it with the chosen germ multipliers.

After a marker, both registers are powers of the previous
observed history. In ternary the second register stores one fewer
copy than the observed history, so the positive concatenation gives
the phase exponent $3n+j-2$. The two roots and division with remainder
of $n-4$ give the inverse to the exponent enumeration in either base.
The ratio recurrence has derivative $b/\lambda^2\le3/4$ on $[0,1/2]$.
It selects the clock on a two-sided itinerary, including ratio zero
on an all-digit past. This limiting case explains the unmarked
periodic weight $b^j$. A marked block's clock time also follows directly
from the ratio of actual letter counts, with every intermediate word
legal. The plate renders at 1400 by 740 pixels. The two counterclockwise
loops, the 35 and 70 letters and the residue cycle $1,2,4,3,1$ agree
with the formulas. [Plate 10](../figures/physics/10-orbit-determinants.svg)

The shortest-lift comparison applies to each positive logistic
half step. The sum of two angles of size below $5/24$ puts the
rotation within $5/12$ turns of winding $m$, so the relative sign
is $(-1)^m$. Even and odd choices exchange the band labels on the
upper strip. Closing a length-$j$ word means closing after $2j$ half
steps. In the signed full layer the half-step trace of the $2j$th
power is two. In ternary, toggling at the first side-changing pair
keeps its projected digit and the later side sequence. The involution
is valid for pointed traces and can alter least period. Each primitive
orbit of length $j$ contributes $j$ distinct starting positions to
the trace of every repetition. Dividing by total length produces the
correct repetition denominator when recovering the primitive product.

On the torsion vectors the change of variables $a\mapsto ar$ for a
unit $r$ replaces the conjugate coefficient by $\chi(r)$ times the
original Fourier vector. If $r$ is a nonunit at a marker, both
outputs have smaller order and stay in that smaller-order subgroup.
The repeated digit map lists a complete interval of $b^j$ translations.
There are $1+(b^j-1)/g$ translations divisible by $g=\gcd(b^j-1,q)$,
with $g$ fixed residues for each. This gives the unmarked trace
$b^j-1+g$. Marked paths fix the incoming residue through the final
reset block. A primitive cyclic list of markers and digits and its
primitive cyclic list of blocks have corresponding powers, so the
negative marker sign gives the factor $1+R$ per surviving copy.
Both models use the same periodic readout after specializing the
Dirichlet variable. At modulus five the finite power map has one fixed
point and one four-cycle in both bases. The principal character
continues to omit multiples of five in the marked series.

## Independent finite checks and projection sensitivity

The exact Lean experiment reproduced 22,224 pointed paths and 3,504
primitive cycles through weight 256 in binary. Ternary reproduced
16,004 and 3,556 through weight 81. It passed the unsigned and
modulus-three controls, the trivial character, the modulus-three
character and its lift to six, all four characters modulo five,
and the continuation checks at $0,-1,\ldots,-8$.

I independently multiplied the two-by-two integer angular matrices
along each pointed word and obtained the clock weight from the larger
eigenvalue. For a marked word this is the trace of the rank-one
matrix, and for an unmarked word it is $b^j$. I applied the product
to the raw modulus-five exponent pair $(1,r)$. An output $(x,y)$
contributes $\chi(x)$ when $y=rx$, with value zero at $x=0$.
Taking $\chi(2)=i$, I recovered $D$ from $-u\partial_uD=D$ times the
pointed trace series. Every coefficient through length four and
weight 81 matched the independent marked and unmarked factors after
multiplication, with 33 and 70 nonzero coefficients including the
unit. Some values of $[u^j[n]]D$ are below.

| $(j,n)$ | Binary | Ternary |
| --- | ---: | ---: |
| $(1,2)$ | $-4+2i$ | $2i$ |
| $(1,3)$ | $-2i$ | $-6-2i$ |
| $(2,6)$ | $4+8i$ | $4-12i$ |
| $(2,7)$ | $2i$ | $2i$ |
| $(4,16)$ | $-9+16i$ | $1$ |

Reassigning `EX` from digit zero to digit one on both sides changes
the trivial-sector coefficient at $(j,n)=(3,10)$ from 4 to 6. For
$\chi(2)=i$ modulo five the first difference is at $(3,11)$, from
2 to 0, because the character suppresses the weight-ten term.

More generally, keep all same-side pairs and reassign each of the
four side-changing pairs independently on each starting side to one
of the three digits. Let $x_i,y_i$ be the resulting signed
counts for digit $i$ in the two directions. Both vectors have sum
zero. At $q=1$ the original signed determinant persists exactly when
one of these vectors vanishes. For sufficiency group choices at the
first crossing in the balanced direction at fixed projected symbol.
Their sign sum vanishes inside every pointed trace, including powers.
In fact this sufficiency works for any torsion character because the
projected symbol fixes the residue update.

For necessity at $q=1$, the digit matrices are $I+H_i$, with
$H_i$ off-diagonal and entries $x_i,y_i$. Their sum is $3I$, keeping
the unmarked factor fixed. The marked determinant is the determinant
of the matrix series whose coefficient at $n\ge2$ is the product of
these digit matrices after the leading trit of $n-1$. Cutting at
markers proves this by the same pointed-trace identity. One digit
changes only off-diagonal entries. Its product with a bare-marker
coefficient has zero trace change and products of two one-digit
terms begin at weight 16. At weights 10 through 15 the changes are
therefore $x_i y_j+y_i x_j$ for suffix digits $ij$. If $x_0,y_0$ are
both nonzero the first difference is at 10. If exactly one is nonzero
it is at 11. If both vanish and both vectors are nonzero, it is at 14.

An exhaustive finite check forms the signed count vector of every
assignment of the four labels, whose signs are $(+,+,-,-)$, to the
three digits. For each ordered pair of vectors, scan suffixes $ij$
in order and take the first with $x_i y_j+y_i x_j\ne0$. Each side has
15 balanced assignments. Of the 6,561 ordered pairs, 2,205 keep the
determinant and 2,304, 1,728 and 324 first differ at weights 10, 11
and 14 respectively. These are the classification of the written
$q=1$ argument and the finite signed-count check.

[Experiment](../../scripts/physics/OrbitDeterminants.lean) · [Exact reproduction](physics-orbit-determinants.md#6-reproduction-and-next-tests)

## Analytic bounds and operator scope

Since the cyclic stretch is at least $2^j$, the absolute trace sums
converge locally uniformly for $\Re s>\log_2 9$, before using the spin
cancellation. The binary estimate from absolute marked block weights
also works with $\Re s>1$ and $\zeta(\Re s)<2$. The finite residue
polynomial, divided by the fixed-zero factor, has no zeros for
$\Re s>0$. Its removal separates the two analytic regularizations
from the shared scalar series.

Each centred periodic primitive changes the sup norm by at most
$2Q$. Summation by parts at one produces the negative boundary term.
For $k$ differences the cube integral yields a summable majorant
on compact subsets of $\Re s>1-k$. With the minimum real part on
such a compact set the integrated tail has the stated denominator
$\sigma+k-1$ and exponent $1-\sigma-k$. The two entire regularizations
agree after multiplication by the other denominator. The common
zeros of those denominators occur only at one because powers of two
and three are distinct. The sum at one reduces to the short interval
$N<n\le bN$, and the residue of the recovered series is the mean of
the readout. Thus the principal and nonprincipal cases require the
stated different treatments at one. The continuation uses the analytic
series produced by summation by parts. The raw primitive product is
justified in its absolute domain. The off-line zero is a consequence
of the signed readout $1-2\mathbf1_{3\mid n}$ and its explicit scalar
factor, independent of the character case.

On the periodic-plus-decaying space the descendant intervals of
length $b^k$ stay disjoint, and their minimum is at least $b^k n/2$.
This gives the remainder inverse by the norm bound in the guide.
Complete periods in the quotient bound the nonconstant part of
$A_b^k$ and isolate the constant eigenvalue $b$. The rank-one
inverse has a nonvanishing numerator at every scalar zero, preserving
its pole order even though the kernel is one-dimensional. For coprime
$q$ and six the two quotient maps are distinguished by the norms of
centred periodic primitives. In the square-summable control the
descendant tail still tends to zero at $\Re s=1/2$. Below it, cancel
two sibling values at their parent and divide each descendant value
among its children. This supplies homogeneous solutions even without
a scalar zero. The norm, clock and projected readout are essential
inputs. The constructions supply no self-adjoint realization of the
zeros.

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed 9,930 jobs with the 20 existing warnings in the eightfold and
twelvefold critical-radius files. Each assigned Lean source and the
separate `LoopGrowthCheck.lean` passed `lake env lean`. The four guide
examples and the independent examples below passed with `import TDCSG`.
`lake test` passed 4,654 engine checks. PILean checked 16 animations
with zero errors and zero labels closer than three pixels.

All 138 public declarations passed `#check` and `#print axioms`.
Only `propext`, `Classical.choice` and `Quot.sound` occurred. The
sources contain no placeholders, `native_decide` or added axioms.
All roots appeared with the expected declaration kind in the
77,831,958-byte export. Including dependencies, it contains 11,858
theorems, 4,580 definitions, 606 inductive types, 691 constructors,
608 recursors and three opaque declarations. Lean 4.36.0 accepted
this export in the empty default kernel. Source hashes matched
throughout the final public checks.

| Defining module in `TDCSG.Continuation` | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `LoopGrowthBasic` | 25 | 20 | 1 | 2 | 1 |
| `LoopGrowthBlocks` | 23 | 25 | 1 | 2 | 1 |
| `LoopGrowthClock` | 25 | 4 | 0 | 0 | 0 |
| `LoopGrowthPhase` | 7 | 1 | 0 | 0 | 0 |
| `LoopGrowth` | 0 | 0 | 0 | 0 | 0 |

The new and changed documents have working relative links, and the
two updated agent briefings parse as TOML. Plate 10 is a standalone
SVG, while the existing plate generator writes plates 1–9 and five
fan overlays. The determinant script reproduces the counts displayed
with the new plate.

## Reproducing the replay

Follow the [rim-depth replay](referee-report-rim-depth.md#reproducing-the-replay)
with the inventory above and the selector below. Match roots by
kind in the export and add `#check` as well as `#print axioms` for
each name. Run each example in a fresh file using
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.LoopGrowth, `TDCSG.Continuation.LoopGrowthBasic,
    `TDCSG.Continuation.LoopGrowthBlocks, `TDCSG.Continuation.LoopGrowthClock,
    `TDCSG.Continuation.LoopGrowthPhase].contains m
```

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open TDCSG TDCSG.Continuation.LoopGrowth

private def seven : Base.ternary.Block := (1, [⟨0, by decide⟩])

example : ∃! w : Base.ternary.Block, Base.ternary.exponent w = 7 :=
  Base.ternary.existsUnique_exponent (by decide)

example : ∃ s < (3 / 2 : ℝ), WordValid 5 s
    (letters (Base.ternary.read (Base.ternary.runBlock Base.initial seven))) 0 0 :=
  ⟨1, by norm_num, valid_letters _⟩

example : ¬ ∃ s < (1 : ℝ), WordValid 5 s
    (letters (Base.ternary.read (Base.ternary.runBlock Base.initial seven))) 0 0 := by
  let v := Base.ternary.read (Base.ternary.runBlock Base.initial seven)
  have hlen : letterCount v = 70 := by decide
  have hv : v ≠ 1 := by
    intro h
    have h' := congrArg letterCount h
    simp [hlen] at h'
  change ¬ ∃ s < (1 : ℝ), WordValid 5 s (letters v) 0 0
  rw [strict_letters_iff hv]
  exact lt_irrefl _

example : Base.ternary.stretch Base.initial (Base.ternary.runBlock Base.initial seven) = 7 := by
  rw [Base.ternary.block_stretch Base.positive_initial]
  norm_num [seven, Base.exponent, Base.child, Base.radix]

example : evaluate (1 : ℂ) Complex.I
    (Base.ternary.read (Base.ternary.runBlock Base.initial seven)) = -Complex.I := by
  have hI : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [Base.ternary.evaluate_runBlock_mod (evaluate 1 Complex.I) Base.initial seven
    (q := 4) (k := 1) hI (by simp [Base.read, Base.initial])]
  change Complex.I ^ 3 = -Complex.I
  rw [pow_succ, Complex.I_sq, neg_one_mul]
```

</details>

The balanced-direction test suggests a detector question. An open
path can see a transition in the unbalanced direction even when all
closed traces cancel. A finite control could compare the forward and
returning readouts on the same winding words and ask which data
reconstruct the individual transitions. The corresponding formal
step is to prove the trace involution on the actual pointed coding,
including repetitions, before formalizing the determinant identity.
