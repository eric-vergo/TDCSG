# Independent review of equal-order stabilizer suborbits

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The five wall modules and the two frontier modules are available through
`import TDCSG`. For each admissible equal order $n$, write $T$ for the
universal infinitude radius of the closed union. At
$r\ge100(\lceil4(T+10)\rceil+1)$, the stabilizer of any $q$ in the closed
union sends every distinct $p$ there to a set whose closure contains
an open ball. The uniform sufficient radius is $47{,}700$. The tenfold
construction supplies the same interior conclusion at $r\ge40$.
These bounds include equality. The resulting phase-free permutation
obstruction covers any code with two or more orthonormal logical columns
supported in the closed union, including infinite support.
[Suborbit theorems](walls-pair-general.md) ·
[One-register equations](walls-permutation-kl.md)

## Constants and the fixed split word

Admissible equal orders are five and the integers at least seven.
For $n\ge7$ the contraction chord satisfies
$\lVert1-\operatorname{contraction}(n)\rVert\le 2\pi/n<0.9$.
The denominator of the explicit upper bound is therefore at least $0.1$,
giving $T\le29+8/0.1=109$. The exact fivefold formula also gives this
inequality. Consequently the natural-number ceiling is at most $476$,
and the added unit in the radius hypothesis gives $100(476+1)=47{,}700$.
[Existence bound](../../TDCSG/Supercritical/Existence.lean) ·
[Uniform radius](../../TDCSG/Walls/PairGeneralInfinite.lean)

A nearest power of the generator maps the half-difference $v$ to
$|v|a$ with $\operatorname{Re}a\ge0.8$. The proof uses
$\cos(\pi/n)\ge0.807$ and the double-angle formula for
$\cos(2\pi/n)\ge0.3$. Of the first power and its conjugate, choose
one with nonnegative contribution from the imaginary parts to the real
projection of $b=\zeta a$. It gives $\operatorname{Re}b\ge0.24$ and
$\zeta\ne1$. A root near $-1$ supplies the unit direction $e$ with
$(-e)^n=1$ and $\operatorname{Re}e\ge0.8$. Conjugate it as necessary
so that $\operatorname{Im}b\,\operatorname{Im}e\ge0$. The projections
of $a$ and $b$ on $e$ are at least $0.8^2-0.6^2=0.28$ and
$0.24\cdot0.8=0.192$ respectively, both above the required $0.19$.
This uses powers available at odd orders as well.
[Angle estimates](../../TDCSG/Walls/PairGeneralAngles.lean)

Set $s=r+\min(|v|,0.05)$ and $l=s-2|v|$. The placement satisfies
$-2\le l<r<s$, so the first site misses the left disk and the second
lies strictly inside it, even when $l$ is negative. The midpoint is
strictly inside the right disk of radius $r-|v|$. After the split,
each pair of turns uses $(-e)^{-1}$ about the right centre and $-e$
about the left. Its effect is subtraction of $D=2(1+e)$. At step $j$
the two distances have the form $|LA-c|$, with $A=a$ or $b$ and
$c=2+jD$ or $2+jD+2e$. For $p=j+1$ both choices satisfy $|c|\le4p$
and $\operatorname{Re}(A\overline c)\ge0.48p$. For $L\le0$ use the
bound $2+4p$. For $0\le L\le r+0.05$, the squared norm is at most
$(r+0.05)(r+0.05-0.96p)+16p^2<(r-0.3p)^2$ when $r\ge100p$.
The estimate at $j=k$, together with $k\ge4(T+10)$, gives
$|z|<r-(T+1)$ for both final sites. The open intersection of all
these strict tests gives a neighbourhood on which the **same word**
sends the perturbed pair to $X+t,Z+\zeta t$. The public theorem
`exists_pair_general_word` takes the word outside the neighbourhood
quantifier. Its ceiling corollary places that existential inside the
quantifier and uses the same witness.
[Strict rim placement and shifts](walls-pair-general-rim.md)

## The correction and the actual stabilizer

The preliminary common motion takes the marked pair to $m\pm v$ with
$0<2|v|\le r+2$. This entails $r-|v|\ge(r-2)/2>T$. Prescribed-slope
frame density at that smaller radius gives a dense set of midpoint
perturbations near the chosen $w$. If $t,t_0$ are attainable at the
same slope, their affine frames compose with an inverse to give
translation by $t_0-t$. Conjugating by the represented turn of slope
$\zeta$ gives translation by $\zeta(t_0-t)$. This establishes that
the motion is represented by unrestricted letters. Its specific
spelling there need not pass the disk tests at zero. Both endpoints
at zero have norm at most one, hence lie in the closed union at $T+1$.
The supercritical continuation theorem supplies an active spelling
at zero at that radius. Replaying it with the larger radius $r$
accommodates all sites in the closed ball of radius $r-(T+1)$.
[Common correction](../../TDCSG/Walls/PairGeneralFrame.lean) ·
[Supercritical continuation](../../TDCSG/Continuation/AttainmentExact.lean)

Take $t,t_0$ of norm below $1/2$ to make the correction short enough.
The second output then equals the fixed $b=Z+\zeta t_0$ and the first
equals $X+\zeta t_0+(1-\zeta)t$. This affine image of attainable
perturbations is dense in an open set because $1-\zeta\ne0$. A disk
permutation can jump across a rim, so injectivity alone gives only
infinitude after returning $b$ to $q$. The proof chooses one reference
word sending $q$ to $b$. Its inverse agrees with an isometry on a
subball of the open set. First outputs with second output $b$ are
dense in this subball, so the isometric image lies in the closure
of the orbit under the stabilizer of $q$. This also strengthens the
conclusion of the tenfold argument at forty.
[Interior of the stabilizer orbit closure](../../TDCSG/Walls/PairGeneralInfinite.lean) ·
[Isometric subball](../../TDCSG/Walls/FiniteErrorsGeometry.lean)

## Phase-free compression with infinite support

Fix a site $q$ and choose one element of its stabilizer for each finite
set of sites. The element moves every other input site of the finite
set that is in the allowed support outside the finite set. The
infinite-index coset argument gives this simultaneous choice. Matrix
entries on finite truncations equal the matrix entry of projection
onto $q$ once the set contains $q$. The truncation error tends to
zero uniformly in the chosen element by unitarity, for arbitrary
square-summable input columns. The full pairwise Knill–Laflamme
equations use relative errors, which again run through the group.
Their common scalar is a diagonal entry on one normalized logical
column. The limiting diagonal and off-diagonal entries force every
logical amplitude at $q$ to vanish for a code with at least two
columns. Repeating for every allowed site contradicts normalization.
The proof concerns one register with counting measure, closed disk
permutations and neither extra phases nor erasure. The sharp radius
near $T$ and approximate correction remain open.
[Permutation theorem](../../TDCSG/Walls/PermutationKL.lean) ·
[General disk application](../../TDCSG/Walls/PairGeneralInfinite.lean)

## Local line patches and the frontier refactor

`frontier_direction_of_shifts` assumes arbitrarily short nonzero shifts
that preserve membership in both directions on a single fixed open
ball. The shift equivalence passes to the closure and to the frontier
of that closure. Normalized shifts have a convergent subsequence on the
unit circle. Integer multiples of the shifts approach any prescribed
short step in the limiting direction. The proof works on a ball of
one third the original radius and checks the starting point for every
inverse step. One limiting direction works at all nearby frontier
points.

`HasLinePatch` requires the same nonzero direction and positive
length parameter at every point of the set in a neighbourhood.
`HasLinePatch.parallel` uses empty interior to forbid a transverse
segment, since the two directions would fill a neighbourhood.
`extend_local_line` needs a closed set with empty interior, a
preconnected parameter set containing zero, an initial local segment
and a line patch at the image of every parameter under consideration.
Closedness puts any limit of good parameters in the set. A nearby
good parameter supplies a segment parallel to the patch direction,
which then extends to a neighbourhood of the limit parameter.
The conclusion uses the real interior of the preimage, so it
includes two-sided segments at covered endpoints of a closed
parameter interval. The headers of `frontier_direction`,
`frontier_parallel` and `frontier_chord` match their original
statements. In particular `frontier_chord` assumes the strict
radius gap and refers to points in the open disk.
[Small shifts](../../TDCSG/Supercritical/FrontierDirection.lean) ·
[Connected extension](../../TDCSG/Supercritical/FrontierChords.lean)

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed 9,698 jobs with 20 existing unused-tactic warnings in the
order-eight and order-twelve files.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed all 4,654 orbit-engine checks. PILean checked 16 animations with
zero engine errors and zero label gaps below three pixels.

Fifteen fresh `import TDCSG`
examples passed, covering the constants at order seven, the fixed
split word, the common translation, closure interior at the two
radius bounds, both forms of the permutation equations, ambient
parameter neighbourhoods at a closed-interval endpoint and the three
original frontier statements. For instance the full pairwise equations
fail for any sequence of supported columns at seven and radius 47,700.

```lean
import TDCSG

open TDCSG TDCSG.Supercritical TDCSG.PermutationKL
open scoped InnerProductSpace lp

example {C : ℕ → SpinKL.Site} (hs : SpinKL.Supported (closedUnion 47700) C) :
    ¬ (Orthonormal ℂ C ∧ ∀ g h : GG 7 7 47700 47700, ∃ z : ℂ, ∀ i j,
        ⟪error g.val (C i), error h.val (C j)⟫_ℂ = z * ⟪C i, C j⟫_ℂ) := by
  have hn : Admissible 7 7 := by unfold Admissible; decide
  rw [← kl_iff_pairwise]
  exact not_kl_of_large_radius hn (PairFrame.uniform_radius hn) hs
```

All 31 public roots appeared in `#print axioms` and in the export with
the correct declaration kind. These include three definitions and
three equation lemmas generated by Lean, including an equation for
`upperBound` used by the uniform-radius proof. The only axioms were
`propext`, `Classical.choice` and `Quot.sound`. The 272,685,789-byte
leanexport 3.1.0 stream contained 29,729 theorems, 8,574 definitions,
848 inductive types, 947 constructors and 850 recursors. Lean 4.36.0
accepted the stream with `leanchecker --from-export` in the empty
default kernel. The seven source modules contain no placeholders,
`native_decide` or axiom declarations.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| `PairGeneralAngles` | 1 | 0 |
| `PairGeneralFrame` | 3 | 0 |
| `PairGeneralInfinite` | 11 | 0 |
| `PairGeneralRim` | 4 | 2 |
| `PairGeneralShift` | 3 | 0 |
| `FrontierDirection` | 2 | 0 |
| `FrontierChords` | 4 | 1 |

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and the following selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.PairGeneralAngles, `TDCSG.Walls.PairGeneralFrame,
    `TDCSG.Walls.PairGeneralInfinite, `TDCSG.Walls.PairGeneralRim,
    `TDCSG.Walls.PairGeneralShift, `TDCSG.Supercritical.FrontierDirection,
    `TDCSG.Supercritical.FrontierChords].contains m
```

The continuation argument supplies a common correction for two
boundary observations. Its use in the permutation equations carries
the geometric conclusion from finitely listed sites to arbitrary
supports. A next test is whether a common path after the split can
put both sites inside a smaller correction ball with verified slack
as $r$ approaches $T$.
