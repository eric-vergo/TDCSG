# Independent review of triangle memory and arithmetic clocks

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [triangle memory](physics-triangle-memory.md) can attain its full
logical dimension while distinguishing the three position shifts.
The [clock classification](holonomy-clock-classification.md) holds
at every size. At six bins the completely multiplicative clock and
the reciprocal clock have different midpoint weights. I found no gap
in either result. The sharp pair budgets, factorial maximum and
interpretation as a quantum recovery channel have written proofs.
The finite sine test is formal. Its interpretation by Fourier
reciprocity is written and the zero-count converse is external.

## The actual triangle action

I used the separation-one chart with centers $0,1$. From the usual
centers $-1,1$ the map is $z\mapsto(z+1)/2$. Both chosen smooth
twists have positive orientation. The sites are $1$ and the two
other cube roots of unity. The squared radii at the left center are
all one, and those at the right center are $0,3,3$. Thus the left
twist adds one modulo three with phase $u=e^{\pi i/3}$. The right
twist has zero turn on the outer pair. At the fixed center its
half-angle in revolutions is $(2495+1602\sqrt3)/26364$ by
[center_turn](../../TDCSG/Smoothing/SquareLift.lean). Its exponential
$q$ has infinite order. Starting at site two with amplitude $v$,
left then right gives $(1,quv)$ in complex coordinates. Right then
left gives $(1,uv)$. Fresh Lean examples checked both orders.
Dropping the center phase would destroy the interpolation.

Indexing occupations by the turn needed to reach site zero gives
$n_i(R_s x)=n_{i+s}(x)$. Matching the outputs of words $a,b$ forces
the first input to be $R_s x$ for the second input $x$, with
$s=\operatorname{shift}(b)-\operatorname{shift}(a)$. The first
coefficient is therefore conjugated **after** this change of input.
I checked this in [overlap](../../TDCSG/Physics/TriangleMemoryKL.lean).
A common additive change to the three mark counts contributes only
a scalar. Constant strings distinguish all other exponent classes
for $k>0$. Reading all projective errors would require infinitely
many orthogonal outputs in finite dimension.

The costs of visiting all sites and ending at shifts $0,1,2$ are
$3,4,2$. The product of $k$ factors in [the span proof](../../TDCSG/Physics/TriangleMemorySpan.lean)
is nonzero exactly where each count is at least its target. Equality
of total counts then forces all three equalities. Splitting the
factors across two words needs at most five turns in total, and
the inverse shift on the first set of factors cancels the input
change. This proves the sufficient cap $2L\ge k+5$. The shorter
written forward bound follows from the parallel-line count in the
guide. The line with index $t=2j$ loses $j$ units of mark budget
and the line $t=2j+1$ loses $j+1$. The inequality on their lengths
holds at $t=0,1$ and gains at least as much as required every two
lines. Neither forward bound is a claim of minimality.

## Capacity and sharp pair tests

Every occupied sector has a positive scalar Gram matrix, even if the
code uses several sectors. For balanced counts the first slot gives
a unique representative of each cyclic triple. The Fourier weights
on the two sides are $r^t$ and $r^{-t}$ for $r^3=1$. This factors the
weighted Gram matrix through one coordinate per orbit. The three
weighted matrices sum to three times the positive diagonal block.
At least one has full logical rank. These are the hypotheses of
[Blocks.rank_balanced](../../TDCSG/Physics/TriangleMemoryRank.lean).
For other counts no nonidentity shift preserves the counts. In both
cases [decode](../../TDCSG/Physics/TriangleMemory.lean) inverts the
shifted basis injection. The phase is common to all selected strings.
The general recovery argument in the guide uses equality of Gram
matrices on finite-dimensional spans. The formal `Reads` conclusion
requires orthonormal columns, the scalar tests and orthogonality
across distinct shifts.

Transferring one unit from $a$ to $b$ multiplies the multinomial by
$a/(b+1)$. At $k=3d$ the last unequal triple before equality is a
permutation of $(d-1,d,d+1)$, with ratio $d/(d+1)$ to the balanced
multinomial. This exceeds $1/3$ even at $d=1$. I compared the formula
against every triple through $k=150$. The first nine values agree
with the direct string counts in [the script](../../scripts/physics/TriangleMemory.lean).
A downstream client constructed a readable two-slot qubit with basis
strings $02$ and $20$.

I checked the sharp budget argument separately. At cap $L\ge4$ put
$d=L-2$. The difference of two mark simplices lies in the stated
hexagon. Normalizing the least exponent to zero and subtracting the
median clipped to the allowed positive and negative costs gives
the converse. For relative shift one, the first word's marks move
from $i$ to $i+1$. The guide's three placements use respectively
$2,1,0$ turns on the first side. In the last case the negative marks
after removing one mark from coordinate zero cost at most $d-1$,
so the three-turn route is available even at $d=2$.

At degree $4d-1$ the worst slack for a side of length $2d$ is
one half, enough for the half-integral center. At degree $4d$ with
two odd sides and one full even side, opposite half-unit offsets
cost $3/2$ on each odd side. This fails only for the permutations of
$(2d,2d-1,1)$. Pairing these by the singleton coordinate and removing
the already determined $(2d-1,2d-1,2)$ leaves at most three free
coefficients. The corner elimination proceeds in order of increasing
largest count. The cyclic vanishing polynomials give three independent
relations. I checked all five extra samples with their indicated turn
counts, undoing the translation by $+\mathbf e_2$ for shift one.
They remove two diagonal relations and all three shifted relations.
For the remaining diagonal relation the coefficients of $Y^{4d}$
and $Z^{4d}$ are nonzero. A nonscalar image modulo scalar matrices
would force two nonzero encoding rows linked by a rank-one shifted
compression, impossible for a scalar matrix of dimension at least two.

For a separate calculation I propagated all three site images and
their integer exponents in execution order. For each input of the
second word I looked up the unique matching output of the first and
subtracted that exponent. I dehomogenized by subtracting the third
coordinate. For each shift and degree $k$, I reduced the resulting
evaluation matrix with entries $2^{ia+jb}$ modulo $1{,}000{,}003$,
using all $a,b\ge0$ with $a+b\le k$. Here $(i,j)$ is a sample.
These are finite controls at a different phase. The complex proof
uses the infinite order of the physical phase.

| Cap | Last full degree tested | Next degree | Missing dimensions at the next degree for shifts $0,1,2$ |
|---:|---:|---:|:---|
| 0 | — | 1 | 2, 3, 3 |
| 1 | — | 1 | 1, 1, 1 |
| 2 | 2 | 3 | 2, 2, 2 |
| 3 | 4 | 5 | 1, 0, 0 |
| 4 | 7 | 8 | 1, 0, 0 |
| 5 | 11 | 12 | 1, 0, 0 |
| 6 | 15 | 16 | 1, 0, 0 |

The two small-cap line counts agree with the guide. At cap one and
one slot the marked site must have zero encoding row for logical
dimension at least two. On the remaining plane the one-step shift
has rank one. At cap zero any two distinct occupation sectors suffice
for a counterexample. For caps one through nine I also expanded the
first failing two-column witnesses as formal Laurent polynomials
in $q$, keeping integer coefficients indexed by occupation and
exponent. Opposite powers in each coefficient match. Substituting
every diagonal sample gave zero coefficient by coefficient. I chose
strings in distinct cyclic orbits by trying slot rotations of the
sorted string and rejecting duplicate strings after subtracting the
first letter. At cap nine this used 56 occupations in 29 slots.

In general each nonmonochromatic occupation has at least $k$
strings, and at most three occupations share a cyclic class.
At cap two there can be a single monochromatic term. The two-slot
case at cap one only needs two distinct orbits. The positive and
negative coefficients have equal total absolute mass and disjoint
supports, and some coefficient stays nonzero. Normalized square
roots give orthonormal columns. Every nonidentity shift misses the
selected strings, while an unrestricted occupation test separates
the columns. These examples distinguish sets of correctable codes.
They need not increase the maximum dimension.

## Arithmetic witnesses and the sine test

I checked the [unit obstruction](../../TDCSG/Continuation/ClockClassificationSize.lean)
with $q=2m$ and period $4m$. Coprime multiplication first needs the
Chinese remainder lift. The factors of the obstruction themselves
can share primes. For $x=m-k$ and $y\equiv3\bmod4$ the remainder
is $3m-ky$, strictly above $2m$ when $0<ky<m$. With even $m=2h$
the choices $h-1,h+2,h+1,h-4$ in residue order are odd, positive,
coprime to $h$ and below $2h$. For odd $m$ use $k=2$. Three works
when coprime. For $m=3h$ the two candidates differ by four or
eight, so they cannot both be multiples of three. The bounds
$h\ge5$ or $h\ge11$ give $2y<m$ in the respective branches.
The products $9,25,55$ handle $m=4,9,21$. I verified the construction
through $m=100{,}000$, checking closure directly at the five permitted
sizes. An independent full sign-table test through $q=1{,}000$
retained $2,4,6,10,12$.

For odd $q\ge5$ the square of the unit $q-2$ is $q+4$ modulo
$2q$, giving a contradiction even if $c(4)=0$. At $q=3$ the row
$(0,1,1,0,-1,-1)$ fails multiplication only on pairs from $\{2,4\}$
modulo six. Every such pair has a common factor two. Thus this is
a real exception for coprime multiplication, outside the even grid.
For the four primitive rows, units congruent to one at the maximal
proper divisor moduli and having sign minus one can be taken as
$3$ at period four, $5$ at eight, $11,13$ at twenty and $13,17$
at twenty-four. The six-bin complete row descends on units to
modulus four.

At $q=10,12$ the two nonunit equations after reflection are
$c(5)=\sqrt5\,c(5)$ and $\sqrt2\,c(3)=\sqrt6\,c(3)$ respectively.
The sums of the two paired sines in [the converse](../../TDCSG/Continuation/ClockClassificationSine.lean)
are $\sqrt5/2$ and $\sqrt6/2$ before doubling. At $q=6$ the
middle coefficient $h$ satisfies $1+h=\sqrt3$ and
$2-h=\sqrt3\,h$. The folded midpoint mass relative to the first cut
is $h/2$, since the two reflected copies coincide. At $q=2$ the
ordinary kernel has the corresponding division by two.
A fresh client of `TDCSG` checked the point mass at $1/2$ for
arbitrary positive scale and spacing. It passes the two-bin test.
At six bins it passes support but fails the arithmetic test because
the first coefficient is zero. The [exact test](../../TDCSG/Continuation/ClockClassificationData.lean)
uses the known mass and at most $q/2$ positive readings. This
conclusion follows from the length of the decoding recurrence.
Weighted reciprocity at the specified scale additionally uses the
[written Fourier proof](holonomy-reciprocal-grid.md).

## Phase rank, continuation and zeros

The [phase matrix](../../TDCSG/Physics/PhaseSectorRank.lean) has
unit rows and **all** residue columns, including zero. Normalization
at one turns rank one into $c(un)=c(u)c(n)$. Restricting $n$ to units
suffices in the forward implication by the classification. The
reverse direction uses the lifted coprime identity for general $n$.
For the full table both arguments are unrestricted. Exact arithmetic
in $\mathbb Z[\sqrt3]$ gives precisely the failed pairs from
$\{3,9\}^2$ modulo twelve for the reciprocal six-bin row.
A client checked phase rank one and full-table rank different from
one, and obtained the [one-character product](../../TDCSG/Continuation/ClockClassificationPhase.lean)
with arbitrary positive modulus and finite positive integer support.
The product assertion is on $\Re s>1$. Uniqueness there is supplied
by [PhaseSectorSeries](../../TDCSG/Physics/PhaseSectorSeries.lean).

Writing $a=R_2$, the correction to $a(n)$ on multiples of three is
$\sqrt3\,a(n/3)$, since $a(3)=-1$. Absolute convergence first gives
the factor $1+\sqrt3\,3^{-s}$. Both half-period reversals give zero
mean, and the [analytic identity](../../TDCSG/Continuation/ClockClassificationSeries.lean)
therefore includes one. The correction vanishes exactly when
$3^s=-\sqrt3$, giving $1/2+(2j+1)\pi i/\log3$. This proves zeros
of the product there without assigning multiplicities or excluding
common zeros. The [separate comparison](../../TDCSG/Continuation/ClockClassificationComparison.lean)
uses Mathlib nonvanishing for nonprincipal characters on $\Re s\ge1$.
A client checked the six-bin value at one is nonzero.

I checked the scope of [Saias and Weingartner, Theorems 1(ii) and 2](https://arxiv.org/pdf/0807.0783#page=2).
Failure of the one-character product forces at least two distinct
primitive components with nonzero polynomial coefficients. A fixed
strip just to the right of one then contains zeros. This implication
remains external. No assumption on critical-strip character zeros
or spectral realization is used in the finite test.

## Build and replay

Lean 4.36.0 built `TDCSG`, all 23 example modules and the separate
comparison in 10,968 jobs. The build repeated eight existing unused
tactic warnings in `CriticalRadius/Eight.lean` and twelve in
`CriticalRadius/Twelve.lean`. All 14 individual Lean files checked.
The triangle script passed caps 2–9 and register sizes 1–9. The
clock classification and reciprocal grid scripts passed. The test
driver passed 4,654 orbit checks and 16 animations with zero engine
errors and zero label gaps under three pixels. Those tests concern
the engine and figures. The independent clients exercised the new
results through the topic imports, aggregate and comparison.

```sh
export GIT_ALLOW_PROTOCOL=file
caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG \
  TDCSG.Continuation.ClockClassificationComparison \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s|/|.|g')
caffeinate -i env LEAN_NUM_THREADS=2 lake test
caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/TriangleMemory.lean
caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/ClockClassification.lean
caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/ReciprocalGrid.lean
```

| Defining modules | Theorems | Definitions | Inductives | Constructors | Recursors |
|---|---:|---:|---:|---:|---:|
| Five `TriangleMemory` modules | 68 | 37 | 0 | 0 | 0 |
| Eight core `ClockClassification` modules | 64 | 13 | 1 | 1 | 1 |
| `ClockClassificationComparison` | 5 | 0 | 0 | 0 | 0 |

The public topic pair and `TDCSG` yielded the same 185 roots.
Adding only the comparison import gave 190. All passed `#check` and
`#print axioms`, including the two generated match helpers for
`amp` and `shift` which warn about unstable names. The default
kernel accepted the 428,977,022-byte export from an empty environment.
I matched each name and kind in the export, including 47,072 distinct
theorems and 11,374 definitions in the dependency closure. Both
printed and exported axiom sets were exactly `propext`,
`Classical.choice` and `Quot.sound`.

Use the [export recipe](referee-report-physics-kernel.md#reproducing-the-replay)
and [kind decoder](referee-report-walls-star.md#reproducing-the-replay)
with both `TDCSG` and `TDCSG.Continuation.ClockClassificationComparison`
in the inventory and axiom imports and before `--` in `leanexport`.
Select the defining modules as follows.

```lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Physics.TriangleMemory" ||
    m.toString.startsWith "TDCSG.Continuation.ClockClassification"
```

<details>
<summary>Downstream controls for order, capacity and the midpoint</summary>

Save each block under `.lake` and run `lake env lean` on that file.

```lean
import TDCSG.Physics
open TDCSG.Physics.TriangleMemory

example (v : ℂ) : [false, true].foldl step (point 2, v) = (point 0, z * (u * v)) := by
  simp only [List.foldl_cons, step_left, step_right, show (2 : Site) + 1 = 0 by rfl,
    ite_true, List.foldl_nil]

example (v : ℂ) : [true, false].foldl step (point 2, v) = (point 0, u * v) := by
  simp only [List.foldl_cons, step_left, step_right, show (2 : Site) + 1 = 0 by rfl,
    ite_eq_right (by decide : (2 : Site) ≠ 0), one_mul, List.foldl_nil]

example (x : Config 5) : mask (occ x) ∈ samples 5 1 9 :=
  mask_mem (by decide) x

example {J : Columns 5 10} (h : KL J (fun w ↦ w.length ≤ 5)) : Blocks J :=
  blocks_of_short (by decide) h

example {J : Columns 3 3} (h : KL J (fun _ ↦ True))
    (x : Config 3) (hx : Balanced (occ x)) (i : Fin 3) (hi : J i x ≠ 0) :
    9 ≤ Fintype.card (Sector 3 (occ x)) := by
  have hJ := kl_iff.mp h
  have hr := hJ.rank_balanced x hx (hJ.occupied x i hi)
  rw [card_balanced hx]
  omega

example : ∃ J : Columns 2 2, Reads J := by
  apply readout_iff.mpr
  refine ⟨![1,1,0], ?_⟩
  let e : Fin 2 ↪ Pool 2 ![1,1,0] := {
    toFun := fun i ↦ ⟨if i = 0 then ![0,2] else ![2,0], by
      fin_cases i <;> decide⟩
    inj' := by
      intro i j h
      have h₀ := congrArg (fun x : Pool 2 ![1,1,0] ↦ x.val 0) h
      fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  }
  simpa using Fintype.card_le_of_embedding e
```

```lean
import TDCSG
open TDCSG.Continuation.ReciprocalGrid MeasureTheory

example (L h : ℝ) (hL : 0 < L) (hh : 0 < h) :
    let d := data (Measure.dirac (1 / 2)) L h
    decode d (nodes 1 L h) 0 = 0 ∧ Matches 1 (inferred d 1 L h) := by
  dsimp only
  have hg : ∀ᵐ t ∂(Measure.dirac (1 / 2 : ℝ)), OnGrid 1 t := by
    rw [ae_dirac_eq, Filter.eventually_pure]
    exact ⟨0, by decide, by norm_num⟩
  refine ⟨(test_iff hL hh (by simp; norm_num) 1).mpr hg, .inl (.inl rfl), ?_⟩
  intro i hi
  have hi' : i = 0 := by omega
  subst i
  have he : inferred (data (Measure.dirac (1 / 2)) L h) 1 L h 0 =
      coeff (Measure.dirac (1 / 2)) 1 0 := by
    rw [inferred, recover_eq hL hh hg, coeff]
  obtain ⟨j,hj,hpos⟩ := coeff_occupied hg
  rw [show j = 0 by omega] at hpos
  rw [he, div_self hpos.ne']
  norm_num [row]

example (L h : ℝ) (hL : 0 < L) (hh : 0 < h) :
    let d := data (Measure.dirac (1 / 2)) L h
    decode d (nodes 3 L h) 0 = 0 ∧ ¬Matches 3 (inferred d 3 L h) := by
  dsimp only
  have hg : ∀ᵐ t ∂(Measure.dirac (1 / 2 : ℝ)), OnGrid 3 t := by
    rw [ae_dirac_eq, Filter.eventually_pure]
    exact ⟨1, by decide, by norm_num⟩
  have hd := (test_iff hL hh (by simp; norm_num) 3).mpr hg
  refine ⟨hd, fun hm ↦ ?_⟩
  have ht := ((finite_arithmetic_test hL hh (by simp; norm_num) 3).mp ⟨hd, hm⟩).2.1
  have hzero : coeff (Measure.dirac (1 / 2)) 3 0 = 0 := by
    norm_num [coeff, copies, cut, Measure.real, Measure.dirac_apply']
  have hn (i : ℕ) (_ : i < 3) : 0 ≤ coeff (Measure.dirac (1 / 2)) 3 i := by
    unfold coeff copies
    split <;> positivity
  exact (ht.first_pos hn (coeff_occupied hg)).ne' hzero
```

</details>

## Next tests

The smooth orbit supplies a phase selector for collective quantum
errors. The arithmetic examples show what changes when one adds
singular rows to unit measurements. In both settings the missing
matrix directions matter through the constraints on allowable inputs.
For the triangle, compare the largest code dimensions at caps three
and four for eight slots. For the clocks, bound how much raw error
can hide the six-bin midpoint when scale and spacing are fixed.
Exact interpolation alone supplies no such bound.
