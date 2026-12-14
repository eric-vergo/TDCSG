# Referee report on signed saturation edges and dyadic returns

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The two record algebras pass independent review. The unsigned centering
identity gives exact doubling and recovery over rational formal series.
The signed transfer has radius one at every positive size, and its
prefix counts violate the unsigned doubling law at the first physical
period. Both APIs are available through `import TDCSG.Physics` and
`import TDCSG`. The exact quarter-cut examples build separately.

## Signed records and perturbations

At $M=N-2\ge1$ and $0<h\le1/(4096N^3)$, the written circle
intersection and contraction argument puts each allowed record in
disjoint winding bands, away from the real axis. There are two source
side choices for $i+j<M+1$ and two in the underlying coding at
equality. Keeping the upper choice at equality gives multiplicity one there. A marked record includes the closing edge and can repeat
a shorter orbit. Odd half-steps reverse the side comparison when
translated to the physical coordinates. The auxiliary centre
exchange describes those coordinates. [Tangent coding](physics-tangent-spectrum.md#an-exact-subsystem-at-finite-width) ·
[Selection and marked records](physics-radial-scan.md#which-disk-returns-are-counted)

The powered rotation is $Nx_h$ turns at a site in a band labelled
$i$, with $|Nx_h-i|\le1/4$. Its short reference takes
$Nx_h-i$ turns, and their lifted phases differ by
$(-1)^i$. The inverse rotation at the same radius reverses both
angles and gives the same relative sign. In a physical period the
comparison multiplies these signs over both blocks. Each sign counts
the source of one edge, including on the closing step. This comparison
uses prescribed rotation paths and blockwise short reference paths.
A spin-phase measurement needs coherent comparison with matching
endpoints and remaining phases. The winding record already suffices
to compute the product. [Signed selection](physics-signed-edge.md#from-records-to-signs) ·
[Relative spin comparison](physics-tangent-spectrum.md#what-the-shortest-turn-spin-lift-changes)

I checked the alternate sum of each row and its row overlap. With
$u_i=(-1)^i$, $Q=u\mathbf1^\top$, and
$\sigma=(-1)^{M+1}$, they give $B^2=-\sigma I-2Q$ and
$BQ=-Q$. The sums in `sum_pathSign` keep side choices as distinct
summands, and `cyclic_eq_trace` includes all marked lengths $2p$.
The powers have at most linear growth and $Bu=-u$, which gives
radius one over the complex numbers. At $M=1$, the single edge
gives a signed count of one at every physical period. At $M=3$,
the first physical period has signed count $-1$. At even size
the uncentered total is $M$, so the centered prefix is exactly
`prefix_excess`. At the first physical period its values at
$(M,B)=(2,1)$ and $(4,2)$ are $2$ and $0$, while the
unsigned doubling coefficient would predict $8$.
[SignedEdge](../../TDCSG/Physics/SignedEdge.lean)

For a uniform change $\eta$ on the saturation line, I checked the
triangular decomposition of $\sigma B_\eta^2$, the alternating
recurrence from its rank-one determinant and the generating function
of that recurrence. At bounded $M\eta$, the normalizing coordinate
$x=\lambda+1-\eta^2$ sends roots approaching zero to modulus one in
the squared spectrum. The limiting equation away from zero follows
from locally uniform convergence, and the determinant bound supplies
the lower bound one when $M\eta$ is bounded. At diverging
$L=M|\eta|$, the root equation in $u=2M\operatorname{arsinh}(2\eta/x)$
bounds $|x|$ above by $(4+o(1))L/\log L$.
The disk around $u=\log(4L)-\log\log(4L)+i\theta$ selects the
matching root by Rouché's theorem, with $\theta$ fixed by the sign of
$\sigma\eta$. Taking the square root gives the stated radius of the
transfer. These estimates allow the literal addition and deletion
endpoints $\eta=\pm1$.

For separated edge changes, I checked the resolvent against
$B^2=-\sigma I-2Q$ and $(I-zB)Q=(1+z)Q$. Separation makes each
identity entry in the reduced determinant vanish. Ordering the changed
edges gives the triangular recurrence for the two weight products
$P(t)$ and $P(-t)$. The determinant ratio for $z$ and $-z$
then gives the square-transfer ratio. I checked the change of variable
$q=\sigma t/(1-t)$ and recovery from the log coefficients through
degree $k$, including zero weights and repeated weights. The
signed observations retain the multiset of nonzero weights. A single
noncentral unsigned defect gives the stated trace changes at lengths
two and four and can be placed up to reversal. The signed and unsigned
perturbation results concern exact weighted finite records.
[Uniform and separated changes](physics-signed-edge.md#moving-the-boundary-weight-uniformly)

## Unsigned doubling and arithmetic calibration

The fine child block on a saturated edge is
`[[2, 1], [1, 0]]`. Sum and difference coordinates give the two
diagonal blocks $2A_M,0$ and the off-diagonal reversals $J,J$.
The weighted trace commutes with this change of coordinates when the
weight is copied. Adjacent diagonal differences for powers of $A_M$
agree at reflected pairs by transposition. Thus each centered
weighted diagonal cancels its reflection. The block inverse follows
by multiplying by $I-z\begin{psmallmatrix}2A_M&J\\J&0\end{psmallmatrix}$
and using $J^2=I$. Its two diagonal blocks give the factor $1-z^2$
after centering. This yields $G_{2M}(z)=G_M(R(z))$ with
$R(z)=2z/(1-z^2)$. Over $\mathbb Q$, $R$ has linear coefficient
two and its inverse is $z/(1+\sqrt{1+z^2})$ with the unit square-root
branch. The Lean inverse uses formal composition. It recovers the
series, which can vanish for nonzero symmetric centered weights. I
tested a three-bin weight $(1,2,-3)$ with first moment $4$, as well
as the nonzero quarter-cut examples. The general matrix change
requires two to be a unit. The formal series theorems use $\mathbb Q$.
[Matrix proofs](../../TDCSG/Physics/DyadicReturn.lean) ·
[Series proofs](../../TDCSG/Physics/DyadicReturnSeries.lean)

For a cut after $B$, I checked the marked radial threshold
$(B+1/2)/N$ and its agreement with $1/4$ at the quarter cut.
It has clearance on both sides of the winding bins. An exact
measurement counts both the selected starts below the cut and the
selected total, with every return tested against the coding. For
$p\ge2$, the normalized $p$-step cycles are Riemann sums for the
cyclic triangle with a marked-site weight. Saturation and the cut
boundary affect a collection of cells of vanishing normalized
volume. The continuum diagonal expansion is justified by absolute
uniform convergence using eigenvalues of size $O(1/n)$ and
bounded eigenfunctions. For $p=1$, direct counting gives the tent
function $\min(b,1-b)/2$, whose sine coefficients give the same
Dirichlet formula at that degree. The unit-interval normalization
multiplies Elkies's eigenvalues by $2/\pi$. [Finite and continuum calibration](physics-dyadic-return.md#from-one-finite-system-to-the-continuum) ·
[Elkies, §3](https://arxiv.org/pdf/math/0101168)

I checked the cosine eigenvectors of both triangle matrices, their
centered masses and the resolvent recurrence with its boundary value
at mode $M$. The finite saturated cut has even component
$(\cos((M-2B)u)-\cos(Mu))/(4\cos(Mu))$ and odd component
$\sin(2du)/(4\cos(Mu))$, where $u=2\arctan z$ and
$d=\min(B,M-B)$. The formal substitution gives the positive
same-parity coefficient formula. Repeating it along the dyadic
sequence with $z=\tan(t/(2M))$ at each size yields the one-size
coefficient recovery. Its calibration uses the fixed linear physical
normalization. For the two-size reconstruction I checked both the
linear coefficients $d$, $2B(M-B)$ and the normalized
Schröder recursion with denominators $k^n-k$, for $k=2,4$.
The odd and even calibration sectors act on separate measured
coefficients. Odd counts use the auxiliary centre exchange.
[Finite resolvent and scale map](physics-dyadic-return.md#finite-trigonometric-form)

At the quarter cut the sine numerator on the odd integers gives
$\chi_{-8}/\sqrt2$, and the odd spectral power multiplies it by
$\chi_4$ to give $\chi_8/\sqrt2$. Substitution gives the stated
values at 3 and 2, respectively. At a third cut the Euler factor
after removing even terms is $1+2^{-p-1}$ in the even sector.
The condition at $3^2$ reduces to $v(v-3)(v^2-1)=0$.
Every interior candidate works by the explicit character comparisons.
For arbitrary characters the $m$ odd-residue sine functions span
the antisymmetric subspace modulo $4m$ by Fourier orthogonality
and reflection of frequencies. The coefficients specify the character.
The readout uses the complex-power trace for $\Re s>1$,
and the continuation uses periodic Dirichlet theory. These steps and
the geometric coding remain written proofs. The result gives selected
values and the indicated Dirichlet functions from chosen readouts.
[Character calculations](physics-dyadic-return.md#which-dirichlet-values-does-a-cut-select) ·
[DLMF §25.15(i)](https://dlmf.nist.gov/25.15#i)

The signed prefix comparison gives a direct test for transporting
a cut measurement into the coefficient algebra of the continuation
track. A stability statement for errors in measured moments or winding
labels remains open. An immediate test is to compare exact signed and
unsigned first physical readings under a perturbation of one
saturation edge before using higher moments for recovery.

## Verification and replay

I built `TDCSG` and `TDCSG.Physics.DyadicReturnExamples` under
Lean 4.36.0 with `GIT_ALLOW_PROTOCOL=file` and `LEAN_NUM_THREADS=2`.
The aggregate build replayed eight existing unused-tactic warnings in
`CriticalRadius/Eight.lean` and twelve in `CriticalRadius/Twelve.lean`.
`lake test` passed 4,654 checks with zero failures. PILean checked 16
animations with zero engine errors and no labels closer than three
pixels. Ten fresh downstream examples passed through the public imports.

| Defining module | Theorem roots | Definition roots |
| --- | ---: | ---: |
| `SignedEdge` | 11 | 6 |
| `DyadicReturn` | 22 | 7 |
| `DyadicReturnSeries` | 7 | 3 |
| Total | 40 | 16 |

I checked each root with `#check` and `#print axioms`. Lean accepted
the combined export from an empty environment. It contained 10,221
distinct theorem records and 4,034 distinct definition records, with
all 56 roots present. Both the axiom audit and export gave only
`propext`, `Classical.choice` and `Quot.sound`. The examples module
adds anonymous checks.

Project tests exercise the orbit engine and figures. The
kernel audit uses Lean's own kernel and covers the selected public
declarations and their dependencies. Exact coding, coherent phase
measurement and analytic asymptotics were assessed as mathematical
arguments.

### Reproduce the audit

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and the following selector. Print axioms and request export for both
theorems and definitions.

```lean
  let selected (m : Name) := [
    `TDCSG.Physics.SignedEdge, `TDCSG.Physics.DyadicReturn,
    `TDCSG.Physics.DyadicReturnSeries].contains m
```

For the applications, save each block in a separate file under
`.lake` and pass it to `lake env lean` using the build environment.

<details>
<summary>Downstream checks</summary>

```lean
import TDCSG.Physics

open TDCSG.Physics SignedEdge

example : cyclic 1 1 = 2 := by
  rw [cyclic_eq, ite_eq_left (by decide : Even (1 + 1 : ℕ))]
  rfl

example : cyclic 2 1 = -1 := by
  rw [cyclic_eq, ite_eq_right (by decide : ¬Even (2 + 1 : ℕ))]
  rfl

example : (∑ i : Fin 3, ∑ r : RadialScan.SidePath 3 6 (i.castLE (by decide))
    (i.castLE (by decide)), pathSign r) - 3 = 6 := by
  have h := prefix_excess (n := 3) 3 3 (by decide) (by decide)
  norm_num [ite_eq_right (by decide : ¬Even (3 : ℕ))] at h
  exact h

example : (∑ i : Fin 1, ∑ r : RadialScan.SidePath 1 2 (i.castLE (by decide))
    (i.castLE (by decide)), pathSign r) - 1 = 2 := by
  have h := prefix_excess (n := 1) 1 1 (by decide) (by decide)
  norm_num [ite_eq_right (by decide : ¬Even (1 : ℕ))] at h
  exact h

example : (∑ i : Fin 2, ∑ r : RadialScan.SidePath 3 2 (i.castLE (by decide))
    (i.castLE (by decide)), pathSign r) - 2 = 0 := by
  have h := prefix_excess (n := 3) 1 2 (by decide) (by decide)
  norm_num [ite_eq_left (by decide : Even (2 : ℕ))] at h
  exact h
```

```lean
import TDCSG

open TDCSG.Physics.DyadicReturn PowerSeries

example : recordMoment (cutWeight 3 1 : Fin 4 → ℚ) 2 = 6 := by
  rw [recordMoment_eq_sum]
  norm_num [cutWeight, TDCSG.Physics.RadialScan.edge, pow_succ, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

example : recordMoment (cutWeight 7 2 : Fin 8 → ℚ) 1 = 2 := by
  rw [recordMoment_eq_sum, pow_one]
  norm_num [cutWeight, TDCSG.Physics.RadialScan.edge, Fin.sum_univ_succ]

example : (recordSeries (cutWeight 7 2)).subst halvingSubst = recordSeries (cutWeight 3 1) := by
  simpa only [doubleWeight_cutWeight] using
    recordSeries_recover (cutWeight 3 1) (sum_cutWeight (by decide : 1 ≤ 3 + 1))

private def nonuniform (i : Fin 3) : ℚ := if i = 0 then 1 else if i = 1 then 2 else -3

example : (recordSeries (doubleWeight nonuniform)).subst halvingSubst = recordSeries nonuniform :=
  recordSeries_recover _ (by norm_num [nonuniform, Fin.sum_univ_succ])

example : recordMoment nonuniform 1 = 4 := by
  rw [recordMoment_eq_sum, pow_one]
  norm_num [nonuniform, TDCSG.Physics.RadialScan.edge, Fin.sum_univ_succ]
```

</details>
