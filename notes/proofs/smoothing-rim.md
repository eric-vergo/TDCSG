# Two-sided coding of the logistic rim

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For positive rotation and $0<h\le1/100$, the entire two-sided layer
$|x_j|\le3$ is conjugate to the edge shift with matrix
$\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$.
In the smaller [strip survivor](smoothing-horseshoe.md), each
periodic four-symbol itinerary has exactly one periodic lift above
the real axis and one below. The number of points fixed by the
$m$th full word there is $2\cdot4^m$ for every $m>0$.

## Physical coordinates and labels

Use centres zero and one, common radius one and common order $n>0$.
By [word_eq_cycle](../../TDCSG/Smoothing/Horseshoe.lean), the $4n$
letters give $T^2$ where $T(z)=1-e^{2\pi i F(x)}z$,
$x=(|z|^2-1)/h$ and $F(x)=2/(1+e^x)$.
For $z_{j+1}=T(z_j)$ the second squared radius is $1+hx_{j-1}$.
Use the base angle in **turns**

$$
A(x,y)=\frac{1}{2\pi}\arccos\frac{1+h(x-y)}{2\sqrt{1+hx}}.
$$

The sign $s_j$ of the imaginary part determines the side of the
real axis. [Geometry](../../TDCSG/Smoothing/RimGeometry.lean)
recovers $z_j=\sqrt{1+hx_j}\exp(2\pi i s_j A(x_j,x_{j-1}))$.
Reflection interchanges the radii and reverses the sign. Thus the
physical step is equivalent to an integer winding $m_j$ satisfying

$$
F(x_j)=m_j-s_j A(x_j,x_{j-1})-s_{j+1}A(x_j,x_{j+1}).
$$

On the cube, $1/8<A<5/24$ and $1/12<F<23/12$.
These inequalities force the following complete table. Low and high
refer to $[1/4,3/4]$ and $[5/4,7/4]$ respectively.

| Signs | Low | High | Outside both |
|---|---:|---:|---:|
| $++$ | 1 | 2 | — |
| $--$ | 0 | 1 | — |
| $+-$ or $-+$ | — | — | 1 |

## Why every path works

[Bounds](../../TDCSG/Smoothing/RimBounds.lean) compares two vectors at
sup distance $D$. Radii differ by at most $D/196$. Subtracting the
cosine identities after clearing denominators gives a cosine difference
at most $D/72$. On $[0,3/5]$ the inverse cosine derivative has magnitude
at most $3/2$, so the angle difference in turns is at most $D/288$.

For every allowed edge the right side lies in $[1/4,7/4]$ and changes
by at most $D/144$. Applying $\log(2-t)-\log t$ maps this interval
into $[-3,3]$ with Lipschitz constant at most eight. The simultaneous
[update](../../TDCSG/Smoothing/RimContraction.lean) contracts by
$1/18$ on the complete space of bounded maps from discrete $\mathbb Z$
to the closed interval. [Orbit reconstruction](../../TDCSG/Smoothing/RimOrbits.lean)
therefore gives one physical trajectory per path and conversely.

[Conjugacy](../../TDCSG/Smoothing/RimTopology.lean) uses the product
topology on trajectories. The orbit equations and box inequalities
cut out a closed subset of a compact product of patches. Each sign
is continuous there because the imaginary part stays away from zero.
The winding equation gives a continuous real value in the embedded
integers. Coding and evaluation at zero are both continuous bijections
onto Hausdorff spaces, hence homeomorphisms. Injectivity of the twist
determines the past. Translation of the trajectory shifts its labels.

## Periodic tests and limits

[Strip readings](../../TDCSG/Smoothing/RimStrips.lean) exclude sign
changes. The sign at zero therefore determines every winding for a
given bi-infinite strip itinerary. [Periodic lifts](../../TDCSG/Smoothing/RimPeriodic.lean)
extend each periodic sequence of paired readings across time zero.
Uniqueness forces the lift to return. Conversely, a periodic point
in the original forward survivor extends to a two-sided orbit by
repetition, and the strips force the radial box. The count includes
shorter periods dividing $m$. It counts starting sites.

The full-layer count $9^m+1$ remains a [written argument](referee-report-cycle-plates.md#finite-cycles-by-contraction-a-written-proof).
For a Lean test, count paths ending at the initial or opposite sign
by $(a_0,b_0)=(1,0)$ and $(a_{k+1},b_{k+1})=(2a_k+b_k,a_k+2b_k)$.
Then $2a_{2m}=9^m+1$. Exact entropy, the shape of nonperiodic
forward fibres and the opposite rotation sign are outside these
Lean results. No full-plane entropy bound follows.

## Reproduction

Run `lake build TDCSG` and check the following with `lake env lean`.
[Independent review](referee-report-rim-depth.md)

```lean
import TDCSG

open TDCSG.Smoothing.Horseshoe TDCSG.Smoothing.Horseshoe.Rim

example : Nat.card {a : ℂ // a ∈ survivor 1 (turns (1/100)) ∧
    (word 1 5 (1/100))^[4] a = a} = 512 :=
  card_strip_fixed (by norm_num) le_rfl (by decide) (by decide : 0 < 4)

example : ∃! a, a ∈ survivor 1 (turns (1/100)) ∧ 0 < (-1 : ℝ) * a.im ∧
    code 1 (turns (1/100)) a = (fun _ ↦ (true, false)) ∧
    ∃ k : ℕ, 0 < k ∧ (word 1 1 (1/100))^[k] a = a :=
  unique_periodic_seed (by norm_num) le_rfl (by decide) (by decide : 0 < 1)
    (by norm_num) (fun _ ↦ rfl)

example : ∃! z, Orbit (1/100) z ∧
    Reads (1/100) (fun j ↦ (if j % 2 = 0 then 1 else -1, 1)) z := by
  apply unique_orbit (by norm_num) le_rfl
  intro j
  by_cases e : j % 2 = 0
  · have f : (j + 1) % 2 ≠ 0 := by omega
    norm_num [Edge, e, f]
  · have f : (j + 1) % 2 = 0 := by omega
    norm_num [Edge, e, f]

#print axioms update_close
#print axioms unique_radii
#print axioms step_vertex_iff
#print axioms unique_orbit
#print axioms unique_path
#print axioms compact_layer
#print axioms conjugacy
#print axioms band_iff
#print axioms reads_stripPath_iff
#print axioms unique_strip_orbit
#print axioms orbit_periodic
#print axioms strip_survivor
#print axioms unique_periodic_lift
#print axioms unique_periodic_seed
#print axioms card_strip_fixed
```
