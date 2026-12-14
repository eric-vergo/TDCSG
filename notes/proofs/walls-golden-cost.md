# The cost of approaching a quarter

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For order five, write $m_r(\varepsilon)$ for the shortest length of a
word taking zero to within **strictly less** than $\varepsilon$ of $1/4$.
Count every letter, including inverses and turns that fix the point.
Both disks include their rims. Put $\varphi=(1+\sqrt5)/2$.

The [shortest-word theorem](../../TDCSG/Walls/GoldenCost.lean) gives
$$
 \boxed{\quad \frac{1}{36\varepsilon}\le m_r(\varepsilon)
          \le \frac{44\sqrt5}{\varepsilon} \quad}
 \qquad
 0<\varepsilon\le\frac14,\quad r\ge\sqrt{24-11\varphi}.
$$
The certified radius is below $5/2$, hence below the necklace radius
$2\sqrt{4-\sqrt5}$. Both endpoint equalities are included. At tolerance
$1/4$ the empty word reaches the boundary of the target ball. This
explains the strict distance test. The bounds determine the order of
growth. The optimal constants and the lowest sufficient radius remain open.

## The wave obstruction

The [five waves](walls-golden-modes.md) give a first lower bound for
every radius, even with a closed target ball. Set $\psi=1-\varphi$ and
write $b_n$ for the Fibonacci numbers. If $4\pi\varphi\varepsilon\le1$,
choose the last $n=3k+1$ with $4\pi\varphi^n\varepsilon\le1$.
Then $b_n$ is odd since $b_{j+3}=b_j+2b_{j+1}$.

At zero all five terms equal one. At $1/4$ the real-axis term is
$e^{\pi i b_n}=-1$. Within $\varepsilon$ of that point it changes
by at most $4\pi b_n\varepsilon\le1$, so its real part is nonpositive.
The other four terms each have real part at most one. Thus the sum has
changed by at least one.

Each letter changes the sum by at most $20\pi|\psi|^n$. For an inverse,
apply the forward bound at the preimage. For an idle letter the change
vanishes. [Telescoping](../../TDCSG/Walls/GoldenCostLower.lean) over
$L$ letters gives $1\le20\pi L\varphi^{-n}$. The next candidate scale
fails, so $1<4\pi\varphi^{n+3}\varepsilon$. Together these give
$\varepsilon L\ge1/(80\pi^2\varphi^3)$.

## The odd algebraic norm

An [independent estimate](../../TDCSG/Walls/GoldenCostNorm.lean)
applies to every signed word, at any radius, with no tolerance assumption.
Let $z$ be its endpoint from zero. Delete inactive letters along this
one trajectory. The [affine bound](../../TDCSG/Walls/StarLowerAffine.lean)
writes $z=\sum_{j=0}^4 a_j\zeta^j$ for integers $a_j$ with
$|z^\star|\le |1-\zeta^2|L\le2L$, where
$\zeta=e^{2\pi i/5}$ and $z^\star=\sum_j a_j\zeta^{2j}$.

For $A=2a_0-a_1-a_4$ and $B=a_1+a_4-a_2-a_3$, the two real coordinates
satisfy $2\Re z=A+B\varphi$ and $2\Re z^\star=A+B\psi$.
The product
$$
 (4\Re z-1)(4\Re z^\star-1)
   =(2A-1)^2+2B(2A-1)-4B^2
$$
is an odd integer, so its absolute value is at least one. Hence
$$
 1\le 4|z-1/4|(8L+1).
$$
There is no exact hit. The empty word attains equality in this estimate.
For $|z-1/4|<\varepsilon\le1/4$ we have $L\ge1$, so $8L+1\le9L$,
giving the stated lower bound.

## Four words suffice for the real interval

Put $a=3\varphi-4$, $t=(5-\sqrt5)/\varphi^2$ and $t_n=t\varphi^{-n}$.
The identity $t_0+t_1=2a$ fits the first two steps exactly into
$I=[-a,a]$. For any $x,y\in I$, the upper bound holds for approaching
$y$ from $x$ with a **single word valid for every certified radius**.

Read the following words left to right. The letters `a` and `b` are
clockwise turns about $-1$ and $1$ respectively. Capitals denote inverses.

| Displacement | Word | Letters |
| --- | --- | ---: |
| $t_0=14-8\varphi$ | `ABABBABAABABBABAABAB` | 20 |
| $t_1=14\varphi-22$ | `BABBABabaBABAbabABAABA` | 22 |

Swapping the two disks, preserving case, gives the negative steps.
The [exact certificates](../../TDCSG/Walls/GoldenCostSeed.lean)
check the starts $-a$ and $a-t_i$ for each positive step, and
$-a+t_i$ and $a$ for each negative step. At every letter the squared
distance to the tested centre is at most $24-11\varphi$ at both
endpoints. The [cyclotomic checker](../../TDCSG/CriticalRadius/Five/Cyclotomic.lean)
uses integer coordinates and exact comparisons. Convexity keeps the
whole intervening segment active and the resulting map is a translation.
The [seed guide](walls-golden-seed.md) identifies a turn where the
radius bound is attained and gives the associated circle rotation.

For $t_{n+2}=t_n-t_{n+1}$ start at $x$ and consider the intermediate
points $x+t_n$ and $x-t_{n+1}$. If the first lies above $a$, the second
lies in $I$ since $t_n+t_{n+1}\le2a$. Otherwise the first lies in $I$.
Take the corresponding order of the two moves, provided the desired
endpoint lies in $I$. Reverse the path for a negative step. Induction
using $\varphi^{n+2}=\varphi^{n+1}+\varphi^n$ bounds the cost of
either sign at scale $n$ by $22\varphi^n$.

The [greedy construction](../../TDCSG/Walls/GoldenCostUpper.lean)
uses at most one step per scale. Start with error at most $2a\le2t_0$.
At scale $j$, move by $t_j$ toward the target if the error exceeds
$t_j$. This keeps the new point between the current point and the target.
The error falls to at most $t_j<2t_{j+1}$. Stop at the first $N$ with
$t_N<\varepsilon$. Since $\varepsilon\le1/4\le t_0$, we have $N\ge1$
and $\varepsilon\le t_{N-1}$. The total cost is at most
$22\varphi^{N+2}$, so $\varepsilon L\le22t\varphi^3=44\sqrt5$.

## Reproduction

Build `TDCSG.Walls.GoldenCost` with Lake. The following checks use the
public import. The expected axioms are `propext`, `Classical.choice` and
`Quot.sound`.

```lean
import TDCSG.Walls.GoldenCost

open TDCSG TDCSG.Five TDCSG.Supercritical
open scoped goldenRatio Real

#print axioms goldenCost_lower
#print axioms goldenCost_norm
#print axioms goldenCost_seed_exact
#print axioms goldenCost_interval
#print axioms goldenCost_bounds
#print axioms goldenCost_necklace

example (r : ℝ) : 0 ∉ quarterLengths r (1 / 4) := by
  rintro ⟨w, hw, he⟩
  rw [List.length_eq_zero_iff.mp hw] at he
  norm_num [applyWord, dist_eq_norm] at he

example (r : ℝ) (w : List Letter) : applyWord 5 r w 0 ≠ 1 / 4 := by
  intro he
  have h := goldenCost_norm r w
  rw [he, dist_self] at h
  norm_num at h

example : ∃ m : ℕ, IsLeast (quarterLengths (necklaceRadius 5) (1 / 4)) m ∧
    (1 / 36 : ℝ) ≤ (1 / 4 : ℝ) * m ∧ 1 / 4 * m ≤ 44 * √5 :=
  goldenCost_necklace le_rfl (by norm_num) le_rfl
```
