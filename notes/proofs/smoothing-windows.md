# A bounded accumulation point without a decay hypothesis

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $f,g\colon\mathbb R\to\mathbb R$ be continuous and injective
on the positive ray, with $0<|f(r)|,|g(r)|<1/2$ for $r>0$.
In the [normalized action](../../TDCSG/Smoothing/Basic.lean), these
are the signed fractions of a full turn around $0$ and $1$.
Every nonempty forward-invariant set meets some bounded ball in
infinitely many points. In particular this holds for the forward
orbit of any seed, including either centre. The fractions may tend
to nonzero limits. For example the two signs of
$1/4+1/(8+|r|)$ satisfy the hypotheses.

See [NoEscape](../../TDCSG/Smoothing/NoEscape.lean),
`not_finiteOnBalls_of_injOn` and
`not_finiteOnBalls_forwardOrbit_of_injOn`. The Lean statements use
continuity on all of $\mathbb R$ and injectivity only on $(0,\infty)$.

## A common interval of small variation

Choose a positive integer $D$. For every lower bound $R$, there are
integers $k\ge2$ and $j\ge R$ such that

$$
10k^2\le j\le20k^2,\qquad
|f(x)-f(y)|,\ |g(x)-g(y)|<\frac{1}{(Dk)^2}
\quad (x,y\in[j-5,j+5]).
$$

Indeed each function is strictly monotone on the positive ray. Change
signs independently to obtain increasing functions $F,G$ there.
This sign change is only for estimating variation. The twist
generators stay fixed. The sum $H=F+G$ is bounded above by one.
Take $a>0$ with $H(a)$ within $1/D^2$ of its supremum on that ray.

Choose $k\ge2$ so that $10k^2-5\ge a$ and $10k^2\ge R$. Divide
$[10k^2-5,20k^2-5]$ into $k^2$ intervals of length ten. The total
increase of $H$ is strictly less than $1/D^2$. Some interval has
increase less than $1/(Dk)^2$. Each of $F,G$ increases by at most
that much there. The midpoint $j$ works by monotonicity. The Lean
argument uses induction on the number of increments in
[Windows](../../TDCSG/Smoothing/Windows.lean), `exists_small_window`.

## Why the orbit must visit the interval

Assume a nonempty forward-invariant set $S$ meets every bounded ball
in a finite set. Fix $z\in S$. For every $j\ge |z|$, the set $S$
contains a point with norm in $[j,j+2]$. Otherwise truncating at
norm $j$ gives a nonempty finite set invariant under both generators.
The left generator preserves norm and the right generator changes it
by at most two, since distance to $1$ is preserved. The first moment
identity excludes a finite invariant set.
See `FiniteOnBalls.exists_mem_window` and the
[moment argument](smoothing-moments.md#two-vanishing-harmonics).

## The incompatible shell counts

Write $N(t)$ for the number of point-centre pairs with radius at most
$t$. The [growth bound](smoothing-moments.md#growth-in-balls-and-shells)
gives $C>0$ with $N(m)-N(m-1)\le Cm$ at all integers $m\ge6$.
Summing ten increments gives `FiniteOnBalls.shell_upper`,

$$
N(j+5)-N(j-5)\le10C(j+5)\qquad(j\ge10).
$$

Choose $D\ge6$ with $D^2>1000C$ and use the common interval above
with $R=|z|$. A visit to $[j,j+2]$ supplies the initial point for
the [lower count](smoothing-moments.md#a-shell-with-little-variation-forces-many-points)
with $K=Dk$. Combining the estimates gives

$$
D^2 k^2\le4\bigl(N(j+5)-N(j-5)\bigr)
\le40C(j+5)\le1000Ck^2,
$$

contradicting the choice of $D$. Thus some bounded portion of $S$ is
infinite. Compactness of a closed ball gives an accumulation point.
Propagation from there to density is a separate geometric argument.

## Reproducing the centre and sign checks

Build `TDCSG.Smoothing.NoEscape` with Lake. The following standalone
Lean module checks both centre seeds and the two opposite signed profiles
with nonzero limits. The axiom reports use only `propext`,
`Classical.choice` and `Quot.sound`.

```lean
module
import TDCSG.Smoothing.NoEscape
open TDCSG.Smoothing
#print axioms exists_small_window
#print axioms FiniteOnBalls.shell_lower
#print axioms FiniteOnBalls.shell_upper
#print axioms FiniteOnBalls.exists_mem_window
#print axioms not_finiteOnBalls_of_injOn
#print axioms not_finiteOnBalls_forwardOrbit_of_injOn

example {f g : ℝ → ℝ} (hcf : Continuous f) (hcg : Continuous g)
    (hif : Set.InjOn f (Set.Ioi 0)) (hig : Set.InjOn g (Set.Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g) :
    ¬ FiniteOnBalls (forwardOrbit f g 0) ∧ ¬ FiniteOnBalls (forwardOrbit f g 1) :=
  ⟨not_finiteOnBalls_forwardOrbit_of_injOn hcf hcg hif hig hf hg 0,
   not_finiteOnBalls_forwardOrbit_of_injOn hcf hcg hif hig hf hg 1⟩

noncomputable def profile (x : ℝ) := 1 / 4 + (8 + |x|)⁻¹

example (p : ℂ) : ¬ FiniteOnBalls (forwardOrbit profile (-profile) p) := by
  have hc : Continuous profile := by
    unfold profile
    exact continuous_const.add ((continuous_const.add continuous_id.abs).inv₀
      (fun x ↦ show (8 + |x| : ℝ) ≠ 0 by positivity))
  have hi : Set.InjOn profile (Set.Ioi 0) := by
    intro x hx y hy h
    simpa only [profile, add_right_inj, inv_inj, abs_of_pos (show 0 < x from hx),
      abs_of_pos (show 0 < y from hy)] using h
  have hs : SmallTurns profile := by
    intro x _
    unfold profile
    have hu : (8 + |x|)⁻¹ < (1 / 4 : ℝ) := by
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [abs_nonneg x])
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 4 + (8 + |x|)⁻¹)]
    exact ⟨by positivity, by linarith⟩
  exact not_finiteOnBalls_forwardOrbit_of_injOn hc hc.neg hi
    (fun _ hx _ hy he ↦ hi hx hy (neg_injective he)) hs (by simpa [SmallTurns] using hs) p
```

## A possible extension to discontinuous profiles

The following counting argument is a research lead outside these
Lean statements. It concerns local finiteness alone. Without continuity,
passing the action to the closure would require another argument.

Under the local finiteness hypothesis every realized positive radius
has a rational turn. With injectivity, at most $O(L^2)$ radii per
centre can have period at most $L$, by counting fractions with
denominator at most $L$ and absolute value below $1/2$.

Take $k^9$ disjoint intervals of width ten with centres between
$20k^9$ and $40k^9$, spacing them by twenty. For large $k$ the
visit argument applies to each. Discard intervals containing any left
radius of period at most $k^4$. This removes at most $O(k^8)$
intervals. Only $O(k^{12})$ right radii in all have period at most
$k^6$, so in some remaining interval at most $O(k^3)$ do.

There the starting left polygon has more than $k^4$ points, giving
more than $k^4/2$ distinct right radii. All lie in the chosen
interval. Except for the $O(k^3)$ exceptional radii, each supplies
more than $k^6$ points. The resulting lower count grows at least
as a positive constant times $k^{10}$, contradicting the
$O(k^9)$ shell bound. A next formal test is to bound the finite set
of realized radii with short periods by counting pairs of integer
numerators and positive denominators.
