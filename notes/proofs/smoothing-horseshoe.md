# One smoothed disk word with positive entropy

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The sharp word fixes every point. Its smoothed version has entropy at
least $\log 4$ on a compact forward-invariant set.** For the same word,
the smoothed maps converge to the identity at every fixed seed as the
transition narrows. Convergence fails to be uniform even on the real
segment $[1,1.05]$.

## The word and its clock

Take centres $0,1$ and common radius one, corresponding to radius two
in the $-1,1$ coordinates. Choose a common order $n>0$, sign
$s\in\{-1,1\}$ and width $0<h\le 1/100$. The turn of one generator in
revolutions at distance $r$ from its centre is

$$
g(r)=\frac{s}{n(1+\exp((r^2-1)/h))}.
$$

Apply $2n$ copies at zero, then $2n$ copies at one. Call the result
$W_h$. One unit of time here is a full word of $4n$ letters. The
canonical sharp generator in [Basic](../../TDCSG/Basic.lean) uses
$s=-1$. Repeating it $n$ times fixes every point, including the rim.
The inverse sharp generator also has this property.

[Horseshoe](../../TDCSG/Smoothing/Horseshoe.lean) proves `sharp_id`
for the actual closed-disk word. The theorem `word_eq_cycle` identifies
the composition of the actual iterated [logistic twists](../../TDCSG/Smoothing/Profiles.lean)
with $T^2$, where

$$
F_h(r)=\frac{2}{1+\exp((r^2-1)/h)},\qquad
A(z)=e^{2\pi i s F_h(|z|)}z,\qquad T(z)=1-A(z).
$$

Indeed $z\mapsto1-z$ exchanges the centres and conjugates the first
block to the second. The half step $T$ is an auxiliary map.

## Why there are four choices per word

[HorseshoeCrossing](../../TDCSG/Smoothing/HorseshoeCrossing.lean)
uses just a continuous $F$ with $F(a)\ge7/4$ and $F(b)\le1/4$, for
$a=19/20$ and $b=21/20$. The estimate $e^x\ge1+x$ proves these
inequalities for $F_h$ (`spans_turns`). Write
$Q=\{z:|z|,|z-1|\in[a,b]\}$.

1. Subtract the squared radii to get $2/5\le\Re z\le3/5$ on $Q$.
   Hence $|\Im z|>7/10$. Its sign is constant along any path in $Q$.
2. Start with a continuous path in $Q$ whose first radius crosses
   $[a,b]$ in either direction. Choose either $[1/4,3/4]$ or
   $[5/4,7/4]$. Trim the path to cross this turn interval while
   staying in it. For an increasing crossing take the first hit of
   the high level and the last hit of the low level before that.
   The intermediate value theorem excludes intervening excursions.
   Negate the coordinate for the reverse orientation.
3. At the two new ends $A(z)$ is $si z$ and $-si z$ in some order.
   The squared radii after $T$ are $1+|z|^2\pm2s\Im z$ at their
   respective endpoints. One is below $a^2$ and one above $b^2$.
   Trim again for a crossing of $[a,b]$. Since $|T(z)-1|=|z|$, the
   image stays in $Q$. This is `Crossing.advance`.
4. Applying this twice permits any pair of choices. Repeat along
   subintervals of $z(t)=1/2+i\sqrt{t^2-1/4}$, $a\le t\le b$.
   For each infinite sequence the closed sets of initial parameters
   realizing its finite prefixes are nested and nonempty. Compactness
   realizes the whole sequence on one orbit (`realize`).

[HorseshoeCoding](../../TDCSG/Smoothing/HorseshoeCoding.lean) defines
the survivor $K$ by requiring the initial $F(|z-1|)$ to belong to
either strip, all half steps to stay in $Q$, and $F(|T^j z|)$ to lie
in either strip for every $j\ge0$. The initial extra condition holds
on the starting path whenever the first turn is in a strip, because
the two radii coincide there. It persists by the radius identity.

The two threshold readings at one revolution give the symbol at
each full step. On $K$ these readings are locally constant. The map
$\pi:K\to(\{0,1\}^2)^{\mathbb N}$ is continuous and onto, and
$\pi(W_h z)$ drops the first symbol of $\pi(z)$. In particular this
is a factor onto the one-sided full four-shift.

## Entropy and the narrow layer

The two turn intervals have gap $1/2$. Uniform continuity of the pair
of turn readings on $Q$ gives a single $\delta>0$ for a fixed profile
such that two survivors at distance below $\delta$ have equal labels.
Choose one orbit for each length-$m$ prefix. A common orbit shadowing
two choices to within $\delta/2$ for $m$ steps would force the same
prefix. Thus `separated` supplies $4^m$ points with disjoint dynamical
balls for every $m$. The theorem `entropy` applies Mathlib's growth
rate and cover entropy comparison. The theorem `logistic` collects
the compactness, forward invariance, entropy bound and factor map for
the actual word.

[HorseshoeLimit](../../TDCSG/Smoothing/HorseshoeLimit.lean) quantifies
the distinction between fixed and varying seeds.

* `localized` gives $|r^2-1|\le h\log 7$ for **both** radii on $K$,
  since each turn in the allowed strips forces
  $1/7\le \exp((r^2-1)/h)\le7$.
* `block_residual` proves $(A(z)-z)/h\to0$ for each fixed $z$.
  The block is exact at radius one. Away from it the residual angle
  after removing whole turns is exponentially small in $1/h$.
  The squared-radius change at the second centre is exactly
  $-2\Re(A(z)-z)$, so its scaled exponent changes by $o(1)$.
  At the second rim the limiting block turn is $s$, again integral.
  This proves `tendsto_word` on the entire plane.
* For each such $h$ choose a real $t\in[1,b]$ with $F_h(t)=1/2$.
  The first block sends $t$ to $-t$, and the second preserves its
  distance $1+t$ from one. The reverse triangle inequality gives
  $|W_h(t)-t|\ge2$ (`large_displacement`).

## Scope and next test

For background compare [Pireddu and Zanolin, Definition 2.4](https://rendiconti.dmi.units.it/volumi/39/14.pdf)
on stretching along paths and [Devaney, Theorem A](https://doi.org/10.1090/S0002-9939-1978-0494289-9)
on linked linear annular twists fixing their boundaries. The logistic
profiles have tails at all radii. The proof above derives the crossings
and the entropy bound directly.

There is no uniqueness or hyperbolicity assertion. A periodic symbolic
sequence could have a fibre on which the corresponding iterate has no
fixed point. To test exact periodic counts, prescribe a two-sided
sequence and try to prove uniqueness in scaled squared radii
$(r^2-1)/h$. For a [spectral interpretation](physics-spectral.md), even
a periodic count would leave the return times, prime weights and
operator to be derived. The fixed integer letter clock still fails
the $\log 2,\log 3$ test.

## Reproduction

Run `lake build TDCSG.Smoothing.HorseshoeLimit`, then use
`lake env lean` on the following file. The entropy example exercises
the canonical sign and the upper width endpoint. The convergence and
displacement checks use the opposite sign.

```lean
import TDCSG.Smoothing.HorseshoeLimit

open TDCSG.Smoothing.Horseshoe Set Dynamics Filter Topology
example : twoBlocks 5 (TDCSG.diskRotation 5 0 1) (TDCSG.diskRotation 5 1 1) = id :=
  sharp_id (by decide)

example : ∃ K ⊆ patch, IsCompact K ∧ MapsTo (word (-1) 5 (1 / 100)) K K ∧
    0 < coverEntropy (word (-1) 5 (1 / 100)) K := by
  obtain ⟨K, hK, hc, hm, he, _⟩ := logistic (by decide : 5 ≠ 0)
    (by norm_num : |(-1 : ℝ)| = 1) (by norm_num : (0 : ℝ) < 1 / 100) le_rfl
  exact ⟨K, hK, hc, hm, (ENNReal.zero_lt_log_iff.mpr (by norm_num : (1 : ENNReal) < 4)).trans_le he⟩

example (z : ℂ) : Tendsto (fun h ↦ word 1 5 h z) (𝓝[>] 0) (𝓝 z) :=
  tendsto_word (by decide) (by norm_num) z

example : ∃ t ∈ Icc (1 : ℝ) b, 2 ≤ ‖word 1 5 (1 / 100) t - t‖ :=
  large_displacement (by decide) (by norm_num) (by norm_num) le_rfl
#print axioms logistic
#print axioms localized
#print axioms tendsto_word
#print axioms large_displacement
```
