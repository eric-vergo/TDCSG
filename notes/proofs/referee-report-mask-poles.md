# Independent review of weighted masks and Mahler poles

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The Lean claims pass with their stated hypotheses.** I read the definitions and proofs,
rebuilt the eleven modules in dependency order with a private directory first in
`LEAN_PATH`, then rebuilt both topic imports and `TDCSG`. Before reading the guides
I ran both author scripts and [ten independent checks](../../scripts/reviews/MaskPoleReview.lean)
through that public import. The axiom checks on the 102 public definitions and theorems
and the script theorems used only `propext`, `Classical.choice` and `Quot.sound`.

## Weighted masks

[MaskPower.bound](../../TDCSG/Walls/MaskPowerBound.lean) requires summability and a
global residual bound. The left side includes the selected weight modulus. A uniform
bound on the peak alone follows after normalizing the largest modulus to one.
`no_small_control` applies the binomial examples directly to `Control`, excluding every
natural exponent below the tap count $m$. The proved exponent $2^{m-1}$ is optimal for
$m=1,2$. The general optimum for $m\ge3$ is unresolved by these proofs.

The [pair tests](../../scripts/walls/MaskPower.lean) attain the squared constant one.
For a fixed pair with $|u|>|v|$, `dominant_pair` gives the additional linear bound
$(|u|-|v|)|c(x)|\le\varepsilon$. With only $2N$ adjacent tests, $N>0$,
[pair_crop](../../TDCSG/Walls/MaskPowerPair.lean) retains a boundary term.
A constant line with opposite tap weights attains the zero-residual mass threshold.

[Fivefold transfer](walls-mask-power.md) requires supercritical radii. Dense physical
observations against a continuous background bound the total at each radius and offset.
At or above the necklace radius, `single_window_sharp` attains $2M\varepsilon$ in the
squared estimate with one unit window and background $1/2$. Individual translated charts
require distinct sets, admissible seeds and an error bound at every internal site in
`chart_bound`. In `dense_sites_miss_chart`, even a nonempty chart is invisible on a
dense subset of the internal plane. The physical equality example leaves the optimal
chart constant open.

## Small values of exponential sums

This is a written consequence of [Nazarov, Theorem I](https://www.mathnet.ru/eng/aa397)
in the form of [Bownik and Speegle, Theorem 2.1](https://arxiv.org/pdf/1206.1657#page=3).
See also [Friedland, Corollary 1.3](https://arxiv.org/pdf/2606.24823#page=3).
Let $f(t)=\sum_{j=0}^n a_j e^{i\omega_j t}$ have $n+1\ge2$ distinct real frequencies,
$a_j\ne0$ and $H=\max_j |a_j|$. For $I=[-L,L]$, $L>0$, and
$E=\{t\in I:|f(t)|<u\}$, $u>0$, the inequality gives
$$
 |E|/|I|\le A(u/\sup_I|f|)^{1/n}
$$
with absolute $A$. The average of $f(t)e^{-i\omega_j t}$ tends to $a_j$, so the
limiting supremum dominates $H$. To see that $|E|/|I|$ has a limit, put
$g=|f|^2-u^2$. The largest frequency difference occurs just once, so $g$ is
nonconstant. Applying the same bound to $g$ shows that the upper density of
$\{|g|<\delta\}$ tends to zero with $\delta$. Sandwich the indicator of
$g<0$ between continuous functions of $g$ agreeing outside this strip.
Their averages converge by uniform polynomial approximation. This proves the bound $A(u/H)^{1/n}$ asked for in
[Lawton, Conjecture 1.1, p. 572](https://doi.org/10.17516/1997-1397-2019-12-5-571-578).
The printed base case $C_1=1/2$ fails for $f(t)=1/4+e^{it}$ at $u=3/2$, where the
density is one. I found no explicit correction or earlier attribution of this
consequence to the conjecture. Priority remains unverified. The Lean mask estimate
is independent of this argument.

## Mahler poles

[chainTest_iff_block](../../TDCSG/Continuation/MahlerPolesRecovery.lean) concerns
punctured analytic extension of the quotient for $b\ge2$ and rational $p$ with
$p(0)=0$. Any starting integer works given at least as many consecutive samples as
nonzero chain totals. `constant_trap` shows why a constant term breaks this test.
Transferring to algebraicity requires a real algebraic input in $(0,1)$.
`zero_input` tests the endpoint $x=0$. The [author controls](../../scripts/continuation/MahlerPoles.lean)
prove sharpness across varying bases, failure on the even stride at base four,
and arbitrarily small residues on any fixed finite menu at base two.

`decode_residue` requires known heads covering the surviving chains.
`scaled_residue_error` adds the factor $\log b$ for errors on raw residues.
[Clustered Fourier nodes](https://arxiv.org/abs/1809.00658) give conditioning context.
For a finite family at a common base, input and degree bound, `finrank_weighted_eq_residue`
gives rational rank modulo algebraic reals. In `one_chain` the monomials
$X^n,X^{nb}$ have identical columns but their readings differ by $x^n$.

[hasMellin_weighted](../../TDCSG/Continuation/MahlerPoles.lean) factors the transform on
$\Re s>0$, as in [Flajolet, Gourdon and Dumas, Lemma 2](https://specfun.inria.fr/dumas/Publications/FlGoDu95.pdf#page=22).
`monomial_mellin` checks the first moment. In `gamma_survives` the quotient for $X-X^b$
extends at every candidate while its product with gamma has no removable extension at zero.

## Replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG || exit 1
for test in MaskPower MahlerPoles MaskPoleReview
do
  caffeinate -i lake env lean -R . scripts/*/"$test.lean" || exit 1
done
```
