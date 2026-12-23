# Switching centers speeds up pair separation

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Use centers $0,1$ with squared-radius logistic turns in revolutions
$f_s(r)=s/[2(1+\exp((r^2-1/2)/\pi))]$. Take $s=-1$ on the left and
$s=1$ on the right. Let $p=(1+i)/2$, and let $F$ be the word of four
left turns followed by four right turns. Each block fixes $p$ because
its turn there is a full revolution.

## The derivative and finite pairs

In the real basis $(p,p-1)$ the squared-radius excesses at the two
centers have differentials $x$ and $y$. The block angle as a function of
excess $u$ is $4\pi s/(1+e^{u/\pi})$, with derivative $-s$ at zero.
Since $ip=p-1$ and $-i(p-1)=p$, the left block sends $(x,y)$ to
$(x,x+y)$ and the right sends it to $(x+y,y)$ at the differential level.
Their composition sends $(x,y)$ to $(2x+y,x+y)$.
[`hasFDerivAt_step` and `derivative_coords`](../../TDCSG/Smoothing/SwitchGrowthBasic.lean)

Near $p$, the remainder after applying this derivative has norm at most
one eighth of the input displacement. On the cone $x,y\ge0$ the
displacement norm is at most $x+y$. Each remainder coordinate has
absolute value at most twice its norm. Therefore the cone persists and
the coordinate sum grows by at least $3/2$ per block until the first exit
observed at a block boundary.
For every $k$ there are arbitrarily close distinct seeds $p,p+\varepsilon p$
whose distance after $8k$ letters grows by at least $(3/2)^k/2$.
[`exists_expansion`](../../TDCSG/Smoothing/SwitchGrowth.lean)

## Cost to reach a fixed separation

There is a fixed $\rho>0$ such that for every $\varepsilon>0$, with
input distance $\delta=|\varepsilon p|$, some word reaches distance
at least $\rho$ in at most $8\lceil\log(2\rho/\delta)/\log(3/2)\rceil_+$
letters, where the ceiling is truncated at zero. Every successful
word has length at least $\log(\rho/\delta)/\log G$, where
$G=1+\pi/2+1/4$. A successful pure run needs at least
$(\rho/\delta-1)/(\pi/2+1/4)$ letters.
[`exists_logarithmic_escape` and the two length lower bounds](../../TDCSG/Smoothing/SwitchGrowth.lean)

The prescribed targets for the earlier logistic pair remain a separate
control problem. The entropy theorem uses narrower profiles with a
common sign and a compact invariant subsystem. This cone estimate
controls two orbits up to their first fixed-distance separation.
[Prescribed target pair](smoothing-shared-cost.md), [`Horseshoe.logistic`](../../TDCSG/Smoothing/Horseshoe.lean)

Springham and Wiggins use tangent cone fields for a Bernoulli theorem
on linked annuli with affine radial angles. The proof here uses the
remainder at one fixed point of the logistic word.
[Springham and Wiggins, §§1, 6–7](https://arxiv.org/pdf/0812.2552)

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Smoothing
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true scripts/smoothing/SwitchGrowth.lean
```

The [downstream script](../../scripts/smoothing/SwitchGrowth.lean) checks the
matrix on both basis vectors, the reversed order, the strict advantage
over either pure run at 160 letters, and the axiom dependencies.
