# Reference recovery and half-turn window review

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## Known loss among three qubits

The three extrema hold for one qubit encoded isometrically into three qubits, with the lost site disclosed before decoding. The converse selects one site before the decoder and its finite environment. The attaining six-word decoder for each site works for every finite reference. The scores are squared overlap $(2+\sqrt3)/4$, binary probability gap $(2-\sqrt3)/4$, and full diamond norm $(2-\sqrt3)/2$. The failure sector retains the surviving register and the reference. The Bell projection gives the probability bound, and the reflection on success and minus identity on failure give the factor of two using preservation of the total trace. The Pauli decomposition holds on arbitrary complex matrices. [Lean source](../../TDCSG/Tiling/SpinReference.lean) · [Proof note](spin-reference.md) · [Schumacher, §4.1](https://arxiv.org/pdf/quant-ph/9604023) · [Watrous, §2](https://arxiv.org/pdf/0901.4709)

The positive trace-one characterization and dual contraction tests are formalized. The written singular-value identification is correct. For $X=U\Sigma V^*$ the dual pairing attains the sum of singular values at $W=VU^*$, and the two blocks can choose their contractions independently. The independent probes prove the exact range of all three guarantees for one decoder at each site, test an always-failing decoder, and exhibit a trace-ball matrix with distinct row and column indices whose error entry is $4w>0$. The formal rigidity conclusion is the leakage value $1/6$ at every site, including when the guarantees used to reach the threshold vary by site. The classification of all optimizers remains open here. [Independent Lean checks](../../scripts/reviews/ReferenceWindowReview.lean)

I independently checked the written cyclic-order calculation for the fixed encoder without the loss label. Site averaging cancels the logical cross terms and makes the Bell score half the equal-prior basis discrimination probability. The difference of the two survivor states has eigenvalues $1/3,-1/3,\sqrt3/3,-\sqrt3/3$. Measurement in that eigenbasis followed by logical basis preparation gives a common decoder with the same Bell score $(4+\sqrt3)/12$ at each site. The decoder can store the measured eigenvector in a four-dimensional environment. The argument is written. With increasing-order survivors the middle loss swaps the two coordinates and leaves a nonzero averaged cross term. The optimum for the increasing-order convention remains open here. [Written cyclic-order calculation](spin-reference.md#removing-the-site-label-in-one-convention)

Local rephasing attains the global optima for cyclic-order survivors when the encoder may vary. Let $\omega=e^{2\pi i/3}$ and apply $\mathrm{diag}(1,\omega^{-j})$ at site $j$. The single excitation at $j$ gets the factor $\omega^{-j}$. Its complement gets the factor $\omega^j$, changing its original coefficient $\omega^j/\sqrt3$ to $\omega^{-j}/\sqrt3$. In the cyclic coordinates $(t,t+1,t+2)$ both logical columns acquire the same overall phase $\omega^{-t}$ relative to loss zero. The erasure therefore produces the same channel at every site in those coordinates. The decoder can invert the loss-zero survivor phases and then apply the loss-zero decoder, achieving all three known-loss values. The known-loss converse bounds the common-decoder experiment as well. This is a written calculation.

## Half turns

For $n\ge5$ the bound $n(1+32n^2)$ counts a finite cover of each orbit when the half-turn radius is at most $2\sin(2\pi/n)$, uniformly over the right radius. Same-direction returns are periodic, and the exclusion of opposite returns uses a strict diameter inequality. The independent checks give legal opposite returns at equality, with the intermediate point at the disk center. They also exhibit an actual second-chord contact at every covered order. Retaining contacts is necessary when checking invariance of the closed window. [Geometry](../../TDCSG/CriticalRadius/HalfWindowGeometry.lean) · [Orbit bound](../../TDCSG/CriticalRadius/HalfWindow.lean)

The stability argument bounds nearby orbits using a finite reference orbit and finitely many rotations of the initial perturbation. The reference right disk contains every reference point used for a simulated right move. Compactness supplies one positive enlargement for seeds inside that disk, and external seeds have at most $n$ orbit points. The strict enlargement also bounds the infimum of half-turn radii admitting any infinite mixed group, provided the set is nonempty. The independent right-radius minimum is $2\operatorname{firstRadius}(n,n)$ for admissible equal orders. The author's fivefold test uses that right radius and exhibits an infinite orbit at the smaller half-turn radius $2\sqrt{2+\varphi}$. An explicit width for the strict extension, the sharp half-turn thresholds and their algebraicity remain open here. [Stability](../../TDCSG/CriticalRadius/HalfWindowStability.lean) · [Mixed-order reduction](../../TDCSG/Tensor/CapacitySynthesisMixed.lean) · [Fivefold check](../../scripts/critical-radius/HalfWindow.lean) · [Hearn et al.](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf)

## Replay

The library build succeeded with existing unused-tactic warnings in `Eight.lean` and `Twelve.lean`. All three scripts passed with the options below. Every printed axiom list contained only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in SpinReference HalfWindow ReferenceWindowReview
do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$script.lean"
done
```
