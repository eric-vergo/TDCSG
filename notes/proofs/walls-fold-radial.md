# A radial encoding of distinct disk orbits

Authors: Eric Vergo, OpenAI GPT-6.2 Sol

For a pair of symbols `b, c : Fin 5`, set `σ(b,c) = (5b + c + 1)/50`, using the integer representatives of the symbols. Keep the five weight-two bulk addresses of the three-register code. At each address, place the pair at the real displacement `σ(b,c)` from the bulk centre. All 125 bulk points are distinct. Folding the addressed points sends each of the five copies of `(b,c)` to `-1 + σ(b,c)`. The 25 folded points belong to the left disk at every `r ≥ 1/2`.

## Distinct actual orbits

Every actual orbit relation `p → q` obeys `q + 1 = ζᵈ(p + 1) + 2P(h)` for `d : Fin 5` and a five-coordinate integer label `h`. For the radial representatives write `p + 1 = n/50` and `q + 1 = m/50`, where `m,n ∈ {1,…,25}`. Clearing denominators puts `m e₀ − n e_d − 100h` in the kernel of `P`. For a kernel label `v`, the labels `5v` and `weight(v) · (1,1,1,1,1)` have equal weight and projection, so all coordinates of `v` are equal. At an index outside `{0,d}` the coordinate is divisible by 100. Comparing with the zeroth coordinate gives `m ≡ 0 (mod 100)` when `d ≠ 0`, which is impossible. When `d = 0` it gives `m ≡ n (mod 100)`, hence `m = n`. The resulting orbit labels are the actual sets of reachable points under the disk permutations.

## What the orbit label preserves

The retained pair basis can be put in bijection with the 25 orbit labels. `recover_orbit` applies the known-address erasure decoder to the retained matrix in that basis. For any two logical amplitudes `x,y`, it recovers every outer-product entry `x(b) conj(y(c))`, including off-diagonal entries. The bijection uses one chosen radial representative for each orbit. The recovery statement assumes coherent access to the retained orbit-label basis and uses the address as the known erasure location.

A classical measurement of this basis yields an orbit label with probability `‖x(j)‖²/5` for each of the five labels corresponding to the logical symbol `j`. Thus exact classical orbit identification reads the logical basis symbol and recovers its population distribution. Relative phases are absent from those probabilities. In the angular realization, the five directions at each fixed radius share an orbit. Every orbit-invariant event in that realization has the same probability for all normalized inputs.

At `r ≥ necklaceRadius 5`, each of the 25 radial orbits is dense in the closed disk union. For distinct labels, every positive coordinate tolerance around the folded representative of one admits points of the other orbit. The distance between the chosen radial representatives and the distance between their actual orbit sets are different quantities. The latter is zero, so the result gives exact orbit discrimination without a positive noise margin for arbitrary orbit points.

- [Radial geometry and orbit separation](../../TDCSG/Walls/FoldRadial.lean)
- [Coherent recovery and classical probabilities](../../TDCSG/Walls/FoldRadialRecovery.lean)
- [Angular realization](../../TDCSG/Walls/FoldCodeOrbit.lean)
