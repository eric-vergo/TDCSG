# Sharp one-site leakage on one golden return path

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Every register length $n\ge12$ admits a qubit code on contiguous
length-$n$ factors of the **same phase-zero fivefold return record**
whose largest one-site bit gap is at most $1225/n^2$.
The [universal lower bound](factor-quantitative.md) is $2/[n(n+1)]$.
Thus the power is sharp at fixed golden slope.
[GoldenLeak.inverse_square](../../TDCSG/Tiling/GoldenLeak.lean)
compares all pairs of normalized complex inputs. The constants leave room
for improvement.

More precisely, for $m\ge1$ and $n\ge24m-12$, `attain` gives a code
with maximum gap exactly $1/m^2$. Take $m=\lfloor(n+12)/24\rfloor$
for the bound above. A one is a six-letter return. Each supported
word occurs arbitrarily late on that path. The amplitudes are supplied
by the encoder, with no phase label or start-time register.

## Why every large length works

Let $\alpha=(\sqrt5-1)/2$, $x_j=\{-j\alpha\}$ and $r=2m-1$.
The [separation lemma](../../TDCSG/Tiling/GoldenLeakCuts.lean)
`exists_separates` finds $\ell\le12r$ with a third cut of index
at most $\ell$ between every two of $x_1,\ldots,x_r$.
The terminal cut $x_\ell$ lies strictly outside this block's phase range.

Indeed $|j\alpha-p|\ge1/(3j)$ for positive $j$ and integral $p$.
For $0\le p\le j$ multiply by $j(\alpha+1)+p$ to obtain the nonzero
integer $j^2-pj-p^2$. Outside this range the bound is immediate.
Mathlib's `Real.exists_nat_abs_mul_sub_round_le` gives $1\le q\le6r$
and $d=p-q\alpha$ with $0<|d|\le1/(6r+1)$. Hence $q>r$, and
each selected cut is farther than $2|d|$ from both endpoints and
every other selected cut. If $x_s<x_t$, use $x_{s+q}=x_s+d$
for $d>0$ and $x_{t+q}=x_t+d$ for $d<0$. With $\ell=2q$,
$x_\ell=\{2d\}$ lies outside the selected range.

For each selected cut take its right and left neighboring words.
[GoldenLeak.word_record](../../TDCSG/Tiling/GoldenLeakWords.lean)
uses open intervals and irrational rotation to realize both sides.
The prefix count $\lfloor x+j\alpha\rfloor$ jumps only at $j=t$
when crossing $x_t$. Thus the pair differs by $+1$ at site $t-1$
and $-1$ at site $t$ in right-minus-left order.
The separating cuts distinguish different pairs within the first
$\ell$ sites. All prefixes of length $\ell$ have equal weight.
So no single-site deletion can make two selected words coincide
(`word_identify`). This argument needs no condition on the last
$n-\ell$ sites.

## Coherence and recovery

Use right neighbors for logical zero and left neighbors for one.
Assign each side the positive square roots of the probabilities
$p_t=\min(t,2m-t)/m^2$ for $1\le t<2m$, extended by zero.
Pairing $t$ and $m+t$ for $0\le t<m$ proves normalization.
The basis probability difference at site $k$ is $p_{k+1}-p_k$
(`mass_difference`). The columns have disjoint support and
`gram_zero` kills all off-diagonal physical and logical terms after
tracing out the survivors. Hence the bit distribution for arbitrary
unit input $c$ is the mixture with weights $|c_0|^2,|c_1|^2$.
The logical basis attains the maximum at the first site.

The [downstream proofs](../../scripts/tiling/GoldenLeak.lean) give two more tests.

- `GoldenLeakCheck.read_bound` bounds the absolute expectation difference
  for any single-site matrix $A$ by $|A_{11}-A_{00}|/m^2$.
- `singleton_iff` uses `IsCode.recoverable_iff` with all other sites
  retained. Exact recovery from a known singleton loss is possible
  precisely at zero-based sites $k\ge2m$, where the bit gap vanishes.
  For $m=2,n=37$, `opposite_signs` checks gaps $+1/4,-1/4$ at
  sites 1 and 2. `last_bad_first_good` checks failure at 3 and
  success at 4.

[Li and Boyle, Appendices B and E](https://arxiv.org/pdf/2311.13040#page=9)
discuss the irrational coding and a separate finite construction using
cyclic inflated seeds. Here legality applies to the entire register.
[Bény and Oreshkov, equations 1–3](https://arxiv.org/pdf/0907.5391#page=2)
relate complementary channels and optimal recovery in worst-case
root fidelity. We use no recovery optimization theorem. The [optimal Bell decoder](golden-bell.md)
matches the inverse fourth power in the register length for $m$
proportional to $n$. It uses the orthogonality of the four survivor
branches and the fact that each bit appears among every three
successive cuts on either side.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tiling
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true scripts/tiling/GoldenLeak.lean
```

The 25 printed axiom checks use only `propext`, `Classical.choice`
and `Quot.sound`.
