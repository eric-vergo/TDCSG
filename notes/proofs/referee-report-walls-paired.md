# Referee report on synchronized two-site encodings

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Conclusion.** For the interior fivefold model, the radius threshold
for bounded common words on an injective grid or Penrose graph is
$r\ge R=\sqrt{3+\varphi}$. The Borel plane encoding with residual orbit
classification and exchange exclusion has the same threshold. At
equality 24 letters suffice on a grid edge and 288 on a Penrose edge.
I found no defect in these statements. The three word checks below
also show why a closed disk and a half-open parameter interval are
both important.
[Graph theorem](../walls.md#25-a-common-word-on-two-critical-chords) ·
[Plane theorem](../walls.md#26-recovering-a-displacement-from-two-orbits)

## Exact segment check

I recomputed the [three words and masks](walls-paired-chord.md) from
the letters in the guide, independently of Lean's four-coordinate
arithmetic. Here is a recipe for checking them with integers.

1. Use five coefficients $z_j$ for $\sum_j z_j\zeta^j$, modulo adding
   a constant to all five. Write $1=(1,0,0,0,0)$,
   $\varphi=(1,1,0,0,1)$ and $E=\zeta-\zeta^2$. Let $T$ shift
   coefficients by one place toward increasing indices cyclically.
   Then $tE=(T-T^2)t$ and $S(t)=1+T^2(tE-1)$. A turn about $a=\pm1$
   gives $a+T^{\pm1}(z-a)$, using the minus sign for lowercase letters.
2. At each test compute squared distance by applying the following
   formula to $z-a$, with subscripts modulo five.
   $$
     |z|^2=\sum_j z_j(z_j-z_{j+1})
           +\varphi\sum_j z_j(z_{j+1}-z_{j+2}).
   $$
   Compare $A+B\varphi$ with zero using $(2A+B)+B\sqrt5$.
   For opposing signs compare $(2A+B)^2$ with $5B^2$.
3. Start with the endpoints of each **closed** interval. For current
   endpoints $p,q$ subtract $3+\varphi$ from
   $|p+s(q-p)-a|^2$ and write the result as $As^2+Bs+C$.
   Here $A=|q-p|^2>0$. Both endpoint values nonpositive certify a
   turn throughout. To check strict exclusion, require both positive
   and, if $-2A<B<0$, also $4AC-B^2>0$. Update both endpoints in
   the active case. Each update preserves the affine coordinate $s$.
4. At the last step compare the two output vectors with the intended
   two endpoints modulo constant vectors. The moving segment is
   translated in parameter by $4\varphi-6$ or $6\varphi-10$ and the
   fixed segment returns pointwise.

Here are the independent results. Each mask retains the active letters
in place. A dash is an idle test. Number contacts from one in the full
word. The last columns list tests at equality on the moving segment.
There were no ties anywhere on the opposite segment.

| Word | Moving mask | Opposite mask | Left endpoint | Right endpoint |
| --- | --- | --- | --- | --- |
| 31 | `bbabaBABB-bAABABBB` | `--ab-BA--ab--BA---` | 7, 8, 9, 11 | none |
| 313 | `bbabaBABB-bAABABabaBABBB` | `--ab-BA--ab--BA-ab-BA---` | none | 14, 15 |
| 323 | `bbabaBABabaa-AbbabaBABBB` | `--ab-BA-ab--BA--ab-BA---` | 10, 11, 12, 14 | 17, 18 |

The 132 segment tests comprise 95 active and 37 idle tests. I checked
the [Lean extrapolation tests](../../TDCSG/Walls/PairedChordCheck.lean)
on the idle steps too. The ending endpoint $q$ has squared margin at
least $1/4$ and $5q-4p$ is inside. Interpolating from any putative
inside point at parameter $s$ toward that extrapolation with weight
$(1-s)/(5-s)$ puts $q$ inside, a contradiction. The formal
[certificates](../../TDCSG/Walls/PairedChordWords.lean) evaluate in
the kernel. They certify whole words without assuming the masks.

As a separate check on the factorization I ran the three unwrapped
blocks over their full closed chord branches. The moving masks were
`B-bAABAB`, `abaa-Abb` and `abaBAB`. Cancelling adjacent inverse
letters gives `AABAB`, `ababb` and `abaBAB`. All three fixed masks
reduce to the empty word. Counting lowercase positively and uppercase
negatively, the wrapped moving masks sum to $-5,-5,5$ respectively
and the fixed masks to zero. These counts concern rotation signs.
The formal result describes ordinary point permutations.

For a negative control I replayed the moving endpoints with equality
treated as idle. Four of the six endpoint outputs changed, precisely
those with nonempty contact lists. I also checked replacing the final
`BBB` by `bb` in all three words. The endpoint results and segment
tests still work. This shortening and possible improvements to the
indexing are [follow-up ideas](walls-next.md#15-can-one-common-word-move-two-registers-independently-at-equality).
The formal bounds make no optimality claim.

## Return and edge quantifiers

* Write $t=c+Lx$ for $0\le x<1$ with $c=3-2\varphi$ and
  $L=4-2\varphi$. Then $L\tau=4\varphi-6$ and
  $v=c+L(1-\tau)=13-8\varphi$. The short word sends $v$ to
  $c+L$. To stay in the window use 313 there, reaching $c$.
  At $w=5-3\varphi$ either long word gives the same output.
  Consequently the phase step is exactly $x\mapsto\{x+\tau\}$.
  Repetition of an indexed site would make a nonzero integer
  multiple of $\tau$ integral. The quantifiers in
  [pairTrack_control](../../TDCSG/Walls/PairedChordTrack.lean) choose
  the word after the moving phase and index but before **every**
  opposite phase and index. Negation exchanges centres and preserves
  turn orientation. Distinctness follows by advancing one site only.
* [PairGrid](../../TDCSG/Walls/PairedChordBasic.lean) alone requires
  only positive edge motions. Injectivity is imposed separately.
  Reversal and inversion undo each actual permutation even at a
  boundary. Thus moving first along one axis and then the other costs
  at most $B$ times the sum of the two index differences in absolute
  value. The reverse walk requires no new choice of active masks.
* For either one-sided graph, the
  [index](../../TDCSG/Walls/PairedPenroseIndex.lean) has cell diameter
  $\sqrt2/3<1/2$. The tiling bound handles vertices outside a tile.
  Inside, each vertex is a corner and a diagonal has squared length
  at least $2-2(5/6)=1/3$. The injectivity applies separately on each
  side. A coordinate change of at most one changes the floor by at most
  three, even at integer boundaries. The interlacing has step at most
  two, including $-1\to0$. This yields $12B$, hence 288 at equality.
  [Transfer to Penrose edges](../../TDCSG/Walls/PairedPenrose.lean)
* [Sampling](../../TDCSG/Walls/PairedChordSample.lean) uses at most ten
  edges per positive step and an injective sampling map. Below $R$ the
  product of the initial orbits is finite even with no restriction on
  placement. Above $R$ the single chart with two different parameters
  supplies both sites and simultaneous words. The critical masks
  need never persist as the radius increases.
  [Grid threshold](../../TDCSG/Walls/PairedChord.lean)

## Orbit and Borel checks

1. The [transversal](../../TDCSG/Walls/PairedTransversal.lean) uses
   all projected integer labels as a countable superset of the
   possible constant terms of unrestricted words. For a surviving
   parameter $s$, either sign of the source and either sign of the
   target are tested for rotational crossings. Even coincident source
   and target lines cause no exception because nontrivial fifth roots
   are nonreal. For two ordered translations let $d=s'-s$. If $d\ne0$
   then the two projections along $v$ are $d,-\alpha d$, forcing a
   forbidden slope. At $d=0$ each translation fixes a point and is
   the identity. A pair of swapped translations instead gives the
   matrix with diagonal entries one and off-diagonal entries $\alpha$.
   Its determinant is positive. Removing at most one source parameter
   per such pair leaves an uncountable standard Borel set.
2. The [track specialization](../../TDCSG/Walls/PairedTransversalTrack.lean)
   first travels to and from index zero at $R$. The intervening two
   actual comparisons may use arbitrary, even different radii.
   Deleting idle tests separately on each leg gives unrestricted
   comparisons at the phase origins. Identity there is an assertion
   about the resulting unrestricted maps. The actual permutations can
   still move other sites. The swap exclusion forbids **both** crossed
   matches together, including for a pair against itself.
3. In the [critical fold](../../TDCSG/Walls/PairedPlaneFold.lean)
   the nearest address and residual use a fixed Borel tie rule.
   Countably indexed track evaluation is Borel. Two ordered orbit
   matches determine the residual, then equality of the actual pair
   determines the indices and hence the address. Adding gives the input.
   The Borel injection has a Borel inverse on its image. Equal
   residuals give a common word by a grid walk without requiring its
   intermediate points to represent selected addresses.
4. [Above equality](../../TDCSG/Walls/PairedPlaneFoldBasic.lean),
   $|u|\le\tau<1$ separates the two families $u+2,u-2$. The
   single-site chart supplies a common word simultaneously on both.
   For all radii covered by the theorem the edge clause is conditional
   on equal residuals and adjacent selected addresses. It yields the
   stated bound on vertices and on every sufficiently small common
   translation. The general theorem gives neither a finite precision
   decoder nor a bound for unrelated residuals. A quantum decoder
   with classical residual output remains a
   [separate question](walls-next.md#20-can-one-decoder-return-a-classical-residual-and-a-quantum-state).

## Public verification

The [umbrella](../../TDCSG/Walls.lean) imports `PairedPlaneFold`,
which exposes all twelve reviewed modules. With Lean 4.36.0,
`lake build TDCSG` completed 9,436 jobs. The only warnings were
eight unused tactics in CriticalRadius/Eight and twelve in
CriticalRadius/Twelve. The project test driver passed all 4,654
self-tests. PILean checked 16 animations with no engine errors and
no label gaps below three pixels. These regression tests are separate
from the paired-word checks.

Twenty-one fresh examples using just `import TDCSG` checked grid
injectivity and motions, the phase wrap and opposite control, distinct
sites, a mixed backward and forward walk, signed indices, Borel
indexing, the Penrose edge budget, both subcritical exclusions,
distinct placement at equality, the plane threshold at $R-1,R,R+1$,
crossed orbits at different radii, a Borel image, distinct sites in
the fold, equivalence of independent and common orbit comparisons,
swap exclusion and the shifted graph bound.

| Defining modules | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| PairedChord, PairedChordBasic, PairedChordCheck | 12 | 7 | 0 | 0 | 0 |
| PairedChordSample, PairedChordTrack, PairedChordWords | 14 | 3 | 0 | 0 | 0 |
| PairedPenrose, PairedPenroseIndex | 10 | 3 | 0 | 0 | 0 |
| PairedTransversal, PairedTransversalTrack | 8 | 2 | 1 | 1 | 1 |
| PairedPlaneFold, PairedPlaneFoldBasic | 15 | 2 | 1 | 1 | 1 |
| Total | 59 | 17 | 2 | 2 | 2 |

All 82 public roots matched the printed axiom inventory and their
declaration kinds in the leanexport 3.1.0 stream. Its dependency
closure contained 32,242 distinct theorem names, 9,098 definitions,
930 inductive types, 1,035 constructors and 932 recursors. Both
checks found exactly `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted the stream in the empty default
kernel environment.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and the [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.PairedChord, `TDCSG.Walls.PairedChordBasic, `TDCSG.Walls.PairedChordCheck,
    `TDCSG.Walls.PairedChordSample, `TDCSG.Walls.PairedChordTrack, `TDCSG.Walls.PairedChordWords,
    `TDCSG.Walls.PairedPenrose, `TDCSG.Walls.PairedPenroseIndex,
    `TDCSG.Walls.PairedPlaneFold, `TDCSG.Walls.PairedPlaneFoldBasic,
    `TDCSG.Walls.PairedTransversal, `TDCSG.Walls.PairedTransversalTrack].contains m
```
