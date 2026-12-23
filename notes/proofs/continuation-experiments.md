# Strict and closed necklace orbits and motion costs

Authors Eric Vergo and OpenAI GPT-6.3 Astra

## Theorems

For $n≥5$ put $a=π/n$, $q=i\tan a$, $s=\sec a$ and
$R=\sqrt{s^2+16\sin^2 a}$. Let $A,B$ be clockwise turns through $2a$ about
$-1,1$. The necklace $N$ consists of the $A$-polygon through $q$ and its
negative. Write $O_t$ for the closed orbit and $O_{<t}$ for its strict version.
[Experiments.lean](../../TDCSG/Continuation/Experiments.lean) proves

$$
 O_{<s}(q)=\{q\},\qquad O_s(q)=O_{<R}(q)=N,\qquad |N|=2n-2.
$$

These are `necklace_inner_comparison` and `necklace_outer_comparison`.
The first equality follows from the two boundary tests. For the others,
use the [closed necklace formula](../../TDCSG/Supercritical/Necklace.lean)
on $[s,R)$ and take the increasing union.

Set $x=Bq$, $c=\cos(2a)$ and $u=e^{-2ia}$. From $u(q+1)=1-q$,
$x=2-q-2u$, $Ax=4u-2u^2-2+q$ and $A^{-1}x=q+2/u-2$. Hence

$$
 \Re x=2(1-c),\qquad \Re Ax=4c(1-c),\qquad \Re A^{-1}x=-2(1-c).
$$

The squared distances to the left and right centres differ by four times
the real part. Since $|x-1|=s$, we obtain $|x+1|=R$. Either turn about
the left centre preserves that distance. Any point of $N$ with this
left distance must be on the right polygon and have real part $\Re x$.
Thus $Ax$ exits for $n≠6$, and $A^{-1}x$ exits for every $n≥5$.
In fact $|A^{-1}x-1|>R$, so this second endpoint is strictly fixed.
Each exit realizes a motion whose infimal radius at $x$ is exactly $R$.
A cheaper representative would put its endpoint in $N$. See
`necklace_exit_not_strict`, `necklace_exit_radius` and `necklace_inverse_exit`.

## Reproduction

From the repository root, run

```sh
lake build TDCSG.Continuation.Experiments TDCSGCompute.Field
lake env lean --run scripts/continuation/ContinuationExperiments.lean > .lake/continuation-results.txt
sed -n '/^```text$/,/^```$/p' notes/proofs/continuation-experiments.md |
  sed '1d;$d' | diff -u - .lake/continuation-results.txt
```

Only the statements above are kernel proofs. The following results rely on
the [runner](../../scripts/continuation/ContinuationExperiments.lean) and the existing
[cyclotomic arithmetic](../../TDCSGCompute/Field.lean). For disk orders $m,n$
use $L=\operatorname{lcm}(m,n)$ and $ζ=e^{2πi/L}$. Store a motion by its
endpoint at a **fixed source** and its linear part $ζ^k$. These two data
determine the entire affine map. For necklace runs multiply the source,
centres and every endpoint by $1+ζ$ so that $q$ becomes $ζ-1$. The squared
radii are scaled by $|1+ζ|^2$. All equality tests use integer coefficients
modulo the cyclotomic polynomial. Order comparisons use `compareReal` and
abort on failure.

Each layer extends all newly discovered or improved motions by either turn
or its inverse. For each resulting motion take the least of the old squared
cost and all new costs. Each new cost is the larger of the prefix cost and
the squared distance to the chosen centre. A discarded path cannot improve
any extension since its replacement is no longer and no more expensive.
By induction this gives the minimum up to the layer's word length. If a
layer is empty, the set is closed under every admitted turn and the search
is complete.

## Reading the output

For `inner`, `outer`, `critical` and `mixed`, the two triples give strict
and closed counts in that order. Each triple counts distinct points,
distinct affine motions, and boundary incidences (point, disk). A corner
on both circles counts twice. A trailing `+` marks lower bounds for the
unrestricted search. The values at the stated word limit are exact.

* `inner` and `outer` start at $q$ with radii $s,R$ and length limit 24.
  At order twelve the closed outer orbit exhausts at 64 points and 768
  motions, compared with 22 points and 132 motions strictly. In particular
  an exit need not lead to an infinite component.
* `critical` starts at zero with $r^2=|1+ζ-ζ^{-1}|^2$ at orders five and
  ten, with length limit 48. Agreement of the two columns only concerns
  this limit.
* `mixed` starts at zero, with the last input giving $r^2$ and length
  limit 24. Both orders of the two disks exhaust at every listed level.
* `probe` starts at zero with squared ceilings 5 for order five, 3 for
  order ten and 7 for mixed orders. It lists motion counts through lengths
  12, 24 and 48. The final pair counts motions present by length 12 that
  improve at 24, then those among them that improve again at 48.

```text
inner 5 1/1/2 8/40/10
outer 5 8/40/4 650/2814/20+
inner 6 1/1/2 10/30/12
outer 6 10/30/4 18/54/12
inner 7 1/1/2 12/84/14
outer 7 12/84/4 16683/79484/28+
inner 8 1/1/2 14/56/16
outer 8 14/56/4 1097/3874/32+
inner 10 1/1/2 18/90/20
outer 10 18/90/4 1306/6036/40+
inner 12 1/1/2 22/132/24
outer 12 22/132/4 64/768/24
critical 5 3181/3181/0+ 3181/3181/0+
probe 5,5 375/1321/6017 32/0
critical 10 8727/17142/0+ 8727/17142/0+
probe 10,10 1494/7386/32842 136/20
prices #[35, 0, -52, 52] #[31, 0, -46, 46] #[115, 0, -182, 182] #[115, 0, -182, 182]
reverse 520/520/4 excludes zero
excluded 20/20
mixed 3,4 1 1/1/2 6/6/7
mixed 3,4 5 6/6/2 10/10/6
mixed 3,4 7 10/10/2 16/16/8
probe 3,4 16/16/16 0/0
mixed 4,3 1 1/1/2 6/6/7
mixed 4,3 5 6/6/2 10/10/6
mixed 4,3 7 10/10/2 16/16/8
probe 4,3 16/16/16 0/0
```

## A reverse certificate of attainment

At order ten, take $g(z)=ζ^3 z+5-6ζ+2ζ^2+3ζ^3$. The `prices` row gives
the minimum squared costs at zero through lengths 12, 24, 48 and 96 as
coefficient vectors in $1,ζ,ζ^2,ζ^3$. Since $ζ^2-ζ^3=1/φ$, where
$φ=(1+\sqrt5)/2$, these are

$$
 35-52/φ,\quad 31-46/φ,\quad 115-182/φ,\quad 115-182/φ.
$$

The repeated value alone says nothing about longer words. Instead let
$t=\sqrt{115-182/φ}$. The strict search from $g(0)$ at $t$ exhausts at
520 points and excludes zero. Reversing a cheaper word would contradict
this exclusion, even if the word had a different linear part and merely
reached the same endpoint. The length-48 upper bound is therefore attained.
The same reverse check, run with length limit 96 and requiring exhaustion,
succeeds for all 20 twice-improving motions. This is the `excluded` row.

The search found no missed infimum for two finite orders. A useful next
test is to retain motions for which both endpoint searches keep expanding
as the best cost decreases. Even then one would need a lower bound ruling
out every word at the proposed limit and a family of representatives
approaching it.
