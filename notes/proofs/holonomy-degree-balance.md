# Exceptional readings at prescribed cyclotomic degree ratios

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Fix a positive rational ratio $Y/X$, two positive residue counts $d,e$
with $5\nmid e$, an integer $k\ge 0$, and a lower weight $0\le a<1$.
`DegreeBalance.contrast_ratio` gives two disk experiments with all
orders greater than one. Their cyclotomic degrees, computed at the
least common multiples of their respective orders, have ratio $Y/X$
in that order. Their principal readings agree at $k$ distinct
algebraic irrational weights in $(a,1)$. For each proposed bound, the first experiment admits a word pair
with a larger attained placement minimum and two forced golden
contacts. The second fails the same contact test. The weights are outputs, and
$X=Y$ gives equal degrees. [Lean theorem](../../TDCSG/Continuation/DegreeBalance.lean)

## Arithmetic refinement

`DegreeBalance.factors` realizes $x\varphi(u)=y\varphi(v)$ for any
positive integers $x,y$ with $u,v$ coprime to $F=B!$. Dirichlet's
theorem gives primes $p<q$ with
$p-1=FyH$ and $q-1=FxK$, where $p,q$ are coprime to $FHK$ and
$H,K$ are coprime to $F$. For $p$, use residue $1+Fy$ modulo $F^2y$.
For $q$, use residue $1+Fx$ modulo $F^2xp$, which is admissible
when $p>1+Fx$. The primes can also be taken larger than $F$.
With $u=pK(HK)$ and $v=qH(HK)$, the identities
$\varphi(KHK)=K\varphi(HK)$ and $\varphi(HHK)=H\varphi(HK)$ follow
from $K,H\mid HK$. Both scaled totients are $xyFHK\varphi(HK)$.
[Mathlib's Dirichlet theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html#Nat.forall_exists_prime_gt_and_modEq)

`DegreeBalance.refines_ratio` applies this construction with
$x=X\varphi(n)$ and $y=Y\varphi(m)$ for positive base levels $n,m$.
A cutoff containing $n,m$ lets both totients factor multiplicatively
and preserves all divisibility and coprimality tests through $B$.
`DegreeBalance.refines_family` assigns a positive integer scale $X_i$
to every member of a finite family. The refined levels $N_i$ have a
common value $X_i\varphi(N_i)=T$ above any prescribed lower bound.
Induction multiplies the levels already chosen by one shared factor
coprime to all of them. Ford's work on Sierpiński's conjecture concerns
the exact number of all preimages of a totient. The refinement theorem
imposes arithmetic conditions on selected preimages.
[Lean arithmetic](../../TDCSG/Continuation/DegreeBalanceArithmetic.lean) ·
[Ford, *The number of solutions of* $\varphi(x)=m$](https://arxiv.org/abs/math/9907204)

`DegreeBalance.unbounded_ratio` uses cutoff refinements to keep each
strict comparison in a finite alternating list of principal readings.
The perturbation tends to zero at each sampled weight, since its first
possibly changed coefficient lies beyond the cutoff. Taking crossings
after this refinement gives the ties. `contrast_ratio` imposes the same
constraint on base levels $35d$ and $77e$, which supply the two residue
counts and the opposite divisibility tests at five. The rational degree
of the rotation field at each positive level is its totient.
[Separation synthesis](../../TDCSG/Continuation/SeparationSynthesis.lean) ·
[Rotation-field degree](../../TDCSG/CriticalRadius/QuarticCosets.lean)

## An equal-degree pair

| Disk orders | Level | Cyclotomic degree | Residue count | Golden two contacts |
| --- | ---: | ---: | ---: | --- |
| $(15,7)$ | 105 | 48 | 1 | Yes |
| $(8,13)$ | 104 | 48 | 1 | No |

`DegreeBalance.explicit_signs` computes the reading difference by
inclusion-exclusion on the prime supports $\{3,5,7\}$ and $\{2,13\}$.
For $L_j(r)=r^j/(1-r^j)$ the difference, first row minus second, is

$$
L_2+L_{13}-L_{26}-L_3-L_5-L_7+L_{15}+L_{21}+L_{35}-L_{105}.
$$

Exact rational arithmetic gives a positive value at $4/5$ and a
negative value at $17/20$. `DegreeBalance.explicit_contrast` certifies
an algebraic irrational crossing between them and proves the degree,
residue and contact entries of the table. The
[coefficient certificate](referee-report-degree-balance.md#one-tie-at-equal-degrees)
also gives uniqueness and simplicity in a written argument.
A further test is whether
three levels with prescribed degree ratios can share the same
exceptional weights. [Lean example](../../TDCSG/Continuation/DegreeBalanceExample.lean)

## Fixing the numerical degree

If two levels have degrees at most $D$, the
[Lean review](../../scripts/reviews/DegreeBoundReview.lean) bounds their sum by
$4D^2$. The key inequality $n\le 2\varphi(n)^2$ follows by multiplying
$p\le(p-1)^2$ at every odd prime and accounting separately for two.
Thus any inequivalent pair, including nonprincipal characters, has
fewer than $4D^2$ distinct ties. Moreover each prime power dividing
an allowed level is at most $2D$, so every such level divides $(2D)!$.
The unbounded construction fixes the degree ratio and allows the
degrees themselves to grow. The best growth rate of the maximal
number of ties remains open.

## Replay

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build TDCSG.Continuation
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean scripts/continuation/DegreeBalance.lean
```

The script exercises the public umbrella import and prints the axioms
of the seven declarations. Each lists `propext`, `Classical.choice`
and `Quot.sound`. [Downstream checks](../../scripts/continuation/DegreeBalance.lean)
