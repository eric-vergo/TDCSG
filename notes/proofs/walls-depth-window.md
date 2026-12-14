# Word depth in one interior fivefold orbit

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Start at zero. The centres are $-1,1$. One letter rotates a closed
disk clockwise through $2\pi/5$ or reverses that turn. Outside the
disk the letter fixes the site. Let $D_N(r)$ contain **every distinct
endpoint** after at most $N$ letters. There is no switch allowance,
scale change or tile test.

Write $\zeta=e^{2\pi i/5}$, $E=\zeta-\zeta^2$, $M=2E\mathbb Z[\zeta]$,
$R=\sqrt{3+\varphi}$ and $x^\star$ for $\zeta\mapsto\zeta^2$.
The [single-seed theorem](physics-single-seed.md) gives exactly the
five classes $A_j=\zeta^j-1+M$ in $|x|<r-R$. A word with idle letters
deleted along the path from zero has unrestricted slope $\zeta^j$
when its endpoint lies in $A_j$. The affine word formula determines
this class, and the residues of
$\zeta^j-1$ modulo $2\mathbb Z[\zeta]$ distinguish the five classes.

## Checked bounds

Let $L_r(x)$ denote the least depth reaching $x$. For every
$0<\rho<r-R$ there is a positive integer $C$ such that throughout
the closed patch $|x|\le\rho$ in all five classes,

$$
\frac{|x^\star|}{|1-\zeta^2|}\le L_r(x)
\le C(\lceil |x^\star|\rceil+1).
$$

The upper witnesses can all pass every test at one smaller radius.
At every radius the lower bound holds globally and distinct endpoints
in $D_N(r)$ have separation at least $|1-\zeta|/(2N)$. For all large
$N$, every site of the patch is within $D/N$ of a translation endpoint
in $D_N(r)$ for a constant $D$. The nearby endpoint may lie just
outside the patch. The number of distinct endpoints **inside** the
patch is bounded above and below by positive multiples of $N^2$.

- [DepthRounding](../../TDCSG/Walls/DepthRounding.lean) proves
  `depth_rounding` and `depth_rounding_pair`.
- [DepthWindow](../../TDCSG/Walls/DepthWindow.lean) gives
  `depthImage_internal_le`, `mem_depthImage_of_internal_le`,
  `strict_depthImage_words`, `depthImage_separation` and
  `depthImage_coverage`.
- [DepthCount](../../TDCSG/Walls/DepthCount.lean) proves
  `depthImage_quadratic` by packing disjoint disks of radius
  $|1-\zeta|/(6N)$ and covering the half-size patch.

For the outer bound delete idle letters, then use the
[affine bound](../../TDCSG/Walls/StarLowerAffine.lean). Subtract
the unique weight-zero lifts of two sites. At the scale
$\varphi^k\le 2N<\varphi^{k+1}$ their internal distance rules out
physical distances below $|1-\zeta|\varphi^{-k}$ by the
[golden minimum](../../TDCSG/Walls/Golden.lean).

For the upper bound, twice any weight-zero projection belongs to $M$.
The [relative density theorem](../../TDCSG/Walls/ModelDensity.lean)
and golden contraction round any physical target to such a point with
error $O(1/t)$ and star norm at most $2t$ for $t\ge1$. This gives
coverage by taking $t=N/(4C)$. For the depth bound itself, first round
the physical target to error $\rho/2$, then exchange the two planes to
round the internal residual with physical disturbance below $\rho/2$.
The combined internal error is bounded by a constant $B$.

If $|x^\star|>B+1$, round the pair
$(x,(B+1)x^\star/|x^\star|)$ to $(d,d^\star)$. The residual $x-d$
lies in the same patch and class, with internal norm reduced by at
least one. Since $|d|\le2\rho$ and $|d^\star|\le2B+1$, only finitely
many steps are possible. Each has one actual translation word valid
on its entire lens by `cyclotomic_lens_zero`. The terminal sites
also form a finite set. Taking a common length bound and unwinding
the recursion gives the claimed estimate. This implements the
balancing directly in the two planes. There is no assumption on the
length of an arbitrary replacement word. The constants are existential.

## The limiting convex body

The following is a written argument, outside the Lean results. Define
$K_r$ as the closed convex hull of limits of $x^\star/N$ with
$N\to\infty$, $x\in D_N(r)\cap M$, $|x|\le\rho$. At every left
continuity point of this nested family the following claims hold
for **each** class and every such patch.

1. The normalized internal coordinates eventually lie in any open
   neighbourhood of $K_r$.
2. For each compact $H\subset\operatorname{int}K_r$, eventually
   every class point $x$ in the patch with $x^\star/N\in H$ lies in
   $D_N(r)$. The quantifier is simultaneous over all these sites.
3. The normalized sets converge in Hausdorff distance to $K_r$.
   This convex body has the symmetries of a regular decagon.
   For $r\ge25/8$ it is exactly a regular decagon.
   [Exact decagon and density](walls-depth-decagon.md)

**Changing patches.** For any smaller positive tolerance, a finite
menu of translations takes each site of the patch within the tolerance
of zero. Indeed $M$ is dense by rounding, the open conditions cover
the compact patch, and each chosen displacement works on its lens.
Both length and star displacement are bounded for this menu. Hence
$K_r$ is independent of the patch size. It is nested by deleting
idle letters before increasing the radius. It lies in the disk of
radius $|1-\zeta^2|$. Paired rounding with internal target $Nv$ gives
a translation point in the patch within bounded star error. The
depth bound puts this point in $D_N(r)$ for all large $N$ if
$C|v|<1$. Thus zero is interior. The support functions in a countable
dense set of directions are monotone in $r$, so outside at most a
countable set $K_r=\overline{\bigcup_{R<s<r}K_s}$.

**Symmetry and outer inclusion.** Negation and complex conjugation
preserve the signed action by swapping centres and reversing the
turn signs respectively. For $R<s<r$, a translation limit at $s$
can be rotated by $\zeta^{2j}$ in the internal plane at $r$. Choose
a fixed strict word at $r$ with motion $f(z)=\zeta^jz+b$ and
$|b|<r-s$ using a small point of $A_j$. Execute $f^{-1}$ from zero,
then a long translation word from $s$, then $f$. To justify the first
step choose $f$ at some fixed $t\in(R,r)$ with
$|b|<\min(t-R,r-t,r-s)/3$. Its reverse is valid at $b$ at $t$ and
hence at zero at $r$. The middle word, after deleting idle letters,
is valid starting at $f^{-1}(0)$ by the margin $r-s$. Take its
displacement arbitrarily small by choosing the patch at $s$ small
enough that the last word starts within $r-t$ of zero. These shifts
use the [word translation estimate](../../TDCSG/Family/ShiftWord.lean).
The resulting translation is rotated as claimed. Left continuity
gives the full symmetry at $r$.

For a limit in class $A_j$ at $r$, use the finite translation menu
at $r$ to put the final endpoint near zero. Append the inverse of
the fixed $f$ above. It passes at $r$ since its start is near $b$,
and the new endpoint is in $M$ with normalized limit multiplied by
$\zeta^{-2j}$. Taking $b$ and the menu tolerance small keeps it in
the patch. The bounded extra length does not change the limit.
Symmetry and compactness now give claim 1.

**Inner inclusion.** Fix $s\in(R,r)$ and $0<\eta<1$. We prove
the filling assertion in class $A_j$ for $\zeta^{2j}(1-\eta)K_s$. Take $\epsilon>0$ with
$2\epsilon<s-R$, $\epsilon<r-s$ and $\rho+\epsilon<r-\epsilon-R$.
From $|y|\le\epsilon$ one can play any translation word valid at zero
at $s$ with displacement at most $\epsilon$. After each such word
use a fixed finite menu on the $2\epsilon$ patch to return within
$\epsilon$ of zero. Let $B$ bound both the length and the internal
norm of each correction.

Given a desired accuracy $\delta$ and a minimum budget $L$, finitely
many translations $d_i$ from the $\epsilon$ patch at $s$, with
budgets $n_i\ge L$, have velocities $d_i^\star/n_i$ whose convex
hull approximates every point of $K_s$ to within $\delta$. This
follows from the definition by taking a finite net and approximating
its members by finite convex combinations. Use the actual active
representatives of these translations. For a target $x\in A_j$ in the patch put $u=\zeta^{-2j}x^\star$.
If $u/N\in(1-\eta)K_s$, choose such a combination with coefficients
$\lambda_i$ for $u/((1-\eta)N)$. Play each prototype
$\lfloor(1-\eta)N\lambda_i/n_i\rfloor$ times in any order, resetting
after each use. The budget so far is at most
$(1-\eta)N+BN/L$. The endpoint $y\in M$ satisfies $|y|\le\epsilon$
and

$$
|u-y^\star|\le \delta N + BN/L + \sum_i |d_i^\star|.
$$

The final motion must send $y$ to $x$ with slope $\zeta^j$.
Its endpoint from zero is then $x-\zeta^j y\in A_j$,
with internal norm bounded by the same right side. The depth bound
on the $\rho+\epsilon$ patch at $r-\epsilon$ supplies an active word
of slope $\zeta^j$ costing at most $C$ times this bound plus $2C$.
Shift its start to $y$ and it ends at $x$ at radius $r$.
First take $\delta$ small and $L$ large so that
$C\delta+(1+C)B/L<\eta$, then take $N$ sufficiently large for the
fixed finite list. This proves the inclusion for
$\zeta^{2j}(1-\eta)K_s$. By left continuity, symmetry at $r$ and
convexity, any compact subset of $\operatorname{int}K_r$ lies in one such
rotated smaller body for $s$ close enough to $r$ and $\eta$ small
enough. Indeed a finite polygon inside the interior can surround
the compact set, and its vertices can be approximated from the
nested union with room to spare. This gives claim 2. For claim 3
apply paired rounding after subtracting a fixed class representative
from the physical and internal targets and use finite nets inside
the body. No conclusion here determines boundary membership or
which rhombs, if any, the orbit selects.

### Continuity from the fivefold all-orbits threshold

The following is also a written proof. Let $S=2\sqrt{4-\sqrt5}$.
For every $r\ge S$, the bodies $K_s$ are Hausdorff continuous at $s=r$,
including from below at $S$. Thus the three limiting-body claims apply
at every $r\ge S$.

Call an active path simple if no nonempty consecutive subword has
identity global motion. A shortest word from zero is active and simple.
On any simple path, each physical site occurs at most five times.
Equal sites with equal prefix slopes have equal prefix affine maps,
so the intervening subword would be an identity.

Fix $r\ge S$. Let $E_r$ be the eight necklace points if $r=S$ and
empty otherwise. Let $F$ be the union of $E_r$ and both full rim
circles at $r$. Every infinite simple active path at $r$ visits $F$
only finitely often. The orbit of its start meets each circle in
finitely many sites, and each site has at most five visits.
[Finite orbit intersections with circles](../../TDCSG/CriticalRadius/OrbitSphere.lean)

For any $\gamma>0$, some radius tolerance $\delta>0$ and integer
$K$ ensure that every simple active path of length at least $K$
at $|s-r|\le\delta$ has a positive prefix of length at most $K$
with at most a $\gamma$ fraction of its pre-letter sites within
$\delta$ of $F$. Otherwise take counterexamples with $K\to\infty$
and $\delta\to0$. Their starting sites are bounded by the first disk
test. Pass to a convergent subsequence of starts and a diagonal
subsequence of signed letters. Each fixed prefix of the limit is
active at $r$ by closedness and simple because the letters eventually
agree. Each positive prefix has at least a $\gamma$ fraction of sites
in $F$, contradicting finite visits. Now take successive such prefixes
until fewer than $K$ letters remain. A path of length $m$ has at most
$\gamma m+K$ tested sites in the $\delta$-neighbourhood of $F$.

Write $G$ for the open union at $r$ with $E_r$ removed. Every site
of an active path at $r$ outside $G$ is in $F$. The same compactness
argument gives a fixed block length and a uniform positive distance
from $G^c$ for some intermediate site in each simple block at
sufficiently nearby radii. Otherwise use arbitrarily long simple
blocks at radii tending to $r$ whose intermediate sites have distance
from $G^c$ tending uniformly to zero. The limit is an infinite simple
path with all intermediate sites in $F$. Choose a smaller central
observation patch whose endpoints have the same positive margin.
This is possible since zero is in $G$ and $r>R$. Cut a path at one
such site per successive block and at its endpoints. The resulting
segments have bounded length and endpoints in a fixed compact
subset of $G$.

For each of the finitely many segment words take its global
isometry and the compact set of starts for which both endpoints
are in that compact subset. The strict endpoint theorem supplies
a representative of the same isometry with positive radius slack
at each start. The spelling also works with some slack near that
start. A finite subcover and the finite list of segment words give
one radius $r_0\in(R,r)$ and a common bound $L$ on replacement
length, with $L\ge1$. Increase $r_0$ within $(R,r)$ if needed so the
observation patch fits inside $|x|<r_0-R$.
[Strict endpoint theorem](../../TDCSG/Continuation/AttainmentExact.lean)

Given $\epsilon>0$ use $\gamma=\epsilon/L$ and reduce $\delta$ so
that $r-\delta>r_0$ and the segment bounds apply. At any
$s\in[r,r+\delta]$ replace just the segments which fail a disk test at
$r-\delta$. Each contains a different pre-letter site within $\delta$
of one of the rims at $r$. Segment endpoint agreement makes all the
replacements composable. The length is at most $(1+\epsilon)m+LK$
and the global motion is preserved. Apply this to shortest paths in
the definition of $K_s$. With budgets $\lceil(1+\epsilon)N+LK\rceil$
at $r-\delta$, each limiting velocity divided by $1+\epsilon$ belongs
to $K_{r-\delta}$. Taking closed convex hulls gives
$$
 K_{r-\delta}\subseteq K_r\subseteq K_s
 \subseteq (1+\epsilon)K_{r-\delta}\qquad (r\le s\le r+\delta).
$$
All bodies lie in the disk of radius $|1-\zeta^2|$. Nesting and these
inclusions therefore give two-sided Hausdorff continuity.

The body is the regular outer decagon at every $r\ge25/8$, and the
outer vertices are absent when $r<\sqrt{16-3\sqrt5}$. The same body
gives the exact leading constant for planar endpoint counts and a
density bound for a whole Penrose tiling in an unfiltered golden zoom.
[Decagon and Penrose density](walls-depth-decagon.md)

## Exact finite test

These are computations, separate from the proofs. At $r=11/5$ take
$\rho=1/25$. At $r=5/2$ take $\rho=1/4$. Breadth-first search
retains all first arrivals, expanding outside the patch as well.
The last column gives the maximum $|x^\star|^2$ in the translation
class inside the patch as $(a,b)$ for $a+b\varphi$. Divide by $N^2$
for squared normalized reach.

| $r$ | $N$ | Global | Patch | Patch in $M$ | Maximum |
| --- | ---: | ---: | ---: | ---: | ---: |
| 11/5 | 89 | 16387 | 5 | 1 | (0, 0) |
| 11/5 | 144 | 48703 | 17 | 1 | (0, 0) |
| 11/5 | 233 | 129227 | 43 | 11 | (23112, 37396) |
| 11/5 | 377 | 341183 | 109 | 21 | (60508, 97904) |
| 11/5 | 610 | 904019 | 273 | 41 | (158412, 256316) |
| 5/2 | 34 | 5043 | 35 | 11 | (492, 796) |
| 5/2 | 55 | 13545 | 103 | 31 | (1780, 2880) |
| 5/2 | 89 | 35991 | 251 | 51 | (4660, 7540) |
| 5/2 | 144 | 95311 | 655 | 131 | (12692, 20536) |
| 5/2 | 233 | 250037 | 1761 | 361 | (33228, 53764) |

Among orbit endpoints, membership in the translation class is equivalent
to all four integral power-basis coefficients being even. Each other
class has a nonzero parity pattern from $\zeta^j-1$.
The squared physical norm $z_0-z_2\varphi$ conjugates to
$(z_0-z_2)+z_2\varphi$. The code uses the
[exact disk tests](../../TDCSG/CriticalRadius/Five/Cyclotomic.lean).
Run the block with `lake env lean`. A next test would compare directional
support and interior holes at consecutive Fibonacci budgets, retaining
the competing fan from the [rhomb study](physics-rhombs.md) at matched
depth and scale. Radial maxima alone cannot distinguish a regular
decagon from a curved window.

<details>
<summary>Reproduction in Lean</summary>

```lean
import TDCSG.CriticalRadius.Five.Cyclotomic
open TDCSG.Five TDCSG.Five.Cyc

deriving instance Hashable for Cyc

def run (p q m : Int) (depths : List Nat) : IO Unit := do
  let o : Cyc := ⟨0,0,0,0⟩
  let mut seen : Std.HashSet Cyc := {o}
  let mut layer := #[o]
  let mut near := 1
  let mut translations := 1
  let mut hi := (0, 0)
  for n in [1:depths.foldl max 0 + 1] do
    let mut next := #[]
    for x in layer do
      for c in [left, right] do
        let d := x - c
        if memCheckAt (p*p) 0 o (q • d) then
          for y in [c + d.mulZeta, c + d.mulZetaInv] do
            if !seen.contains y then
              seen := seen.insert y
              next := next.push y
              if memCheckAt 1 0 o (m • y) then
                near := near + 1
                if [y.c0,y.c1,y.c2,y.c3].all (· % 2 == 0) then
                  translations := translations + 1
                  let z := mul y y.conj
                  let u := (z.c0 - z.c2, z.c2)
                  if nonnegCheck (u.1 - hi.1) (u.2 - hi.2) then hi := u
    layer := next
    if depths.contains n then
      IO.println s!"{n} {seen.size} {near} {translations} {hi}"

#eval run 11 5 25 [89, 144, 233, 377, 610]
#eval run 5 2 4 [34, 55, 89, 144, 233]
```

</details>
