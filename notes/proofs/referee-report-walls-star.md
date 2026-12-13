# Referee report on Penrose orbits and bounded edge words

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For either one-sided Penrose set, an affine internal encoding with nonzero
complex multiplier admits a uniform bound on actual disk word lengths for
all edges exactly at $r>R=\sqrt{3+\varphi}$. At equality the orbit of zero is
already infinite, so the countable vertex set can inject into it. The edge
obstruction applies to the affine encoding even when the word can depend on
the entire edge. An arbitrary injection with a common smaller test radius
also requires $r>R$. The sharp result leaves the bounded-edge question for
arbitrary injections at the endpoint open.
[Threshold](../../TDCSG/Walls/StarWalkThreshold.lean) ·
[Article](../walls.md#19-penrose-edge-words-in-one-disk-orbit)

## Proof checks

1. **Normalization and edge density.** The zero kernel of the physical
   projection consists of the constant labels. Doubling the indices
   preserves these labels and takes one projection to the other. Weights
   1 through 4 give a unique normalized lift, and the shifts in the
   middle windows leave the open internal disk of radius $5/4$ inside
   those windows for both sides. The central inscribed radius is
   $\varphi^2/2>5/4$. A dense weight-two slice provides the starts for
   every positive basis step in its open lens. Their weight-three
   endpoints satisfy the other middle test. The positive-step theorem
   covers either orientation of an edge by taking inverse words.
   [Codes](../../TDCSG/Walls/StarCode.lean) ·
   [Lenses](../../TDCSG/Walls/StarCodeLens.lean)
2. **Words at the two seeds.** Above $R$, choose $4\rho<r-R$ and then fix
   a single smaller radius $s$ before choosing a deflation depth. With
   $6\|2E\tau^n\|\le\rho$, each word for a bounded internal difference
   is valid for all the starting coordinates in the prescribed ball and
   hence at every common offset $\|u\|\le\rho$, both side sets, and all
   $r\ge s$. The difference fixes the word at that depth. At $r=11/5$,
   $n=16$, $\rho=1/100$, the bounds used in Lean are $R<54/25$ and
   $15(5/8)^{16}<1/100$. The near-zero construction uses a different
   seed and a finite cover of the ball of radius $1/50$. Every endpoint
   in its pointwise construction lies within $1/20$ of zero. The word
   there may depend on the source and offset, and the edge menu has a
   common smaller test radius than the necklace radius $S$.
   [Uniform ball](../../TDCSG/Walls/StarCodeCloud.lean) ·
   [Finite menu near zero](../../TDCSG/Walls/StarCodeEdges.lean)
3. **Finite exceptions and the critical radius.** Deleting inactive
   letters preserves the actual endpoint and produces an unrestricted
   word valid at the source. Any affine map differing from the requested
   translation agrees with it in at most one point. These exceptions and
   the closed validity domains of the remaining words cover the dense
   source set and therefore its closure. Suppose all the words valid at
   a point outside the first exceptions have a tight test. Pick one such
   test centre. The finite union of the domains from words omitting that
   centre is closed. If it missed the point, a neighborhood would lie
   entirely within the tight closed disk, contrary to the point lying on
   its circle. Hence a second valid word has a tight test at a different
   centre. Distinct equal-radius circles have at most two intersections,
   so finitely many more exceptions suffice. Pulling back under the
   affine homeomorphism and taking a finite union treats all five steps.
   Compactness on the source of each step then supplies one common
   smaller radius, using $6/5<5/4$.
   [Finite covers](../../TDCSG/Walls/StarFiniteCover.lean) ·
   [Compact strictness](../../TDCSG/Walls/StarFinite.lean)
4. **The compact walk.** With $\tau=\varphi-1$ and $0<b<1/100$, use
   $[-1,1]+ib$ and $[0,1]-\zeta^4+ib$. The second segment has norm at
   most $\sqrt{2-\tau}+b<6/5$, by maximizing $t^2-\tau t+1$ at an
   endpoint. Either segment can meet an exceptional point at at most one
   height, leaving a choice of $b$ avoiding the whole finite set. At
   nonpositive phase the step $+e_0$ increments the phase by one. At
   positive phase the steps $-e_2,-e_3$ subtract $\tau$ through the second
   segment. Both completed moves preserve $[-1,1]$ and increase the real
   physical projection by $1$ or $\varphi$. Equal physical and internal
   kernels guarantee distinct internal points. Symmetry and transitivity
   of the orbit give an infinite orbit at the common smaller radius.
   This gives $R\le s<r$. At nonpositive radii each generator is the
   identity. The upper construction provides fixed words by signed
   direction for all actual edges.
   [Walk](../../TDCSG/Walls/StarWalk.lean) ·
   [Threshold](../../TDCSG/Walls/StarWalkThreshold.lean)
5. **The two distances.** A physical unit edge is a single normalized
   coordinate step. A constant label offset would change the weight by a
   multiple of five, and the possible weight discrepancy lies strictly
   between $-5$ and $5$. For the upper bound, the generic pentagrid can
   match a disk covering both vertices and the full unit neighborhood
   of the source. Along the segment between open grid cells, affine
   grid heights stay between endpoint heights. The first cell step
   decreases the coordinate distance by one even if it is represented at
   a closed crossing. Repeating this yields the exact shortest length.
   Parseval and Cauchy–Schwarz give $g^2\le 2D^2+81$ for the shortest graph
   distance $g$ and physical separation $D$. The constant uses an internal
   difference bounded by six and a weight difference bounded by three.
   [Path proof](../../TDCSG/Walls/StarCodePath.lean)
6. **The disk metric.** In an unrestricted word, a phase change by
   $\pm1$ contributes at most $|1-\zeta^2|$ to the internal norm of the
   translation label. In the left-centred frame the translation is
   congruent to $\zeta^j-1$ modulo twice the projection module for phase
   $\zeta^j$. The parity vectors for the two seeds have one and three odd
   entries. A nontrivial cyclic shift can neither fix these parity vectors
   nor complement them. Thus both affine stabilizers are trivial. For a
   coded pair at any nonresonant seed, pre- and post-composing with the
   unrestricted code translations forces the reduced word to be a
   translation. Applying the conjugate embedding sends $\tau$ to
   $-\varphi$ and cancels the long chord, giving $m\ge2\varphi^nD$.
   For the upper bound the lifts of pairs with $D\le3$ have finitely many
   differences across both sides. A two-unit advance toward the target
   followed by a vertex within one unit reduces the remaining distance
   by at least one. Induction on $\lceil D\rceil$ gives a common upper
   bound $B\lceil D\rceil$. The same upper word survives the whole offset
   ball. The lower bound at a shifted seed uses nonresonance there.
   [Affine parity](../../TDCSG/Walls/StarLowerAffine.lean) ·
   [Lower bound](../../TDCSG/Walls/StarLower.lean) ·
   [Metric bounds](../../TDCSG/Walls/StarCodeMetric.lean)

## Independent examples

I reconstructed a word for the positive $e_0$ step at depth 16. Let $a,b$
denote the clockwise turns at $-1,1$, and let $A,B$ denote the respective
inverses. For a word $w$, let $w^{-1}$ reverse its letters and interchange
cases. Put $D_n=2E\tau^n$. The words $F_n(t)$ and $G_n(t)$ translate
$-E+tD_n$ by $D_n$ and $D_{n+1}$ respectively. Take $F_1(t)=\texttt{AABAB}$
for $t\le\tau/2$ and $F_1(t)=\texttt{ababb}$ otherwise, with
$G_1(t)=(\texttt{abaBAB})^{-1}$. The recursive choices are
$$
 F_{n+1}(t)=G_n(\tau t),\qquad
 G_{n+1}(t)=F_n(\tau t)\bigl(G_n(\tau t+1-\tau)\bigr)^{-1}.
$$
The parameter ranges are $0\le t\le\tau$ for $F_n$ and $0\le t\le1$ for
$G_n$. The cutoff $\tau/2$ comes from the first chord word's endpoint
phase $1-\varphi=-1+2\tau\cdot(\tau/2)$. The second recurrence uses
$D_n-D_{n+1}=D_{n+2}$. These are explicit choices using the critical
chord words and their golden deflations.
[Chord words](../../TDCSG/CriticalRadius/Five/Chord.lean) ·
[Pair recurrence](../../TDCSG/Physics/Cloud.lean)

To check $F_{16}(0)$, represent points by integer coefficients of
$1,\zeta,\ldots,\zeta^4$ modulo the all-ones vector. At each letter with
centre $c$, compute $z'=c+\zeta^{\pm1}(z-c)$ with cyclic coefficient
rotation. The sign is minus for lowercase. Compute each squared test
as $(z-c)\overline{(z-c)}$, reducing it to $a+b\varphi$ with
$2\operatorname{Re}(\zeta^j)=(2,\tau,-\varphi,-\varphi,\tau)_j$.
Compare values by the sign of $(2a+b)+b\sqrt{5}$, using squared integer
comparisons when the terms have opposite signs. The reconstructed word
has 5,545 letters, with counts $(1177,1598,1596,1174)$ in the order
$(a,b,A,B)$. Its rotational factor is one and it adds exactly $D_{16}$ to $-E$. Its
largest squared test at $-E$ is exactly $3+\varphi$, attained twice. A
second calculation used four coefficients modulo $1+X+X^2+X^3+X^4$
and recovered displacement $(-1974,3194,-3194,1974)$ and squared norm
$51008172-31524784\varphi$. Each unrestricted prefix is an isometry, so
every test at a coded source with allowed common offset is at most
$R+3\|D_{16}\|+1/100<2.163$. For the last inequality, $R<2149/1000$
and $\|D_{16}\|<11/10000$. The lower bound for any coded unit edge at
depth 16 rounds up to 4,414 turns.

The labels $e_3+e_4$ and $e_0+e_3+e_4$ have internal squared norms
$2-\varphi$ and form this edge on both sides. I independently enumerated
the graph up to twelve edges from $e_3+e_4$ on each side, using label
neighbors and the five pentagon inequalities with the derivative sign
at equality to select the one-sided limit. There are 375 vertices in
each ball. The positive and negative sides have seven and three
neighbors of the initial vertex, respectively. Every computed shortest
walk length matched the integer coordinate distance and satisfied the
physical bounds. The examples check a finite neighborhood and one
explicit fixed direction word. The Lean theorems give the general claims.

## Formal verification

The public [umbrella](../../TDCSG/Walls.lean) exposes all twelve reviewed
modules. With Lean 4.36.0 the `TDCSG` build completed 9,340 jobs. The
reviewed modules built without warnings. The build reported 20 existing
unused-tactic warnings in `CriticalRadius/Eight.lean` and
`CriticalRadius/Twelve.lean`.

| Defining modules | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `StarCode`, `StarCodeCloud`, `StarCodeEdges`, `StarCodeLens` | 39 | 6 | 0 | 0 | 0 |
| `StarCodeMetric`, `StarCodePath` | 8 | 5 | 2 | 4 | 2 |
| `StarFinite`, `StarFiniteCover` | 3 | 0 | 0 | 0 | 0 |
| `StarLower`, `StarLowerAffine` | 9 | 1 | 0 | 0 | 0 |
| `StarWalk`, `StarWalkThreshold` | 3 | 1 | 0 | 0 | 0 |
| Total | 62 | 13 | 2 | 4 | 2 |

All 83 public roots, including the generated declarations for
`PenroseWalk`, matched `#print axioms` and the declarations in the
`leanexport` 3.1.0 stream. The stream contained 27,900 distinct theorem
names, 8,353 definitions, 835 inductive types, 938 constructors, and 837
recursors. Both axiom checks found precisely `propext`, `Classical.choice`
and `Quot.sound`. `leanchecker --from-export` accepted all roots and
dependencies in its empty default kernel environment.

Fourteen fresh examples using only `import TDCSG` checked an arbitrary
injection into the orbit of zero at equality, failure of uniform affine
edge bounds at equality and zero radius, the strict test-radius converse,
uniform offset orbits, a fixed negative-direction word and a positive-edge
bound at $11/5$, coexisting finite and infinite orbits at $11/5$, the
injection and finite menu at $S$, density at the centre
of each lens, the length bound on a unit edge, the exact graph distance and
its physical bounds, and the minimum actual disk-length estimates at all
radii at least $11/5$. The project-wide tests were last run at `8d93f94`. This review checked
the public build, fresh examples, declaration audit and kernel replay.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
with this selector in `WallsRoots.lean`.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.StarCode, `TDCSG.Walls.StarCodeCloud, `TDCSG.Walls.StarCodeEdges,
    `TDCSG.Walls.StarCodeLens, `TDCSG.Walls.StarCodeMetric, `TDCSG.Walls.StarCodePath,
    `TDCSG.Walls.StarFinite, `TDCSG.Walls.StarFiniteCover,
    `TDCSG.Walls.StarLower, `TDCSG.Walls.StarLowerAffine,
    `TDCSG.Walls.StarWalk, `TDCSG.Walls.StarWalkThreshold].contains m
```

Remove the initial `.thmInfo` filter. After checking the defining module
and visibility, print the root with its kind.

```lean
      if selected m then
        let kind := match ci with
          | .thmInfo _ => "THM"
          | .defnInfo _ => "DEF"
          | .inductInfo _ => "IND"
          | .ctorInfo _ => "CTOR"
          | .recInfo _ => "REC"
          | _ => "OTHER"
        IO.println s!"ROOT {m} {n} {kind}"
```

In the [export decoder](referee-report-physics-kernel.md#reproducing-the-replay),
read the `def` and `inductive` records alongside the `thm` and `axiom`
records. Each `inductive` object contains `types`, `ctors` and `recs`
arrays, each with its own declaration name indices. Check each root
against the exported names for its recorded kind. The expected counts
are in the table and the following paragraph.
