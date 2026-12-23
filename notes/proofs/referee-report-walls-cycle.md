# Referee report on the uncolored four-phase wall cycle

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At every positive rational scale, the full observable center pattern has
four limits in the fixed normalized plane. One closed observation disk
distinguishes them in all sufficiently late finite patterns, at any positive
physical radii. Each phase is aperiodic, Delone and Meyer. At nonintegral
scales all four patches on any prescribed disk have a relatively dense
common set of return shifts. At integral scales each phase has a patch
whose only return is the zero shift.

## Scope and mathematical checks

I reviewed the changes from revision 714503d through 58ea6e6 covering
the three phase modules and the plate generator. The center classification
uses at most $2m_k$ switches with $m_k=\lfloor pF_{k+2}/q\rfloor$.
All statements about four distinct limits require $p,q>0$. Local
stabilization also applies to $p=0$ with $q>0$. [Earlier even-budget and left-window review](referee-report-walls-decagon.md)

1. **Right reindexing.** For $\Omega=(4,-1,-1,-1,-1)$, physical projection
   gives $P(\Omega)=5$. A right label $a$ lifts to
   $b=T^{-k}(\Omega-5a)$. The coefficient sum of $b$ is zero, its physical
   projection is $5z$, and its budget is $L(T^kb-\Omega)\le10m_k$.
   Multiplication of the common residue by three under $I+T$ gives
   $-3^k$ modulo five. Multiplication by two under $T$ inverts this
   change of residue, making the reverse lift integral. The four nonzero
   classes and the zero class are disjoint also after physical projection
   by injectivity on weight-zero labels. [Coset proof](walls-coset.md) · [Lean](../../TDCSG/Walls/Coset.lean)
2. **Boundary and stabilization.** For the positive residual index set
   $A$, put $u=\sum_{j\in A}b_j$ and $v=\sum_{j\in A}(Tb)_j$.
   Boundary equality forces $2u+v=0$ by comparing the independent
   coefficients of $1$ and $\varphi$. Modulo five this gives
   $4|A|(-3^k)=0$, impossible for $1\le |A|\le4$. The offset and floor
   perturb the scaled cost numerator by at most $18q$. Dividing by
   $F_k$ gives eventual agreement for each label. The internal bound
   includes both the finite and limiting candidates. Together with the
   closed observation disk this leaves finitely many labels, yielding
   one threshold uniform in the physical radius. [Local stabilization in Lean](../../TDCSG/Walls/CycleLimit.lean)
3. **Distinctness and inversion.** Applying powers of $T^{-4}$ shrinks
   the gauge while preserving the phase class, giving one interior
   right point per phase at every positive scale. Choosing one point
   from each class gives one disk witnessing all pairwise differences.
   The intersection of two different limits is precisely the left
   window. Negation preserves the gauge and sends a right residue to the
   residue two phases later. [Phase geometry](walls-phases.md)
4. **Common returns and integral obstruction.** Left translations lift
   to addition of $5a$ in the scaled right labels. This preserves the
   residue and gives the same return test in all four phases. The
   finite search for small internal translations includes labels for
   points accepted after translation, so the criterion preserves
   absences as well as presences. At integer scale $n$, the five
   oriented offsets in the left component dilate to the corresponding
   offsets at scale $5n$. Their unique occurrence in the larger left
   window forces a zero shift even when the original test uses the
   full uncolored phase. Dilation also gives uniform difference-set
   separation. If a nonzero period existed, its multiples from the origin
   would remain in the phase. The internal projection is injective on
   weight-zero labels, so the lifted multiples would have unbounded
   internal norm, contradicting the window bound.
   [Common returns and model-set properties in Lean](../../TDCSG/Walls/CycleGeometry.lean)

## Formal verification

The [public umbrella](../../TDCSG/Walls.lean) exposes all three modules.
`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG` passed 9,152
jobs. There were no wall warnings. The build replayed 20 existing unused
tactic warnings in `CriticalRadius/Eight.lean` and
`CriticalRadius/Twelve.lean`. The review covers the three phase modules
and excludes the separate observer work.

| Module | Named public theorems | Public theorem records |
| --- | ---: | ---: |
| `Coset` | 14 | 16 |
| `CycleLimit` | 6 | 9 |
| `CycleGeometry` | 17 | 18 |
| Total | 37 | 43 |

Using Lean 4.36.0 I selected these three defining modules in the
[wall root inventory](referee-report-walls-orbit.md#reproducing-the-replay).
The counts include generated equations in the public theorem records.
Each of the 43 records had a matching `#print axioms` result. The
[export decoder](referee-report-physics-kernel.md) found all 43 roots
among 15,246 distinct exported theorem names. The only axioms in both
checks were `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted the export in an empty default
kernel environment.

Six fresh examples with only `import TDCSG` checked the scale-$3/2$
local limit, equality of phases indexed by `Fin 4` exactly at coinciding
indices, both opposite-phase inversions at unit scale, common returns
at the unreduced scale $6/4$, nonrepetition at $6/3$, and finite-patch
detection at unit scale with independently chosen physical radii.

## Plate reproduction

I ran `lean --run scripts/plates/WallPlates.lean` with the pinned toolchain
and compared all five regenerated SVGs against the tracked files.
Each comparison was byte-identical. I rendered the regenerated fifth
plate with `rsvg-convert` and checked all four fields, the witness table
and the threshold annotation in the rendered image. [Plate and reproduction commands](../figures/walls/README.md#5-four-limits-in-one-color)

A separate enumeration used integer comparisons in $\mathbb Z[\tau]$
for both squared projection bounds and the gauge. It enumerated the
fifth coordinate from the other four and used direct iteration of $T$
for the finite budgets. At unit scale and radius six it found
186, 181, 186 and 181 points, of which 101 are common. It checked
the pairwise intersections, both inversion pairs and the four exclusive
witnesses $1,\varphi,-1,-\varphi$. The same enumeration found two extra
points at stage six and exact agreement at stages 7 through 31.
For the infinite tail, two consecutive Fibonacci ratios bound all
future ratios. On each residue subsequence the signed offset divided
by $F_k$ stays between its initial value and zero. I checked the
generator's corner test against this rectangle. Convexity certifies
acceptance and a fixed choice of residual signs certifies rejection.
