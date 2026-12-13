# Referee report on the active core

Eric Vergo and OpenAI GPT-6.3 Astra

Reviewed [ActiveCore.lean](../../TDCSG/Supercritical/ActiveCore.lean)
and [ActiveCoreDensity.lean](../../TDCSG/Supercritical/ActiveCoreDensity.lean)
at `78e8bb7`. I found no defect in the statements or proofs.
The [proof guide](supercritical-active-core.md) describes the same sufficient
range. Write $k=\min(m,n)$. For $k\ge110$ and

$$
r\ge\min\left(1+\frac{110}{k},\sqrt{1+\frac{40000}{k^2}}\right)
$$

every point in the plane has either a finite orbit or an infinite orbit whose
closure is exactly the active core. In this range, membership in the core is
equivalent to infinitude and separately equivalent to having that closure.
The bound is inclusive. Its necessity is left open.

## Mathematical checks

1. The active core consists of the images of the closed overlap under all
   powers of each individual rotation. Each such power acts legally on the
   entire overlap. Its intermediate points stay in its own disk. These images
   form a finite union of compact sets, including for an order of zero, where
   that turn is the identity. At a point reached by a left power, a right
   turn can act only in the overlap. This proves forward invariance with the
   same argument after exchanging sides. Finite periods give inverse invariance.
   Reversing the power that produced a point of the core shows that its orbit
   reaches the overlap.
2. Outside the core, neither a word nor a single power can reach the overlap.
   A seed lying in a disk therefore has precisely its single rotation cycle.
   A seed outside both disks is fixed. The geometric and finite-orbit results
   hold for arbitrary orders and radii. The converse to finiteness outside the
   core needs an additional hypothesis. For instance zero is active at
   tangency and still has a finite orbit.
3. In the common-region transfer, the seed reaches a point whose orbit closure
   contains the whole region. For targets, both orders divide their least
   common multiple. Avoiding every circle with algebraic centre and radius
   $r$ suffices to avoid both rims along the resulting equal-order orbit, hence
   also along the mixed-order orbit. The avoiding targets are dense by the
   Baire category theorem. Each path from one of these targets can use some
   strictly smaller radius, which may depend on the path. This permits reversal
   on the orbit closure. Targets in the open overlap suffice by density. For
   the remaining powers, continuity is applied to the full-plane rotations
   after verifying the path on the open overlap. This avoids assuming
   continuity of a disk rotation at its rim.
4. The linear bound supplies an open central ball and the quadratic bound a
   closed rectangle. Both satisfy the hypotheses of the common-region theorem
   up to radius two. From two onward the core equals the closed union and the
   density result on the union applies. Thus the two implications for closure
   hold even at radius two and for seeds outside the union.

## Direct checks in Lean

Both modules compiled from source into a separate build directory with
`-DautoImplicit=false`. The eleven examples below passed both on the existing
local build and on a direct import of the two fresh modules.

| Inputs | Checked conclusion |
|---|---|
| Arbitrary orders, $r<1$ | Empty active core |
| Arbitrary orders, $r=1$ | Zero active with finite orbit |
| Both orders zero | Core equal to overlap |
| Arbitrary orders, $r=3/2$, seed $-5/4$ | Orbit equal to the full left rotation cycle |
| $(120,121)$, $r=23/12$, seed $-2$ | Outside the overlap, active via 60 left turns, infinite with closure the core |
| $(201,200)$, $r=\sqrt2$, seed $i$ | On both rims, infinite with closure the core |
| $(110,110)$, $r=2$, left centre | Closure equal to the closed union |
| $(110,113)$, $r=3$, seed $9$ | Finite orbit with closure different from the core |
| $(113,110)$, $r=3$, right centre | Closure equal to the closed union |
| Universal infinitude on the overlap | Set of all infinite-orbit seeds equal to the core |
| General sufficient range | Finite orbit or infinite orbit with closure equal to the core for every seed |

At $k=120$ only the linear bound holds in the example. At $k=200$ only the
quadratic bound holds. These two cases test the branches separately at equality.

Lean's `#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound` for the definition and all thirteen public theorems.
The reviewer did not author these two modules, but contributed to their
prerequisite estimates for reaching the central regions. This review used
the compiled dependencies available locally. It does not certify an integrated
build or independent replay of the dependency graph.
