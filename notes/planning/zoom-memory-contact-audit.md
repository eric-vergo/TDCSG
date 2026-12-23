# A sharp loss radius from a deleted decagon vertex

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Private working appendix to [§4](research-map.md). Use the full translated
occupation strings there, crop radius $L$ around zero, sufficiently large
fixed hardware factor $C$, fixed logical dimension $k\ge2$ and one
known erased disk with arbitrary center. For the exact fivefold zoom
at $r\ge200$ on the [class-preserving period](../proofs/walls-zoom-boundary.md)
with $\lambda=2(2+\tau)/\sqrt5$, put
$$
 s_*=\tau |D|,\qquad D=1-\zeta,\quad \tau=\varphi^{-1}.
$$
The optimal worst half diamond error, allowing mixed encoders, has orders
$$
 \begin{cases}
  L^{-4} & 0\le s<s_*,\\
  (1+s)^2/L^2 & s_*\le s\le L.
 \end{cases}
$$
The constants may depend on $k$ and the fixed model. This is a written
argument with a finite exact arithmetic check. The result concerns a
uniform code against every disk, without an address register. It does
not rule out inference of individual boundary rows with extra side
information.

## The witness

Use $q=x/D$ coordinates, so physical radii in this chart are divided
by $|D|$. Candidate points have coefficients in the basis
$1,\zeta,\zeta^2,\zeta^3$ with parity masks $0,1,3,7,15$. The internal
decagon $W/D^\star$ has vertices $\pm2\zeta^j$. The negative conjugate
budget includes every candidate contact except the preimages
$\pm A$ of $\pm2\zeta^4$. Test
$$
 A=2\zeta^2,\quad B=A-1,\quad F=A-\zeta^4,\quad G=2\varphi\zeta^2.
$$
All four have distance $\tau$ from $(1+\varphi)\zeta^2$. Their coarse
classes are $0,1,4,0$. The stars of $B,F$ lie on the adjacent sides
through $A^\star$, each one unit from the vertex on a side of length
$2\tau$. Also $G^\star=-2\tau\zeta^4$ is interior. Read the pattern
$0111$.

Suppose it occurs after translation by $t$. Occupied $G+t$ makes
$A+t$ a candidate since $G-A\in2O$. Write $w=(A+t)^\star$. Then
$w-1,w-\zeta^3$ are in the decagon. At each outward side normal at
least one of $1,\zeta^3$ has nonpositive projection. In degrees the
positive semicircles overlap only in $(270,306)$, between consecutive
normals. Thus $w$ satisfies every closed support inequality. Absence
forces $w=\pm A^\star$. At $-A^\star$, subtracting one violates the
radial support there, leaving just $t=0$ by injectivity. The guard
$G$ removes a possible mismatch of affine classes.

For a crop row $x$ translate the four physical tests by $-x$.
All fit inside the hardware disk for large $L$. An offset outside
the alphabet is identically zero on the source, so it requires no
qubit. Each row is a singleton of the erased string when its witness
is lost. For $s\ge2s_*$ cover the crop by $O((L/s)^2)$ balls of radius
$s-s_*$. One disk contains all witnesses for the rows in each such
ball. For smaller $s\ge s_*$ take individual rows. Some disk isolates
total probability $\gtrsim(1+s)^2/L^2$ on the encoded maximally mixed
input. Each isolated branch has rank at most one after Kraus refinement,
hence loses at least $1-1/k$ of its normalized Bell overlap. This gives
the lower bound even for a mixed encoder. The unweighted tangent
clusters of §4 give the matching upper bound.

## Every smaller disk has open realizations

Fix one row and one disk of physical radius below $s_*$. In the $q$
plane the corresponding tests on the whole source lie in a disk of
radius below $\tau$. Within a fixed center class a noncandidate remains
a noncandidate under translation by $2O$. Strict decisions persist
locally since only finitely many tests occur. For candidate contacts
we seek one infinitesimal internal displacement carrying every present
contact into the strict interior and every absent one strictly outside.
If it exists, a whole open cone works. Small vectors in $(2O)^\star$
then realize the pattern repeatedly. The construction uses center rows
strictly inside the window, so no additional center test constrains
the displacement.

All candidate contacts have the form
$$
 q=\pm\zeta^j[(1-\zeta^4)+(1+\zeta^4)u],
 \qquad u=a+b\varphi,\qquad |u'|\le1.
$$
Indeed the star segment joins $2\zeta^{2j}$ and $-2\zeta^{2j+3}$ up
to sign. Division by $1+\zeta^4$ preserves integrality since its norm
is one, and a real cyclotomic integer lies in $\mathbb Z[\varphi]$.
The physical supporting lines of this parametrization are at distance
$|D|$ from zero since $1-\zeta^4$ and $1+\zeta^4$ are perpendicular.

If only parallel lines occur, the opposite pair has separation
$2|D|>2\tau$. Thus even arbitrarily far up a tangent there is only
one side to consider. Corners count both of their incident lines.
All single-side contacts move strictly inward together. With two
nonparallel lines, the angle between unoriented lines is at least
$\pi/5$. A disk center $z$ meeting both has
$|z|\sin(\pi/10)\le |D|+\tau$. Hence all its contacts satisfy
$$
 |q|\le (|D|+\tau)/\sin(\pi/10)+\tau<13/2.
$$
Then $|u|\le13/(2\varphi)$ and $|b|\le(|u|+1)/\sqrt5<3$,
$|a|\le1+\tau |b|<3$. The integer ranges below have slack.

Connect contacts at distance strictly below $2\tau$. Every set in
the disk is a clique. Normals in units of $\pi/10$ are $8j+1$ plus
ten for a negative sign, modulo twenty. Testing the ten odd directions
suffices since the separating tangents have even indices. For included
contacts all active projections must be negative. At the two deleted
vertices at least one must be positive. The check finds 22 points,
20 edges, four triangles and no four-cliques. Every edge allows a
direction. The two triangles with no direction are precisely
$\pm\{A,B,F\}$. Each has side lengths $1,1,|D|$ and is acute, so
its smallest enclosing disk is its circumdisk of radius $\tau$.
Neither fits below threshold. This rules out a separate regime due
to patterns confined to a line in this example.

## Why the constants are uniform

Use the weighted tangent clusters of §4 in one class on a smaller
internal ball strictly inside the window. Discard erased offsets of
the wrong class and those never occupied. Any two remaining offsets
differ by a lattice vector of physical length at most $2s_*$ and
bounded star length. There are only finitely many such differences,
hence finitely many arrangements of the translated decagons and
their deleted vertices up to a common translation, including sublists
at the hardware rim. On each fixed arrangement an occurring pattern
at a contact extends into an adjacent open cell by the preceding test.
There are finitely many cells. The bounded cells of interest may
also be obtained by cutting off the arrangement in a box enclosing
all its vertices and windows with a fixed margin. Each full-dimensional
cell contains a ball of positive radius. Convexity gives a cone of
uniform aperture and height from any point of its closure toward that
ball. The finite minimum works across all disk locations.

Away from intersections of nonparallel lines, changing one tangent
digit preserves the entire pattern. Thus only boundedly many clusters
can contribute to any histogram discrepancy. At greatest contributing
base depth $d$ in the smaller ball the discrepancy is $O_k(d^2/L^2)$.
For $d$ above a sufficiently large constant times $1/L$, the cone
gives a subball of radius $\gtrsim d$ within that same outcome,
at depth $\gtrsim d$. Its mesh points with whole clusters inside
supply probability $\gtrsim_k d^4$ to each letter. Taking square roots
and squaring the difference costs $O_k(L^{-4})$. For smaller $d$
the discrepancy alone suffices. The number of patterns is bounded
independently of the location. The histogram decoder and the one-site
inversion lower bound therefore give the claimed order uniformly up
to the strict threshold.

## One extra letter moves the threshold downward

At depth $\lfloor T\lambda\rfloor+1$ the two deleted corners
return. With this closed window the same two orders hold with
the smaller threshold
$$
 s_+=|D|(9-5\varphi)/\sqrt{29-16\varphi}.
$$
Use three positive tests at
$A,\,P=\zeta-1,\,Q=\zeta^3-\zeta^4$ in the same chart.
Their active normals in degrees are $270,306$ at $A$, $162$ at
$P$ and $54$ at $Q$. Since the largest circular gap is $108$
degrees, any nonzero internal translation violates a support.
Their three squared distances are
$|A-P|^2=|A-Q|^2=9-5\varphi$ and $|P-Q|^2=7-4\varphi$.
This acute triangle has circumradius $s_+/|D|<\tau$.
In the same graph all pairs still admit open realizations.
Exactly the two triangles $\pm\{A,P,Q\}$ fail, proving sharpness
by the same cone and cluster argument. For unshifted depth this
smaller positive witness fails because $A$ is absent.

## Reproducible finite check

Use the Lean release in the checkout with the two imported modules
built. Extract the following block into a private Lean file and run it
with `lake env lean --run` followed by that path. This uses the
[cyclotomic integer tests](../../TDCSG/CriticalRadius/Five/Cyclotomic.lean)
and the class convention of [GoldenLocal](../../scripts/walls/GoldenLocal.lean).
The squared-distance tuple $(a,0,b,b)$ represents $a-b\varphi$.
In particular the witness distances squared are $2-\varphi=\tau^2$,
and the strict edge test removes equality at $8-4\varphi$.
The output uses integer operations throughout. The computation
is executable evidence, without a kernel proof of the enumeration.

```lean
/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.GoldenLocalRadius
import TDCSG.Walls.PenroseDefect

open Set Metric TDCSG.Five TDCSG.Five.Label TDCSG.Five.GoldenPair
open TDCSG.Five.GoldenCorrelation TDCSG.Five.GoldenLocal

namespace ZoomMemoryCheck

open Cyc

def origin : Cyc := ⟨0, 0, 0, 0⟩

/-- In coordinates q = x/(1-ζ), the five classes are binary prefixes of ones. -/
def coarse (q : Cyc) : Nat :=
  let mask := (q.c0 % 2 + 2 * (q.c1 % 2) + 4 * (q.c2 % 2) + 8 * (q.c3 % 2)).toNat
  [0, 1, 3, 7, 15].idxOf mask

structure Site where
  pt : Cyc
  normals : List Nat

instance : Inhabited Site := ⟨⟨origin,[]⟩⟩

def contacts : Array Site := Id.run do
  let mut d := right - right.mulZetaInv
  let mut t := right + right.mulZetaInv
  let mut pts : Array Site := #[]
  for j in [:5] do
    for b in [-5,-4,-3,-2,-1,0,1,2,3,4,5] do
      for a in [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6] do
        if nonnegCheck (1+a+b) (-b) && nonnegCheck (1-a-b) b then
          for m in [0,1] do
            let q := (if m == 0 then (1 : Int) else (-1)) • (d + linePt t a b)
            if coarse q < 5 && memCheckAt 169 0 origin ((2 : Int) • q) then
              let n := (8*j+1+10*m)%20
              if let some ix := pts.findIdx? (fun x ↦ x.pt == q) then
                pts := pts.modify ix fun p ↦ { p with normals := n :: p.normals }
              else
                pts := pts.push ⟨q,[n]⟩
    t := t.mulZeta
    d := d.mulZeta
  return pts

def edge (a b : Site) : Bool :=
  let x := a.pt - b.pt
  let y := mul x (Cyc.conj x)
  memCheckAt 8 (-4) a.pt b.pt && !(y.c0 == 8 && y.c2 == 4)

def cut : Cyc := (2 : Int) • right.mulZeta.mulZeta

def directions (sites : List Site) : List Nat :=
  (List.range 10).filter fun j ↦
    sites.all fun s ↦
      let hole := s.pt == cut || s.pt == origin - cut
      let inside := s.normals.all fun n ↦
        let r := (21+2*j-n)%20
        5 < r && r < 15
      inside != hole

def graph : IO Unit := do
  let xs := contacts
  let mut e := 0
  let mut t := 0
  let mut q := 0
  for i in [:xs.size] do
    let a := xs[i]!
    for j in [0:i] do
      let b := xs[j]!
      if !edge a b then continue
      e := e+1
      if (directions [a,b]).isEmpty then IO.println "bad pair"
      for k in [0:j] do
        let c := xs[k]!
        if !edge a c || !edge b c then continue
        t := t+1
        IO.println s!"triangle {(directions [a,b,c])}"
        if (directions [a,b,c]).isEmpty then
          for p in [a,b,c] do
            IO.println s!"{p.pt.c0},{p.pt.c1},{p.pt.c2},{p.pt.c3}"
        for l in [0:k] do
          let f := xs[l]!
          if edge a f && edge b f && edge c f then q := q + 1
  IO.println s!"counts {xs.size} {e} {t} {q}"

def witness : IO Unit := do
  let z := right.mulZeta.mulZeta
  let center := linePt z 1 1
  let guardPt := linePt z 0 2
  for x in [cut, cut - right, cut - right.mulZetaInv, guardPt] do
    let d := x - center
    let y := mul d (Cyc.conj d)
    IO.println s!"witness {coarse x} {y.c0} {y.c1} {y.c2} {y.c3}"

end ZoomMemoryCheck

def main : IO Unit := do
  ZoomMemoryCheck.witness
  ZoomMemoryCheck.graph
```

The two nonempty lists give indices $j$ for directions $(2j+1)\pi/10$.
The empty lists are followed by the coordinates of their three points.

```text
witness 0 2 0 1 1
witness 1 2 0 1 1
witness 4 2 0 1 1
witness 0 2 0 1 1
triangle []
1,0,-2,0
-1,-1,-3,-1
0,0,-2,0
triangle []
-1,0,2,0
1,1,3,1
0,0,2,0
triangle [2, 3]
triangle [7, 8]
counts 22 20 4 0
```

For the extra letter replace the whole `let hole :=` line by
`let hole := false`, leaving the graph unchanged. The same
witness distance rows are followed by

```text
triangle [6, 7, 8, 9]
triangle [1, 2, 3, 4]
triangle []
-1,-1,-1,-2
0,0,-2,0
1,-1,0,0
triangle []
1,1,1,2
0,0,2,0
-1,1,0,0
counts 22 20 4 0
```
