/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.BoxHeightGeometry

/-!
# Integer certificates for four-switch paths

The indices of a path are cumulative within each of the two orders.
Starting with roots `α` and `β`, its successive directions are
`α^i`, `α^i * β^j`, `α^l * β^j`, `α^l * β^r`. Repeating the second
direction twice lets the same test certify a two-switch path.
-/

@[expose] public section

namespace TDCSG.Supercritical.Height.Mixed.Boxes

structure Path where
  i : ℕ
  j : ℕ
  l : ℕ
  r : ℕ
deriving Repr, Inhabited

structure Frame where
  a : ℕ
  b : ℕ
  k : ℕ
  p : Gauss
  q : Gauss

def Gauss.add (u v : Gauss) : Gauss := ⟨u.x + v.x, u.y + v.y⟩

def Gauss.twice (u : Gauss) : Gauss := u.add u

def Frame.dir (F : Frame) (i j : ℕ) : Gauss := (turn F.p F.a i).mul (turn F.q F.b j)

def legal (F : Frame) (c : Cell) (P : Path) : Bool :=
  let e := (F.dir P.i 0).twice
  let f := e.sub (F.dir P.i P.j).twice
  let g := f.add (F.dir P.l P.j).twice
  let h := g.sub (F.dir P.l P.r).twice
  within c e && within c f && within c g && within c h

def gain (F : Frame) (P : Path) : Gauss :=
  let e := F.dir (P.i * F.k) 0
  let f := F.dir (P.i * F.k) (P.j * F.k)
  let g := F.dir (P.l * F.k) (P.j * F.k)
  let h := F.dir (P.l * F.k) (P.r * F.k)
  (f.sub e).add (h.sub g)

def left (u v : Gauss) : Bool := decide (500000000000000000000000000000 ≤ u.x * v.y - u.y * v.x)

def checked (F : Frame) (c : Cell) (P R T : Path) : Bool :=
  legal F c P && legal F c R && legal F c T &&
  left (gain F P) (gain F R) && left (gain F R) (gain F T) && left (gain F T) (gain F P)

/-- The four subcells share their midpoint boundaries. -/
def Cell.child (c : Cell) (right upper : Bool) : Cell :=
  let x := (c.lo + c.hi) / 2
  let t := (c.bot + c.top) / 2
  ⟨if right then x else c.lo, if right then c.hi else x,
   if upper then t else c.bot, if upper then c.top else t⟩

/-- A quadtree of triples of paths. -/
inductive Cover where
  | leaf (P R T : Path)
  | node (ll lu hl hu : Cover)
deriving Repr

def Cover.check (F : Frame) (c : Cell) : Cover → Bool
  | .leaf p q r => checked F c p q r
  | .node ll lu hl hu =>
    ll.check F (c.child false false) && lu.check F (c.child false true) &&
    hl.check F (c.child true false) && hu.check F (c.child true true)

def initial (slope : ℕ) : Cell := ⟨180, 7920, 0, 4 * slope⟩

end TDCSG.Supercritical.Height.Mixed.Boxes
