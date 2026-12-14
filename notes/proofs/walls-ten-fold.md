# A Borel Penrose fold with tenfold spin readout

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $U=U_{10}=\sqrt{34-14\sqrt5}$. For every $r\ge U$ and either one-sided
Penrose tiling, there is a Borel embedding of the plane into the closed
active core. Two images belong to the same disk orbit exactly when they
have the same displacement from the chosen nearest Penrose vertex. The
image is null. The larger saturation of the seed family is Borel, null,
and dense in the active core, and has a Borel spin gauge. If $r>U$ a
single finite menu of actual words transports the directed Penrose
edges of the full chart, with one spelling per displacement. The
closed-endpoint argument below gives a finite menu at $r=U$ whose word
may depend on the source. [Fold and gauge](../../TDCSG/Walls/TenFold.lean)

## Circles and actual orbits

For a countable family of direct isometries $z\mapsto az+b$, choose a
circle inside any prescribed open disk. Choose its centre outside the
countably many fixed centres of nonidentity members. This avoids the
half-turn about the centre, which would preserve the circle. Each
nonidentity map takes the circle to a distinct circle with the same
radius. Delete every intersection with those image circles. The
remaining uncountable Borel set admits a Borel isomorphism from $\mathbb C$.
If a family member maps $e(u)$ to $e(v)$, it is the identity and $u=v$.
[Circle transversal](../../TDCSG/Walls/TenFoldCircle.lean)

Use the family of all affine maps with unit-norm slope and coefficients
algebraic over $\mathbb Q$. It includes the affine effect of every
closed disk word at each seed. Orbit membership is equivalent to
reachability by an active forward frame. Inactive letters can be
omitted and inverse powers can be spelled with forward turns of the
same disk. The rim test is closed throughout. The family is closed
under composing one frame with the inverse of another. Therefore
evaluating a frame at a seed is jointly injective in the frame and
the residual.

The joint evaluation is a Borel embedding. Its range lies in a
countable union of circles. Use the exact frame test to restrict the
domain to the reachable pairs. This requires an admissible arithmetic
frame and an image in the closed active core. The resulting image is
the actual saturation. Inverting joint evaluation gives the residual
and the outgoing slope, with a measurable extension off its range.
All seed orbits are regular since two distinct frames cannot give the
same endpoint, and even one seed orbit is dense in the closed core.
The slope is a spin gauge since slopes multiply under composition.
Its endpoint ratio corrects the two moving-frame components up to the
common phase. [Seed readout](../../TDCSG/Walls/TenFoldOrbit.lean) ·
[Exact frame criterion](supercritical-golden-frame.md) ·
[Doublet decoder](walls-spin-doublet.md)

## The chart and uniform edges

For a vertex $p=P(a)$ use $A(p)=2(\varphi-1)^nP^*(a)$. The common kernel
of the physical and internal projections makes this well defined and
injective on vertices. The bounded Penrose window makes it uniformly
small at large contraction depth. Its values lie in
$L=\langle 2\eta^j:j\ge0\rangle_{\mathbb Z}$. Indeed $\eta^2$ is the
pentagonal generator, and multiplication by $\varphi-1$ sends $L$ to
itself by the long-step identity and subtraction.

Write $p(x)$ for the Borel nearest-vertex selector and $u=x-p(x)$.
The fold is $e(u)+A(p(x))$. Both endpoints of the translation by
$A(p(x))$ are in the active core, so the exact criterion realizes it
already at $r=U$. It has slope one. Reading its orbit gives $u$, and
injectivity of $A$ then gives $p(x)$. The countable vertex set makes
the chart assignment measurable, and the Borel injection theorem
gives a Borel inverse. The saturation of the selected image is Borel
as well. It consists of the sites whose readout residual occurs under
nearest-vertex selection. The gauge reads the exact site on this null
saturation. On the full core the pixel theorem gives a failure for
countable position records on almost every point.
[Nearest address](walls-plane-fold.md) · [Pixel bounds](walls-spin-resolution.md)

For $r>U$, choose $0<\epsilon<U-1$ with $U+\epsilon<r$. The seed and
vertex code both have norm less than $\epsilon/2$. Each directed
Penrose edge gives one of ten signed coded displacements $d$ with
$|d|<\epsilon$. The frame criterion at $U$ supplies a word for translation
by $d$ from zero. The word cost is 1-Lipschitz in the starting point by
prefix isometry. The same spelling is therefore strictly valid for
all chart sources at $r$. One spelling for each coded displacement
works over the entire chart. The maximum length of the finite menu
bounds turns per edge. For the selected fold the word applies when
both selected addresses form the directed edge and their residuals
agree. The unrestricted chart claim uses a common residual at the two
vertices and does not entail transport under an arbitrary plane shift.
[Contraction and word clearance](../../TDCSG/Walls/TenFoldEdges.lean)

## A finite closed menu at the endpoint

The following length count is a written consequence of the bridge
routes. The Lean fold currently certifies the common spelling per
displacement above $U$ and individual translations at $U$.

Choose the fold in a small enough ball about zero that both physical
endpoints $z,z'$ on any coded edge satisfy
$|\varphi z|,|\varphi z'|<1/4$. Use contraction depth $n\ge1$, and put
$\tau=\varphi-1=\varphi^{-1}$. In the right-centre chart their offsets
$v=\varphi(z-1)$ and $w=\varphi(z'-1)$ lie within $1/4$ of $-\varphi$.
Set $R=\varphi U=2\sqrt{4-\sqrt5}$. Their coded difference in this
chart is $2\tau^{n-1}\eta^j$ for some $j$ modulo ten, since the
unscaled difference is $2\tau^n\eta^j$. The pentagon through either
offset shows it is active in the radius-$R$ ball.
[Fixed-depth code](../../TDCSG/Walls/TenFoldEdges.lean) ·
[Pentagon](../../TDCSG/Supercritical/GoldenOrbit.lean)

A legal step of length $2\tau^m$, with $m\ge1$, expands into at most
six legal steps of length $2\tau^{m-1}$. Enlarge the coordinates and
the ball radius by $\varphi^m$. The endpoints now form a short edge of
length two. All vertices in the enlarged ball are active because
$\varphi^m R\ge 2\varphi$. Apply the six-edge bridge and divide its long
steps by $\varphi^m$. Iterate to get at most $6^m$ length-two steps in
the original ball. For a length-two step between active vertices use
the same bridge there. An inactive vertex has ten active short
neighbours, on one cycle of long edges. Two successive short steps
through such a vertex can be replaced by at most nine long edges on
that cycle. As the path starts and ends at active vertices and no two
inactive vertices are short neighbours, these replacements give at
most $9\cdot6^{n-1}$ long edges in the original ball.
[Six-route bound](supercritical-golden-bridge.md) ·
[Deflation and the cycle](supercritical-golden-deflation.md)

A long edge switches disk centres with linear coefficient one. Both
turns in the switch use closed disk tests. Spelling the two opposite
powers using exponents modulo ten costs at most ten turns in total.
Start at the right centre and, if the long walk makes an odd number
of switches, append the five-edge pentagon at $w$. This returns to
the right centre without changing the offset or the slope. The
concatenation is the translation from $z$ to $z'$. In particular
$10(9\cdot6^{n-1}+5)$ bounds the number of letters for every coded
edge and every common residual. There are finitely many words of
bounded length. Their valid regions can touch the rim, and the choice
of word within this menu may depend on the source. The single common
spelling per displacement from the strict-margin Lean theorem uses
$r>U$. [Switch proof](supercritical-golden-frame.md)

## A strict patch at a common smaller radius

The finite closed menu argument applies to a fixed displacement
$2\tau^j\eta^i$ throughout an open ball whenever the source and target
stay close enough to zero. Each spelling has a finite intersection of
closed prefix disks as its validity region. If an open set is covered
by a finite such menu, any point in that set with no strict spelling
must be on at least two distinct prefix circles. Otherwise every word
valid there has the same contact disk. A slight outward perturbation
violates that disk, and all words invalid at the point remain invalid
near it. This would contradict the cover. Since there are finitely
many prefix circles, their pairwise intersections leave only finitely
many possible sources without a strict spelling.

Take $v=2\tau^m$ and $w=\eta v$ for large $m$, and place a half-open
parallelogram $Q$ with sides $v,w$ close to zero. Rotate each normalized
coordinate independently by $\tau$ modulo one. The physical translation
vectors are $\tau v,(\tau-1)v,\tau w,(\tau-1)w$. They are all fixed-depth
steps since $\tau-1=-\tau^2$ and $-1=\eta^5$. Choose $m$ large enough that
the closed covers for these four vectors apply in open neighbourhoods
of all sources in $Q$. Use the actual wrapped displacement at each
seam. The strict translation graph then differs from the full graph
by at most finitely many edges. Traversing a valid strict edge in
reverse uses the inverse word, which stays strict.

The full graph in each torus orbit is the square lattice $\mathbb Z^2$
because $\tau$ is irrational. Its vertices are exactly the intersection
of $Q$ with one coset of $L=2\mathbb Z[\eta]$. To see this, use
$\tau=\eta+\eta^{-1}-1$, $\tau^2=1-\tau$ and
$\eta^2=(1+\tau)\eta-1$. These give the integral basis
$1,\tau,\eta,\tau\eta$. The basis elements are independent since
$\tau$ is irrational and $\eta$ is nonreal. The factor $\tau^m$ is a
unit, so reduction modulo the side vectors gives exactly two
independent rotations by $\tau$. For each orbit affected by deleted
edges, the lattice exterior of a box around the damaged edges is
connected. All but finitely many vertices are in one component.
Avoid the union of the finitely many excluded sites by choosing an
open ball $B_0$ inside $Q$. Every two points of $B_0$ whose difference
belongs to $L$ are now joined by a strict word at $U$ whose global
affine action is their translation.

Choose **new**, smaller golden side vectors and a half-open
parallelogram $Q'$ with closure in $B_0$. Each of its four torus
step vectors $d$ has a compact lens
$K_d=\overline{Q'}\cap(\overline{Q'}-d)$. Every source in $K_d$ has
both endpoints in $B_0$, so the strict word domains cover $K_d$.
Choose finitely many by compactness. The minimum of those word costs
is continuous and attains a maximum strictly below $U$ on each
nonempty lens. Taking the maximum over the four lenses and increasing
it slightly gives one radius $r_*<U$ for all four strict menus.
Any two points in $Q'$ differing by an element of $L$ can therefore
be joined by strict translations at this common radius.

Place the seed circle and all the contracted chart sites in a closed
ball inside the interior of $Q'$. The chart-to-seed translations work
there at $r_*$ by the local module criterion. For each coded Penrose
edge, a fixed torus displacement in the two integer directions
suffices for all sources, although the spelling of each generator can
vary along the path. This gives a uniform finite strict menu for the
chart even below $U$. The generic circle still separates the seed
orbits and determines the slope. Its actual saturation remains Borel
by taking the countable union of the images of the seed range on each
word's Borel validity region. The argument gives local transport and
readout below $U$. Density in the whole active core there is a separate
question. The strict patch and its uniform radius are written results.
