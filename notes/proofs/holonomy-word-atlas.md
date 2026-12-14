# One algebra and two disk turns for every path

Eric Vergo and OpenAI GPT-6.3 Astra

Fix the algebra of restrictions to the closed unit disk of functions
analytic on a neighbourhood of that disk. Fix the clockwise turns by
$2\pi/10$ about $-1,1$ at radius $2$. A finite collection of patches
using this one algebra, with changes of coordinates by positive words
in the two turns, characterizes the entire graph of analytic continuation
along any continuous complex path.

[The existence theorem](../../TDCSG/Continuation/WordAtlas.lean)
is `exists_universalWordChart` in `TDCSG.Continuation.AnalyticPath`.
The order of choices matters.

1. Choose one residue chart $D$ for **all** paths. Its interior disk
   is $B(0,1)$ and the nonunit translates of its coordinate recover
   $\overline B(0,1)$.
2. Given a path $\gamma$, choose one positive integer $N$ with
   $|\gamma(t)/N|<1/2$ for all times. The integer works for **all**
   prescribed endpoint germs.
3. For any lift between those germs, every sufficiently small positive
   $\delta$ works. A single $\delta\le 1/8$ serves **all** patches
   in the atlas. Conversely a successful test at any allowed scale
   and radius gives a lift.

The tests `lift_iff_wordTransport`, `mem_domain_iff_wordTransport` and
`continuation_iff_wordTransport` give the lift relation, its domain and
the graph of the path algebra isomorphism.

## The test

The [data](../../TDCSG/Continuation/WordAtlasBasic.lean) use the
[algebraic chart axioms](holonomy-residue.md#a-local-algebra-test).
For $|v|<1$, write $\chi_v(a)$ for the unique scalar $w$ such that
$Z-v$ divides $a-w$. A patch consists of an open time set $U_i$,
one algebra element $a_i$ and a positive word $W_i$ valid from zero at
$7/4$ whose unrestricted affine map is $u\mapsto u+c_i$.

Use physical displacement $u_i(z)=z/N-c_i$ and normalized disk
coordinate $v_i(z)=u_i(z)/\delta$. Require a finite cover of time with
$|u_i(\gamma(t))|<\delta$ for $t\in U_i$. Read
$F_i(z)=\chi_{v_i(z)}(a_i)$ on the corresponding open disk.

For every simultaneous pair $U_i\cap U_j\ne\varnothing$, require on
the entire lens $|u_i(z)|,|u_j(z)|<\delta$ that

$$
 F_i(z)=\chi_{T_{ij}(u_i(z))/\delta}(a_j),
 \qquad T_{ij}=W_j^{-1}\circ W_i .
$$

The code uses the **actual disk permutations** in this formula, applying
$W_i$ first. Replace each inverse by nine positive turns in reverse letter
order. Every patch active at either endpoint must give the entire prescribed
germ there. No analytic hypothesis on the patch elements enters this test.

## Why the words work

[Tenfold translations](../../TDCSG/Walls/PhaseSeparationTen.lean)
from zero at $7/4$ have endpoints dense in the overlap. The threshold
is below $1.7$, and the overlap contains $B(0,1/2)$. The affine frame
has slope one. Expanding inverse letters preserves the affine action
and the validity bound because turns preserve distance from their centre.

For $|u|\le1/8$ every intermediate distance increases by at most $1/8$
from its value at seed zero. All letters therefore cost at most
$7/4+1/8=15/8<2$. If $|u+c_i-c_j|\le1/8$ as well, the second word can
be retraced from the common endpoint $u+c_i$ with the same bound.
Thus `WordTranslation.strict_change` gives
$T_{ij}(u)=u+c_i-c_j$ on the **closed** lens. In particular the test
compares $F_i$ and $F_j$ on the open intersection.

## Why every lift has such an atlas

Start with the [finite residue cover](holonomy-residue.md#getting-charts-and-gluing-them)
of a lift. Write its patches as $(U,B,F)$. Cover the compact graph
$t\mapsto(t,\gamma(t)/N)$ by the open sets
$U\times\{w:Nw\in B\}$. A Lebesgue number $\rho>0$ means that the
ball of radius $\rho$ about each graph point lies in some such set.
In particular each time has a representative $F$ on a disk covering
$N B(\gamma(t)/N,\rho)$. The time coordinate keeps separate visits
to a point on their own sheets.

Take $0<\delta\le\min(1/8,\rho/2)$. For each time choose a word centre
$c_i$ within $\delta/2$ of $\gamma(t)/N$. For every $|v|\le1$,

$$
 |c_i+\delta v-\gamma(t)/N|<3\delta/2<\rho.
$$

The function $v\mapsto F(N(c_i+\delta v))$ is analytic on a neighbourhood
of the closed unit disk. The one algebra chosen at the outset represents
it. Intersect $U$ with the times mapping into the new open disk, then
take a finite subcover. Every new reading is the old reading on its
smaller disk. Agreement and endpoint germs follow.

Conversely the [two divisions](holonomy-residue.md#a-local-algebra-test)
in a residue chart imply analyticity of all interior readings. After the
affine substitution, agreement on each required lens gives a well-defined
germ at each time. One patch represents these germs on an open time
neighbourhood, so they form a continuous lift.

## What returns around a loop

For any chain of frames, the unrestricted affine changes telescope to
translation by the difference of the first and last centres. Even as
permutations on the entire plane the intermediate words cancel in
pairs. Closing the chain to the initial frame gives the identity
(`WordTranslation.apply_cycle`). Each individual transition has the
strict bound on its own lens. There need be no common point in all
the lenses where one can run the entire chain strictly.

[Branch changes](../../TDCSG/Continuation/WordAtlasExamples.lean)
show what the identity permutation misses. Connectedness of the time
interval gives a chain in the graph joining simultaneous patches from
the first to the last. This certifies connectivity. The chain need
not be chronological. The last-to-first lens contains a neighbourhood
of the base point. If the endpoint germs differ, the readings must
disagree somewhere in that lens, even when the values at its base agree.
The closing transition is still a legal word.

* A square root based at one returns with the opposite sign around a
  loop avoiding zero. Gluing all spatially intersecting patches would
  incorrectly exclude this continuation.
* Multiplying by $z-1$ gives two visits with the same reading zero.
  Their derivatives at one are $1$ and $-1$, so the closing lens still
  detects the change.
* A reciprocal starting away from zero admits no terminal germ on a
  path reaching zero.

The physical displacement varies continuously inside each patch. The
theorem requires no evaluation of a branch at intermediate letters.
It gives neither a single disk orbit tracing the path nor a finite
decision procedure. A quantitative word budget as $\delta$ shrinks
remains open.
