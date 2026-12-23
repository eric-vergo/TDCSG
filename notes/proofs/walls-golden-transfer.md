# A frozen fivefold observer and its first parallel boundary

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At the first fivefold threshold plus a fixed positive margin, a finite
registered mark eliminates the error on the training photograph. On
a larger crop of that same photograph the table already makes two
errors on familiar inputs. At greater signed depth, the table stops
recognizing most or all inputs, even as more prescribed target sites
appear. The reflected loss test also breaks a training code. The
nine-row erased cell splits into five different records at depth 84.

In a separate, large-radius signed zoom the first parallel scale
admits a target shift with exactly one singular direction. The signed
depth budget excludes every source boundary point at first. Adding
one letter admits the relative interiors of all sides, and adding
two admits the whole boundary. This particular nonuniform boundary
admits exact local selection because the competing tests can use
relative side interiors throughout.

[Paired plate](../figures/walls/18-golden-transfer.svg) ·
[Lean arithmetic](../../TDCSG/Walls/GoldenTransfer.lean) ·
[Finite apparatus](../../TDCSG/Walls/GoldenTransferData.lean) ·
[Replay and row export](../../scripts/walls/GoldenTransfer.lean)

## The finite apparatus

Use the closed interior disks about ±1, clockwise order five and
their inverse turns, seeded at zero. Fix
$$
\zeta=e^{2\pi i/5},\quad \varphi=(1+\sqrt5)/2,\quad
\tau=\varphi-1,\quad O=\mathbb Z[\zeta],\quad D=1-\zeta,\quad
r^2=3+\varphi+1/100,\quad T=\varphi^6=5+8\varphi .
$$
The input at depth $n$ consists of all distinct endpoints of signed
words of length at most $n$. The search keeps points globally and crops
after magnifying to $q=Tx/D$. In the unmagnified $p=x/D$ chart, the
active test at $c=\pm1$ is $|Dp-c|\le r$. The two successors are
$\zeta p+c$ and $\zeta^{-1}(p-c)$. Inactive steps contribute only
previously reached endpoints. Reversing which direction is called
forward leaves the signed search unchanged.

The prescribed target is the Penrose vertex set $q=-1+2y$, using the
four pentagonal windows for $y^\star+1$. Residues $1,2,3,4$ modulo
$DO$ use respectively $P,-\varphi P,\varphi P,-P$, with
$P=\operatorname{conv}\{\zeta^j\}$, and star sends $\zeta$ to
$\zeta^2$. The shift has no target ties. This target counts vertices
inside the disk. A complete tile crop containing crossing rhombs
requires an additional outer collar.

We enumerate the target even where no endpoint has arrived. For
$q=A+B\zeta$ with $A,B\in\mathbb Z[\varphi]$ and $|q|\le L$,
the two real coefficients have absolute value at most
$L/\sin(2\pi/5)<2L$ for positive $L$. Also
$|q^\star|\le3+2\varphi$ for a target. The two conjugate coefficients
thus have absolute value at most
$(3+2\varphi)/\sin(\pi/5)<11$. If either real coefficient is
$a+b\varphi$, these inequalities imply $|b|<L+6$ and
$|a|<L+18$. The finite box, followed by exact quadratic cuts, gives the
missing-site denominator independently of the signed walk.

The marker is the **finite** exterior observer at 9, stage 17 and
pair budget $F_{19}=4181$, or 8362 switches. The exterior radius may
be any positive number. Register the phase at $\ell=-1$ and scale
by $-\varphi$ in the $y$ chart. The candidate exterior coordinate is
$z=-\tau(y+1)$. At stage $k$, put $h=\tau^{k+1}(y+1)$.
An exterior centre coincides exactly when the weight-zero
representative of $5-h$ or $h-4$ exists and has length at most
$2F_{k+2}$. Indeed the unmagnified centre is $9-2h$, while the two
centre layers have forms $-1+2\pi(a)$ and $1-2\pi(a)$ with projection
$\pi(a)=\sum_j a_j\zeta^j$. In four-coefficient coordinates, append
a zero fifth coefficient and subtract the common mean. This gives
the unique weight-zero representative if the mean is integral.
Sum the absolute values of its five entries.
[Intrinsic centre theorem](walls-intrinsic.md) ·
[Exterior observer criterion](../../TDCSG/Walls/ObserverPeriod.lean) ·
[Registered exterior limit](walls-golden-registration.md#the-fixed-observer)

For classifying vertices choose the occupied-displacement union at
patch radius 1 over all photographed centres in the training disk
$|q|\le8$ at depth 67. Include the negatives of those displacements
and sort by the four integer coordinates. This freezes 69 ports.
A port reads 0 for empty, 1 for occupied without a mark and 2 for
occupied with a mark. Fit a majority lookup on all 191 training rows,
including all five coarse classes, with a negative decision on equal
class counts. A missing key returns an unknown. Absolute coordinates
are used by the apparatus to supply occupation and coincidence bits.
The table itself reads only the relative word. The same frozen
hardware is used by the unmarked and exterior-limit controls.
Observations may extend beyond the scoring disk. This is a supplied
coincidence measurement. Simultaneous coherent control of these
ports by a near-threshold disk word remains open.

## Held-out classification

The table includes every row of each larger disk, and the replay also
scores its outer annulus $8<|q|\le L$ separately. Each score is a
row count. Errors are separated into false positives and false
negatives on recognized keys. Unknown target rows are photographed
target sites whose input is unseen. Absent target sites supply no
input to the classifier.

| Signed depth | Crop radius | Global endpoints | Rows | Prescribed targets | Absent targets | Rows with unseen keys | Distinct unseen keys | Unknown target rows | False + | False − |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 67 | 8 (training) | 5,815 | 191 | 61 | 53 | 0 | 0 | 0 | 0 | 0 |
| 67 | 12 | 5,815 | 433 | 143 | 128 | 168 | 161 | 6 | 1 | 1 |
| 84 | 12 | 10,353 | 773 | 143 | 117 | 751 | 550 | 24 | 0 | 0 |
| 100 | 16 | 13,477 | 1,685 | 244 | 186 | 1,685 | 885 | 58 | 0 | 0 |
| 134 | 8 | 24,047 | 845 | 61 | 32 | 845 | 705 | 29 | 0 | 0 |
| 134 | 20 | 24,047 | 5,593 | 389 | 188 | 5,593 | 2,172 | 201 | 0 | 0 |
| 168 | 24 | 32,643 | 11,401 | 554 | 236 | 11,401 | 2,172 | 318 | 0 | 0 |

The unmarked training error is one false negative. At $(67,12)$ it
has 150 rows with unseen keys, one false positive and three false negatives.
At $(84,12)$ it has 741 such rows and no errors on familiar inputs, and from
depth 100 it also abstains everywhere. The fixed finite stage 17 and
the exterior limit give the same bits on all observed sites in the
test disks enlarged by five. The earlier stage 5 disagrees on 2, 3,
6, 15, 7, 31 and 41 such sites respectively. The replay also counts
complete radius-one patches unseen in training by flagging any
occupied displacement outside the fixed ports. In particular, a
familiar hardware projection can conceal a new occupation outside
its port set. At $(84,12)$ all 773 complete radius-one patches are
unseen, including the 22 rows whose fixed-port keys match training.

The refitted depth-134 control in the
[registration experiment](walls-golden-registration.md#one-orbit-at-the-first-threshold)
classified its own training rows perfectly. With the frozen depth-67
table, all 845 rows in that disk have unseen keys at depth 134,
covering 705 distinct keys. This experiment takes $T$ fixed and
changes signed depth. The growing zoom used for the decagonal limit
changes $T$ and depth together. The physical crop here also extends
beyond the small cyclotomic lens around zero. The result tests one
choice of seed, placement, sampling and observer motivated by
Hearn’s observation. The original talk’s seed and display sampling
are unknown. [Two-Disk Compound Symmetry Groups, p. 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8) ·
[The single-seed inclusion](physics-single-seed.md) ·
[The decagonal zoom](walls-depth-decagon.md)

## Reflected loss on the literal same rows

Use radius 5 to build a second set of ports by the same rule, only
on the 191 training rows. The fixed set has 1,391 addresses. Route
$+$ erases the closed disk of radius $\tau$ about $\varphi^2\zeta^2$
in the relative chart. Route $-$ reflects it through zero. Each
route removes 22 ports. Pack the retained addresses in the original
port order after skipping the lost positions. The dictionary pools
both routes and sees neither an absolute address nor a flag. A
unique recovered pair specifies the row and route. An unknown or
ambiguous key is separate from a wrong match.

| Depth | Radius | Route records | Correct old matches | Unseen | Distinct current marked words | Records in current marked collisions |
|---:|---:|---:|---:|---:|---:|---:|
| 67 | 8 | 382 | 382 | 0 | 382 | 0 |
| 67 | 12 | 866 | 382 | 484 | 866 | 0 |
| 84 | 12 | 1,546 | 0 | 1,546 | 1,546 | 0 |
| 100 | 16 | 3,370 | 0 | 3,370 | 3,370 | 0 |
| 134 | 8 | 1,690 | 0 | 1,690 | 1,690 | 0 |
| 134 | 20 | 11,186 | 0 | 11,186 | 11,067 | 238 |
| 168 | 24 | 22,802 | 0 | 22,802 | 22,207 | 1,143 |

There were zero wrong matches and zero ambiguous matches against the
training dictionary for either marked or unmarked words. Current
dictionary collisions are a different measurement. At $(134,20)$ and
$(168,24)$ the bare snapshot words have respectively 10,414 and 19,726
distinct keys and 1,528 and 5,700 records in collisions. At depth 84
the current words would admit a fresh dictionary despite failing the
frozen one completely. The absolute common bank of 1,347 ports
outside both losses gives 191, 433 and 773 distinct unmarked words
at $(67,8)$, $(67,12)$ and $(84,12)$ respectively.

For coding, the erased record is the occupation bit string on the
lost ports in their addresses' relative order. The next table gives
the number of occupied cells and maximum cell size for the joint
pair of erased words on each row. The last column also conditions
on both measured surviving marker strings. It is a supplied
classical-record test. Copying the marker to a coherent receiver
register is a different channel.

| Depth | Radius | Erased-pair cells / largest | With both measured marker strings |
|---:|---:|---:|---:|
| 67 | 8 | 163 / 9 | 191 / 1 |
| 67 | 12 | 317 / 9 | 433 / 1 |
| 84 | 12 | 492 / 13 | 773 / 1 |
| 100 | 16 | 790 / 65 | 1,622 / 5 |
| 134 | 8 | 611 / 33 | 819 / 6 |
| 134 | 20 | 1,358 / 205 | 4,843 / 43 |
| 168 | 24 | 1,562 / 635 | 8,149 / 206 |

The nine centres of the largest training cell are zero and the four
pairs $\pm(1,1,1,1)$, $\pm(1,1,0,2)$, $\pm(1,0,0,0)$ and
$\pm(1,-1,1,0)$. They all give the zero 22-bit erased word on each
route. The pooled packed words are distinct. The training channel
therefore permits these nine address basis states as a code for the
two classically chosen, unannounced losses. The receiver coherently
reverses the unique packed-word lookup and can discard a route
independent of the input row. The lost basis record is constant on
the nine rows on either route. Announcing both surviving marker strings
distinguishes all training rows in this shared erased-record test.

At depth 84 all nine centres are still present. Zero and the two
pairs $\pm(1,1,0,2)$ and $\pm(1,-1,1,0)$ keep the zero words.
The four other centres acquire distinct pairs. For $-(1,1,1,1)$
the new word is `0000001001000000000000` on route $+$ and zero on
route $-$. For $(1,0,0,0)$ it is `0000000001000000010000` on
route $+$ and zero on route $-$. Reflecting these two centres
interchanges the routes and reverses the erased strings. Thus the
original nine-address encoding fails even with a fresh dictionary.
The five centres with zero erased words give a five-row code at
this depth with a fresh lookup. These are sufficient basis codes and
classical histogram data. They do not determine the optimum over
arbitrary mixed encoders, coherent location cuts, or environment
alignment. [Hidden-location channels](physics-hidden-location.md) ·
[Weighted cuts](physics-weighted-orbit.md)

## A directional tie at the first parallel index

This is a separate limit at disk radius $r\ge200$. Use the affine
classes $A=\bigcup_{i=0}^4(\zeta^i-1+2DO)$ and the signed zoom from the
[registration criterion](walls-golden-registration.md#the-registration-criterion).
Take $a=0$, $d=-2\sqrt5$, so $d^\star=2\sqrt5$ and the index is
five. Let the doubled apothem be $C=20\sqrt5$ and write
$t_k(z)=2\Re(z\zeta^{-k})$. Use the shift
$u=i/(2\Im\zeta)$, so $t_0(u)=0$ and $t_1(u)=1$. The target
fits strictly: its circumradius before the shift is $\varphi$,
$|u|<1$, and the source doubled apothem in $y$ coordinates is 10.

All five traces are golden integers, and their half residues in
$\mathbb F_5$ are $3k$. Hence the target has lattice hits just in
direction zero. If $t=m+n\varphi$, then
$\sqrt5t=(-m+2n)+(2m+n)\varphi$ has residue zero. In direction
$k$, both offsets $2\sqrt5t_k(u)\pm C$ therefore occur in the
support spectrum of the translation class. Subtracting the
additional term $2\sqrt5 b$ for an incident vertex trace $b$
keeps the offset in that same spectrum. Thus one can align either
source facet with each chosen target side. Lean checks the trace
assertion and both signs through `parallel_source` and
`first_parallel_boundary`.

Fix the golden zoom sequence $T_j=\varphi^{6j}$. This factor is 1
modulo $2O$ and every affine class lies in $DO$. Hence
$(T_j-1)A\subseteq2DO$, and the inverse preserves the same classes.
The exponent is even, so $T_j^\star=T_j^{-1}$. These are the period
properties used in the depth calculation. Its depth
multiplier is $\lambda=C\varphi/5=4\varphi\sqrt5$, whose conjugate
is $4\tau\sqrt5>0$. For a source-boundary point the
[written minimum-depth formula](walls-zoom-boundary.md#exact-minimum-after-contraction)
is $T_j\lambda+T_j^{-1}\lambda'+\delta$, where $\delta=1$
at the two exceptional corners and 0 elsewhere. The base
$T_j\lambda+T_j^{-1}\lambda'$ is integral. The corners are genuine
lattice candidates. The vertex formula simplifies to
$\pm20\tau D^\star\zeta^i$, with star preimages in $2DO$.
The positive correction
$T_j^{-1}\lambda'$ is less than one for all sufficiently large
$j$. Thus at depth $\lfloor\lambda T_j\rfloor+b$ a boundary point
is present exactly when $b\ge1+\delta$. The Lean lemma `depth_cut`
checks this integer step for either sign of the correction. The
scheduling formula and its identification with the physical walk
are taken from the written proof. At $b=0$ the same lower bound
excludes boundary points even below the scheduling radius.

For each target side, move the matching offset tangentially until
its contact lies in the relative interior of a source facet. The
tangent golden subgroup is dense and preserves the required residue,
as in the registration proof. In a neighbourhood the two matching
translated source facets read the two opposite half-planes. With
$b=0$ both membership tests reject equality. With $b=1$ or $2$
both accept equality. Reading one facet or complementing the other
therefore supplies either tie decision, including at the singular
target side. At $b=1$ the two missing source corners are avoided by
the relative-interior choice. Use a fixed visible exterior phase
to identify the centre modulo $dDO$, then the compactness argument
of the registration criterion gives a fixed-radius rule for each
budget convention and transverse target tilt. The required
radius and offsets are existential. The argument does not classify
arbitrarily assigned ties along a source facet.

This is local derivability in the sense of determining a target
from a fixed-radius relative patch. Exact recovery here is about
points on arithmetic support lines. Local derivability and
statistical comparisons over full-dimensional cells use different
hypotheses. [Nagai, A general framework for tilings, Delone sets,
functions, and measures](https://pmc.ncbi.nlm.nih.gov/articles/PMC6951494/) ·
[Schlottmann, Generalized model sets and dynamical systems](https://portal.mardi4nfdi.de/wiki/Generalized_model_sets_and_dynamical_systems)

## Reproduction and next test

Run from the repository root.

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Walls.GoldenTransfer TDCSG.Walls.GoldenTransferData
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/walls/GoldenTransfer.lean
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/walls/GoldenTransfer.lean --rows 84 12
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/GoldenTransferPlate.lean --check
~~~

Omit `--check` to regenerate the SVG. The row export emits both
hardware lists, then the absent target addresses and every route–row
record in tab-separated fields. Each record gives the absolute row
in the four-coefficient chart, route (false means $+$), target bit,
classifier word, erased bits, surviving marked word and frozen
dictionary candidates. The replay prints the three axiom checks
before its measurements. Those checks report `propext`,
`Classical.choice`, and `Quot.sound`. The measured counts are
executable exact integer arithmetic. A second implementation checked
the walk by evaluating the physical disk test directly in the complex
embedding, and independently rebuilt both hardware lists, target
crops, classifiers, route words and erased cells. The figure uses
approximate coordinates to display exact selected sites.

Use `--score 84 12` to run a single score, after the fixed training
snapshot. The classifier prints rows with unseen keys, unknown
target rows, false positives, false negatives, rows with unseen
complete patches and distinct unseen keys, in that order. The route
summary gives unknown, ambiguous and correct matches, wrong-row
matches, wrong-route matches with the correct row, distinct current
words and records in current collisions. Each fibre line gives cell
count and maximum size for route $+$, route $-$, the paired erased
words and the same pair with both exposed marker strings.

The recovery test borrows fixed hardware and common erased fibres
from the hidden-location experiment. It returns actual finite-depth
rows, occupancy and marker words for a loss channel or weighted-cut
calculation. A literal transfer from a shallow photograph misses
newly occupied ports. A next test is to fix the same observer and
hardware, then choose a rule tolerant of specified additions, giving
an explicit wrong-match budget on a new depth series. In the
parallel problem, the separate next test is to lower the sufficient
radius for simultaneous attainment of both opposite relative
facets while the central target fit stays strict.
