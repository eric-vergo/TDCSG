# Independent review of the frozen observer and parallel boundary

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [finite transfer experiment](walls-golden-transfer.md) and its
separate large-radius argument pass review. The former keeps the
magnification fixed. Its failure of transfer concerns a particular
lookup and sampling rule. The latter takes a local limit with growing
magnification. Lean proves the trace arithmetic and floor test.
The finite counts come from executable integer calculations. The
scheduling, local selection and coding arguments are written proofs.
[Plate 18](../figures/walls/18-golden-transfer.svg) ·
[Formal statements](../../TDCSG/Walls/GoldenTransfer.lean) ·
[Executable definitions](../../TDCSG/Walls/GoldenTransferData.lean)

## Independent physical walk and target count

I enumerated the closed walk at $r^2=3+\varphi+1/100$ in physical
coordinates, with $\zeta=\exp(2\pi i/5)$. For each centre $c=\pm1$
I tested $|x-c|^2$ and applied $c+\zeta^{\pm1}(x-c)$ on success.
The exponent $-1$ is clockwise. Inactive letters repeat a site already
seen. I kept all endpoints, including those outside the eventual
display, and converted them by solving $(1-\zeta)p=x$ before six
multiplications by $\varphi$. To solve this equation, lift $x$ to
five coefficients of sum zero, then take the first four cumulative
sums and append zero. Multiplication back by $1-\zeta$ checks the
conversion. With four coordinates $(a,b,c,d)$ the squared norm is
$$
 a^2+b^2+c^2+d^2+(ab+bc+cd)(\varphi-1)-(ac+bd+ad)\varphi .
$$
Comparing integers after isolating $\sqrt5$ gives exact disk tests.

For an independent search box, write $q=-1+2y$ and lift $y$ to five
integer coefficients of sum $s\in\{1,2,3,4\}$. The lift is unique
at a specified sum. In every tested crop $|y|\le25/2$ and a target
has $|y^\star|\le1+\varphi$. By Fourier inversion the absolute
value of each coefficient is bounded by
$$
 \frac{4+2(25/2)+2(1+\varphi)}5<7.
$$
I enumerated coefficients through seven in absolute value and cut
by the four pentagons and physical radius. A target side equality
would require the trace of the shift to have residue zero. At shift
one all five traces reduce to two modulo $1-\zeta$, excluding ties.
The seven counts of prescribed sites in the order of the article
are $61,143,143,244,61,389,554$. Their intersections with the
walk have sizes $8,15,26,58,29,201,318$.

The finite exterior check uses both centre families. With
$h=\tau^{18}(y+1)$, coincidence at $9-2h$ tests the weight-zero
representatives of $5-h$ and $h-4$. For the second family switching
the sign of the whole label leaves the length unchanged. Subtracting
the integral five-coordinate mean gives the unique representative
when one exists. I compared this test with the two residue classes
and negative-real tie convention of the exterior limit. Agreement
at stage 17 holds on the observed sites out to each crop radius
plus five. Replacing 17 by 5 gives respectively $2,3,6,15,7,31,41$
disagreements. This is a finite control on the proposed registration.

## Classifier and reflected loss

At depth 67 the radius-eight training disk gives 191 rows and 171
distinct marked words on 69 ports. Holding the depth and increasing
the radius to twelve gives 168 rows with unseen keys, representing
161 distinct unseen keys. Recognized rows give one false positive
and one false negative. At depth 84 in the larger disk, 751 of 773
rows have unseen keys, representing 550 of the 562 distinct keys.
The other 22 rows each have an occupied offset within distance one
outside the frozen hardware. Thus even a recognized word can conceal
a change of the full patch. At the same depth 117 prescribed sites
are absent, 24 present targets have unseen keys and two present
targets are recognized correctly. The three counts sum to 143.

The loss centres are $\pm\varphi^2\zeta^2$. Indeed
[`center false`](../../TDCSG/Physics/HiddenLocationCrop.lean)
uses coefficients $1,1$ in
[`linePt`](../../TDCSG/CriticalRadius/Five/Cyclotomic.lean), hence
$1+\varphi=\varphi^2$. At squared loss radius $2-\varphi$ the
two masks each delete 22 of the 1,391 ordered ports. Each survivor
word therefore has 1,369 entries and the common bank has 1,347.
As a control, $\pm\varphi\zeta^2$ would delete 19 per route,
giving a different channel.

I independently reconstructed the seven scores, survivor collisions
and joint erased-word histograms. At $(67,8)$ and $(84,12)$ I also
compared each port address and route mask, the absent target lists
and all 1,928 exported route records, including the ordered words
and dictionary candidates. The 382 training outputs and the 1,546
depth-84 outputs are each distinct within their respective crops,
even without markers. The two dictionaries are disjoint. At
$(168,24)$ the 22,802 marked route records have 22,207 distinct keys
and 1,143 records belonging to collisions. These collisions compare
current rows with one another.

For the classically chosen loss, the nine rows of the largest
training cell have all-zero lost bits on both routes. A reversible
lookup can extract the row and the route because the packed words
are jointly injective. Discarding the input-independent route
preserves superpositions within that cell. At depth 84 the nine
old rows split into one group of five and four singletons. For
instance, the first route erases occupied positions 7 and 10 at
$(-1,-1,-1,-1)$ and positions 10 and 18 at $(1,0,0,0)$, numbering
from one. Negating these rows interchanges the routes and reverses
the bits. Distinct lost strings on a given route erase the
corresponding off-diagonal matrix entry on that branch. Recovery
on the full nine-row span fails even with a new lookup. The five
unchanged rows still admit a code. The route choice is classical
and hidden from the receiver.
The argument concerns this fixed span. Optimizing over encoders
requires a separate analysis.

## Parallel supports and boundary budget

Use $D=1-\zeta$, $O=\mathbb Z[\zeta]$, $M=2DO$ in the
[registration model](walls-golden-registration.md#the-registration-criterion).
For $d=-2\sqrt5$, the norm of $d/(2D)$ is $25/5=5$.
The source doubled apothem in the $y$ chart is ten. For
$u=i/(2\operatorname{Im}\zeta)$, $|u|<1$ so all target traces
are bounded in absolute value by $2(\varphi+1)<10$. The recurrence
$t_{k+2}=\tau t_{k+1}-t_k$ gives the traces $0,1,\tau,-\tau,-1$.
Their half residues are $0,3,1,4,2$ in order. Only direction zero
can carry ties. Multiplication by $\sqrt5$ sends $m+n\varphi$ to
$(-m+2n)+(2m+n)\varphi$, whose reduction modulo $D$ vanishes.
Both signs of $20\sqrt5$ are therefore available in the translation
class. Subtracting $2\sqrt5$ times the incident vertex trace stays
in the same spectrum. The theorem `parallel_source` asserts a
supporting line. Reaching the interior of a particular side uses
the dense tangent subgroup from the written proof.

The [minimum-depth argument](walls-zoom-boundary.md#exact-minimum-after-contraction)
uses preservation of each affine class. The factor
$T=\varphi^{6j}$ can be $-1$ modulo $D$. It is always one modulo
$2O$, which suffices since every class lies in $DO$. The conjugate
of $T$ is $T^{-1}$. With $\lambda=4\varphi\sqrt5$ the trace
$T\lambda+T^{-1}(4\tau\sqrt5)$ is integral. The correction is
positive and eventually less than one. Thus `depth_cut` gives
one unit above the floor before the possible extra corner cost.
The corner case is populated. The internal vertices are
$\pm20\tau\zeta^k D^\star$, with inverse images in $M$, and the
midpoints of adjacent vertices also lift to $M$. The scheduling
bound at $r\ge200$ applies eventually to each fixed site.

As a finite check I tested all ten corners and all ten side
midpoints at $T=\varphi^6$. Here $\lfloor T\lambda\rfloor=259$
and the integral trace is 260. For a corner divide the physical
point by $TD$ to get $\mp20\varphi T^{-1}\zeta^{3k}$. For a side
take the mean of this vector and its neighbour of opposite sign at
$k+3$. Subtracting the median of the five integral coefficients gave
absolute sum 260 in all twenty cases. Only the two corners at $k=4$
had both edges incident to the initial slope absent. Shifting all
five coefficients by one unit against the outer sign there gave 261.
I traversed each resulting multigraph by an Euler circuit from
slope one. On step $u\to u'$ choose the sign of the centre to realize
the signed edge increment $(u-u')c$. Reversing the circuit order
to apply the letters, I checked every physical test strictly inside
radius 200 and obtained the requested endpoints. This checks the
finite example independently of the eventual scheduling bound.

At padding one, the two exceptional corners are absent. For each
desired cut the contact can be moved into a relative side interior
of either opposite facet by adding twice a tangent element of $DO$
in internal coordinates. In a neighbourhood these two tests have
opposite orientations and the same equality convention. Taking one
or the complement of the other supplies either tie. The argument
also works when both facets reject equality at padding zero, or
both accept it at padding two. A visible registered phase distinguishes
the centre residue. Compactness and the internal separation of
relative patches give a finite observation radius. This establishes
existence for the stated limiting boundaries. It supplies neither a
numerical radius nor a classification of arbitrary boundary markings.

## Reproduction and formal audit

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/walls/GoldenTransfer.lean --score 84 12
caffeinate -i lake env lean --run scripts/walls/GoldenTransfer.lean --rows 67 8
caffeinate -i lake env lean --run scripts/walls/GoldenTransfer.lean --rows 84 12
caffeinate -i lake env lean --run scripts/plates/GoldenTransferPlate.lean --check
~~~

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all root kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) := [`TDCSG.Walls.GoldenTransfer,
    `TDCSG.Walls.GoldenTransferData].contains m
~~~

Lean 4.36.0 built the umbrella and all 23 examples in 11,846 jobs.
The 20 unused-tactic warnings came from the existing order-eight
and order-twelve critical-radius modules. All 4,654 self-tests passed.
The engine checked 16 animations with zero errors and no labels
closer than three pixels. Fresh clients through `TDCSG`, `TDCSG.Walls`
and the two direct imports checked both signs of the floor correction,
a negative support, a nonsingular direction, the geometry of the loss
mask, the unmarked origin and empty-table abstention.

All 64 public roots passed `#check` and `#print axioms`, including
generated declarations. The export matched nine theorems, 47 definitions,
two inductive types, four constructors and two recursors by name and kind.
The default kernel accepted the 85,932,060-byte export in an empty
environment. Its closure held 12,699 theorems, 5,162 definitions,
624 inductive types, 714 constructors, 626 recursors and five opaque
constants. The only axioms were `propext`, `Classical.choice` and
`Quot.sound`. The new Lean files have no proof placeholders, native
decision shortcuts or new axioms.

I regenerated the plate separately and compared bytes and SHA-256
(`138069c6d1500d935f3e6987da633059996c5939bbe3c0d76a4216459c8efcd7`).
I inspected the offline render at 1400 by 776 and checked the point
counts and the two distinct regimes in the labels. All eleven role
files parse and the portable goal is unchanged. I checked 567 local
links, including 27 anchors, in the five Markdown files. I did not
check external links.
