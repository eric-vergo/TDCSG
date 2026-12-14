# Transported disk tests and spin phases

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For order $n$ in both disks, the signature of $p$ records, for every word
$g$ and centre $c$, whether $g(p)$ lies in the **closed** disk at $c$.
A transported full turn reads that bit as a sign. A common syndrome on
$A$ means that $g(x)=h(y)$ for $x,y\in A$ exactly when $x=y$ and
$g(z)=h(z)$ at any chosen reference $z\in A$.

## Distinct signatures and a common ball

Write $T$ for the threshold for all orbits in the union to be infinite,
and $U$ for the corresponding overlap threshold.
[SpinSites](../../TDCSG/Walls/SpinSites.lean) proves the following.

* For admissible equal orders and $r>T$, each site in the closed union has
  a signature different from that of **every** other plane point. This
  includes $r=T$ at five, seven and ten. At ten each site of the active
  core already has this property at $r\ge U$.
* At positive radius and admissible equal orders, an open ball in the
  open union with both a common syndrome and a common signature exists
  exactly for $r<T$. The theorems `exists_spinSites_nat` and
  `exists_spinSites` give countably infinite and arbitrarily large finite
  alphabets.

For the first claim, suppose $p$ and $q$ have equal signatures.
A word giving a translation from $p$ to $y$ acts by the same affine
map on $q$, since the disk bits match along every prefix. Consequently
the disk tests at $y$ transfer to $y+(q-p)$, including tests at the
centres. The [density theorem](../../TDCSG/Walls/PhaseSeparation.lean)
gives such endpoints densely in the union when the orbit of $p$ is
dense and the left centre has dense strict orbit. At ten use
[translations into the overlap](../../TDCSG/Walls/PhaseSeparationTen.lean)
instead. In either case a nonempty compact set would contain its
translate by $q-p$. Maximizing the linear functional
$z\mapsto\operatorname{Re}(z\overline{q-p})$ forces $q=p$.

For the converse construction start with a
[syndrome ball](../../TDCSG/Walls/SyndromeBall.lean).
At most one point in it can reach each centre, since reaching that
centre from two labels would be a collision. Remove these at most
two points and take a smaller open ball. For each test $(g,c)$ on
this ball, following $g$ by the turn at $c$ changes the endpoint
exactly when the disk bit is positive. The syndrome condition says
that these two words agree at one label if and only if they agree at
all labels. Hence each bit is constant. Forgetting the signature
condition gives the reverse implication immediately.

## Prescribing a phase

[SpinSitesReturn](../../TDCSG/Walls/SpinSitesReturn.lean) uses the
clockwise lift of [SpinReturn](../../TDCSG/Family/SpinReturn.lean).
For $n\ne0$, $r>0$ and $p$ in the closed union, a lift takes $p$
to $q$ with first moving-frame phase $s$ exactly when the frame
$$z\longmapsto s^2z+q-s^2p$$
is reachable from $p$. The square of a lift phase is its frame slope.
Conversely, lift the frame. If its phase is $-s$, prepend a full turn
in a disk containing $p$. This fixes the base point and supplies the
missing minus sign, even on the rim.

At order ten and $r\ge U$, the
[frame criterion](../../TDCSG/Supercritical/GoldenFrame.lean) now
decides both endpoint and phase for any active seed. In particular,
on the [six exceptional dense orbits](walls-golden-isotropy.md) the
return phases are all roots of unity of orders $20,4,4,4,10,10$,
respectively. Every other active point has exactly the two signs.
These are phases of the chosen lift of the closed action. Observing
them by interference would require a phase reference and control of
the other path phases.

The common ball supplies sites for testing exact spin correction.
For the separation direction the general endpoint $r=T$ outside the
three stated orders remains open here. One test is whether translations
from an arbitrary active seed are dense in the overlap at its threshold.
