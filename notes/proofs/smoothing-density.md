# Density of smooth radial twists

Authors Eric Vergo and OpenAI GPT-6.2 Sol

## Statements

In `TDCSG.Smoothing`, a radial turn about $c$ sends $z$ to
$c+\exp(2\pi i f(|z-c|))(z-c)$, with $f$ measured in revolutions.
The forward orbit from a seed consists of the empty word and all finite
words formed by the turns about $0$ and $1$.

- `dense_of_not_finiteOnBalls` proves density of a forward-invariant set
  that has infinitely many points in a bounded ball. The two turn functions
  are continuous on $\mathbb R$, injective on positive radii, and satisfy
  $0<|f(r)|,|g(r)|<1/2$ there.
- `Forward.dense` and `dense_forwardOrbit` combine this with
  `not_finiteOnBalls_of_injOn` in [NoEscape](../../TDCSG/Smoothing/NoEscape.lean).
  They apply to every nonempty forward-invariant set and every seed,
  respectively. They allow profiles with nonzero limits at infinity.
- `dense_forwardOrbit_logisticTurns` applies to profiles
  $s/[n(1+\exp((\phi(r)-\phi(R))/h))]$ for independent signs $s\in\{-1,1\}$,
  orders $n\ge 2$, radii $R$, and widths $h>0$. It requires $\phi$ to be
  continuous on $\mathbb R$ and injective on positive radii. The radius and squared-radius
  corollaries take $\phi(r)=r$ and $\phi(r)=r^2$.

## From accumulation to a circle

Let $K$ be the closure of the forward-invariant set. It is forward-invariant
by continuity. Compactness of a closed ball gives an accumulation point $p$.
If $p$ is a generator center, apply the other twist. This map is continuous
and injective and keeps the distance to its own center. The strict turn
bound moves $p$ off its original center, so the image is an accumulation
point away from both centers.

Two circles with distinct centers have at most two common points. In
coordinates where the centers are $0$ and $1$, the two distances determine
the real part and the square of the imaginary part. Hence one center $c$
has nearby points of $K$ with radii distinct from $r=|p-c|>0$.

If $f(r)$ is irrational, positive multiples of its class in $\mathbb R/\mathbb Z$
are dense. The circle about $c$ through $p$ lies in $K$. If $f(r)$ is rational,
choose $k>0$ with $k f(r)\in\mathbb Z$. For nearby points $z$ at a distinct
positive radius, set $\delta(z)=k(f(|z-c|)-f(r))$. These differences are nonzero
and tend to zero. For a desired turn $t$, the integers $m(z)=\lfloor t/\delta(z)\rfloor$
satisfy $|m(z)\delta(z)-t|\le |\delta(z)|$. The turn by $m(z)k f(|z-c|)$ agrees
with the turn by $m(z)\delta(z)$ modulo integers. Integer multiples at each
point lie in $K$ by recurrence of forward powers on a compact circle. Taking
limits gives the rotation of $p$ by $t$ for every $t$.

## From a circle to the plane

Given a full circle of radius $R>0$ in $K$, let $T$ be the set of centers of
full circles of radius $R$ in $K$. It is closed by writing the condition on
$x\in T$ as $x+v\in K$ for every $|v|=R$.

Fix one of the twist centers $c$. For $x\in T$ different from $c$, each
rational turn about $c$ occurs at a unique positive radius whenever it occurs
at all. The corresponding circle meets the circle about $x$ in at most two
points. Those points, together with a possible point at $c$, form a countable
set. Its complement is dense in the circle by the Baire theorem. For each
point in the complement, all its rotations about $c$ lie in $K$. Closedness
extends this to the entire circle. Consequently $T$ is invariant under all
rotations about $c$. The case $x=c$ follows from the circle's invariance about
its own center.

For any nonreal $y$, choose a closest point $x\in T$. For either center $c$,
put $v=x-c$, $w=y-c$ and $a=(|v|/|w|)w$. Rotation invariance puts $c+a$ in $T$.
If $\lambda=|v|/|w|$, expanding squared distances gives

$$
 |v-a|^2=\lambda\bigl(|v-w|^2-|a-w|^2\bigr)\le 0.
$$

Thus $x$ lies on the line through $c$ and $y$, including when $x=c$.
The lines from $0$ and $1$ intersect only at $y$ because $y$ is nonreal.
Closedness now gives $T=\mathbb C$. Every point belongs to a circle of radius
$R$ centered in $T$, so $K=\mathbb C$.

## Replay

Build `TDCSG.Smoothing.Profiles` with `lake build` to check the proof path
through `Circle`, `Propagation`, `Density` and `Minimality`. The circle
geometry and recurrence lemmas are in [Circle](../../TDCSG/Smoothing/Circle.lean).
