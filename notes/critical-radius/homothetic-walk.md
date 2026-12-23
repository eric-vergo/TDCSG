# Homothetic covers of switch walks

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

A finite homothetic cover of a set $S\subseteq\mathbb C$ writes $S$ as the union
of finitely many sets $A_i$. Each $A_i$ is the union of a finite exceptional set
and finitely many images of members $A_j$ under maps $z\mapsto b+tz$ with
$0<t<1$. All the images listed for $A_i$ lie in $A_i$.

## Enclosing disk contacts

Let $F$ be an intermediate field over $\mathbb Q$ in $\mathbb C$ containing $S$.
Every contact of a closed disk enclosing $\overline S$ belongs to $F$. To see
this, a contact $z$ on a disk of centre $p$ uniquely maximizes the linear
functional $x\mapsto\operatorname{Re}(\overline{z-p}\,x)$ on $\overline S$.
A positive-radius disk has this uniqueness by its tangent line, and for radius
zero the disk is a singleton.

Suppose a contact lies outside $F$. Taking closures in the finite cover gives
a homothetic predecessor in some $\overline{A_j}$ for it and for any other
point outside $F$ used in the argument. The source $A_j$ has at least two
distinct points, since a finite source would yield points of $F$. The images
of two distinct points of $A_j$ determine the scale and translation, so both
coefficients of this map lie in $F$. Positive scaling preserves the ordering
given by the linear functional. The predecessor of a unique maximizer in
$\overline{A_i}$ is therefore the unique maximizer in its own class.

There are only finitely many classes and hence finitely many such maximizers.
An $F$-linear functional on $\mathbb C$ that vanishes on $F$ can be chosen
nonzero on $z$. Choose the class maximizer with the largest absolute value
under this new functional. Its predecessor would have strictly larger value
because the translation vanishes under the functional and the scale is less
than one. This proves that all contacts belong to $F$. For a positive-radius
minimum enclosing disk, either two antipodal contacts or three distinct
contacts determine the centre. If $F$ is closed under conjugation, the centre
belongs to $F$ and the radius is the norm of a field element.
[Lean contact and enclosing disk theorems](../../TDCSG/CriticalRadius/HomotheticContacts.lean)

## Critical-radius consequence

In a switch walk, each offset $a_i-a_0$ belongs to $2\mathbb Z[q]$, where
$q=\exp(-2\pi i/n)$. If an infinite-range switch walk at the critical radius has a
finite homothetic cover of its offsets, its enclosing disk at that radius is
minimal, since a smaller enclosing disk would give an infinite group at a
smaller radius. Applying the contact theorem with $F=\mathbb Q(q)$ shows that
the relative phase $p-a_0$ and the squared radius lie in $F$. The radius is the
norm of an element of $F$ and is algebraic over $\mathbb Q$.
[Lean critical-radius theorem](../../TDCSG/CriticalRadius/HomotheticWalk.lean)

## Limitation at the critical radius

The relative-phase conclusion also gives an obstruction. For any order with
a nonempty set of infinite-group radii, uncountably many seeds at the critical
radius have an infinite orbit that avoids the disk boundaries. The rotation
field is countable. For a seed $p$ outside that field and an initial centre
$a_0$ in the field, $p-a_0$ is outside it. At uncountably many such seeds there
is a normalized infinite switch walk starting at a physical disk centre, and
every infinite-range walk there with initial centre in the field fails the
finite homothetic cover condition. An algebraicity proof through this
criterion would need a walk chosen with the relative-phase constraint in mind.
[Lean obstruction](../../TDCSG/CriticalRadius/HomotheticWalk.lean) ·
[Boundary-free orbits](../../TDCSG/CriticalRadius/BoundaryFreeOrbit.lean)
