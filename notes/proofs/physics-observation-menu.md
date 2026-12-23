# Which quantum measurements can finite occupation tests realize?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Every finite measurement on a finite-dimensional complex input** can
be realized with a finite list of fivefold occupation bits. Every single
site, even one outside the list, has input-independent statistics.
Learning only the radius sector also gives no information about the input.

For $m\ge1$ outcomes and input dimension $d\ge1$, choose any $md$ distinct
radii above the first fivefold critical radius. The
[Lean theorems](../../TDCSG/Physics/ObservationMenu.lean) separate two choices.

1. For a specified measurement, `realize` fixes one encoding for all
   erased sets with arbitrarily large holes. The sites can change with
   the erasure.
2. For a specified erasure, `universal` fixes one code, finite menu and
   outcome map for **all** measurements of this shape. Only an isometry
   at the input changes with the measurement.

An erased set is allowed if for every radius some closed ball of that
radius misses it entirely. Erasure removes access to those internal
coordinates. For example, the menu can lie beyond any prescribed closed ball
or in the open right half-plane. No measurement of the sector is required.

## Recovering letters without recovering offsets

Let $C$ be any [diffuse code](physics-diffuse-window.md) and $W$ its
encoder into the direct sum of complex area spaces. For a logical
letter $k$, collect its possible parameters in
$$
L_k=\bigcup_i\{r_i\}\times\operatorname{supp} a_{ki}.
$$
Here support means closed support. These compact sets are pairwise
disjoint by distinctness of radii and separation in each sector.
The [strict separation theorem](../../TDCSG/Walls/OrbitRowMenu.lean)
applied to all $L_k\times L_l$ with $k\ne l$ gives a finite list of
surviving weight-zero labels $z_j$. At offset $x$ the bit is
$$
b_j(r_i,x)=\mathbf 1\{T(2P(z_j)-x)\le r_i\},
$$
where $P$ is physical projection and $T$ is the seed threshold.
`Outside.bit_iff` identifies this bit with membership of the internal
site in the surviving row. At least one test is strictly different for
each cross-letter pair. Thus the bit string determines the letter
everywhere on the supports. It need not determine the offset.

[Finite events](../../TDCSG/Physics/ObservationMenuBasic.lean)
act by indicator multiplication. `measurable_bits` ensures all such
events are measurable. `event_bit` recovers the original
site operator. `response_integrable` and `response_eq_inner`
identify the area integral with the operator matrix element.
For the event $F_A$ of decoding a letter in $A$,
[the decoder](../../TDCSG/Physics/ObservationMenuDecoder.lean) gives
$F_AW=W\operatorname{diag}(\mathbf 1_A)$, hence for every input isometry $U$
$$
\langle WUv,F_AWUw\rangle
 =\sum_{k\in A}\overline{(Uv)_k}(Uw)_k.
$$
These are `Decodes.event_encoder` and `Decodes.response`.
Meanwhile `private_encoder` gives the original scalar site and sector
compressions on $WU$.

## From letters to effects

A positive operator-valued measure (POVM) is a family $M_a\ge0$
with $\sum_a M_a=I$. The [square-root isometry](../../TDCSG/Physics/ObservationMenuDilation.lean)
is the standard finite Naimark construction
([Watrous, Theorem 2.42](https://cs.uwaterloo.ca/~watrous/TQI/TQI.2.pdf#page=52)).
Set $(Uv)_{a,j}=(\sqrt{M_a}v)_j$. Summing the formula above over
the letters with first coordinate $a$ gives $\langle v,M_aw\rangle$.
The geometric part supplies these block events using actual sites.

[Deterministic grouping](../../TDCSG/Physics/ObservationMenuGrouping.lean)
keeps the encoding. Conversely, `Measures.isPOVM` verifies positivity
and normalization for any such finite readout. Changing $U$ between measurements does not establish
joint measurability on one fixed encoding. Compare
[Mitra, Ghosh and Mandayam](https://arxiv.org/pdf/2011.11364#page=5)
on common dilations and
[Pellonpää, Designolle and Uola](https://arxiv.org/abs/2208.13588)
on block representations. The result specifies effects, leaving the
post-measurement channel open. The compactness proof gives no optimal
menu size or algorithm for finding the sites.

[Public tests](../../scripts/physics/ObservationMenu.lean) use a qubit measurement
with four nonzero effects and one unused outcome. Two effects fail to
commute within this one POVM. The compressed phase effect has off-diagonal
entry $-i/4$ even after erasing any centered closed ball. Other controls
check half-plane erasure and a logical flag that no single site can supply.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/physics/ObservationMenu.lean
~~~
