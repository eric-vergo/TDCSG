# When does a longer period buy a qubit?

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**Repeating a three-entry readout twice preserves its rank and every
exact recovery test on the repeated inputs. Allowing six independent
entries makes a full-rank qubit possible.** The extra freedom has a
sharp cost. With equal squared Schmidt coefficients some codeword must
have at least half its squared norm outside the repeated subspace.

![Two fivefold loops, two repeated rows and the active branches of the six-residue decoder](../figures/physics/11-period-lift.svg)

## From two actual words to two rows

Start at zero between centres $-1,1$. Use five inverse fivefold turns
on the left followed by five on the right. Every pre-letter distance
to the chosen centre is one. Each loop returns to zero. Repeat this
ten-letter word $n$ times. It works at closed radius one, and strictly
at every radius above one. The [loop theorems](holonomy-loop-growth.md)
prove legality and identity of the resulting affine map.

Choose a primitive sixth root $\omega$. Assign the left and right
loops the phases $\omega^2,\omega^5$. The history now reads
$\omega^{7n}=\omega^n$. These phases are a choice of observable.
Neither the final point nor the affine map gives $n$. In particular
six is a readout period, while the disk turns still have order five.

Take $a(n)=[n\equiv1\bmod3]$. On the sixth roots this lights up
residues 1 and 4. Here are the coefficient matrices $A_{u,n}=a(un)$,
columns starting at zero and rows indexed by the invertible residues
$u=1,-1$ in that order.

$$
 A_3=\begin{pmatrix}0&1&0\\0&0&1\end{pmatrix},
 \qquad
 A_6=\begin{pmatrix}0&1&0&0&1&0\\0&0&1&0&0&1\end{pmatrix}.
$$

The rows have disjoint nonempty support, so both matrices have
rank two. On $\Re s>1$ the Dirichlet series in either description is

$$
 \sum_{n\ge1}a(n)n^{-s}
 =\tfrac12\big((1-3^{-s})\zeta(s)+L(s,\chi_3)\big),
$$

where $\chi_3$ takes values $0,1,-1$ at residues $0,1,2$.
This follows by adding the indicator of the units modulo three
to $\chi_3$ and dividing by two. The mean is $1/3$ at either
period. The [continuation theorem](holonomy-periodic-series.md)
gives a simple pole with that residue, and a path from the initial
half-plane admits continuation exactly when it avoids one. The [rank theorem](physics-phase-sector.md)
excludes a single character series times a finite Dirichlet polynomial.

**Preparation model.** Normalize the coefficient vector, prepare a
uniform register of units, and conditionally permute the residue
basis by $|x\rangle\mapsto|u^{-1}x\rangle$. Its output amplitudes
are $A_{u,n}/(\sqrt{|U|}\,\|a\|_2)$, where $U$ is the unit group.
For example, at five the branch $u=2$ sends marker 1 to 3.
Taking the row Gram matrix and normalizing its trace gives $I/2$
in both displayed examples. Its eigenvalues are the squared Schmidt
coefficients, the weights of the two orthogonal terms across this cut.
This is a model for processing the history data. It makes no claim that
the disk turns themselves prepare quantum states.

## After the unit control is lost

Full rank here means that **every nonzero encoded vector** has
coefficient rank $|U|$. To correct the erasure, one decoder must
preserve all logical matrix units, including the off-diagonal ones.
The [capacity theorem](physics-phase-code.md) bounds the logical
dimension by the smallest active character space and attains the bound.
For three and six the characters are the two signs under $x\mapsto-x$.
A fixed residue contributes one even vector. Each transposed pair
contributes an even sum and an odd difference. Braces below group
residues whose amplitudes agree under repetition.

| Allowed inputs | Fixed coordinates | Pairs | Even dimension | Odd dimension | Maximum full-rank logical dimension |
| --- | --- | --- | ---: | ---: | ---: |
| All at 3 | 0 | (1,2) | 2 | 1 | 1 |
| Repeated at 6 | {0,3} | ({1,4},{2,5}) | 2 | 1 | 1 |
| All at 6 | 0,3 | (1,5), (2,4) | 4 | 2 | 2 |

At three the two markers 1 and 2 become identical mixtures after
erasure. A full-rank qubit would have to project injectively into
the odd sector, since every nonzero codeword needs a nonzero odd part.
The odd line cannot contain that image. If rank one is allowed,
two orthogonal even vectors already work.

At six encode $\alpha|0\rangle+\beta|1\rangle$ as
$\alpha|1\rangle+\beta|2\rangle$. The two branches carry this state
and $\alpha|5\rangle+\beta|4\rangle$. Relabel the residue **coherently**
using the table. Measuring position would destroy superpositions.

| Discarded row | Kept bit 0 | Kept bit 1 |
| --- | ---: | ---: |
| 0 | 1 | 2 |
| 1 | 5 | 4 |
| 2 | 0 | |
| 3 | 3 | |

Each branch becomes its row tensored with the *same* logical
superposition. For example, $|1\rangle\langle2|$ and
$|5\rangle\langle4|$ both yield $|0\rangle\langle1|$ after discarding
the row. Cross terms between distinct branches vanish on that trace.
The final two rows complete the isometry on unused inputs.
[Lean](../../TDCSG/Physics/PhaseCode.lean) proves these facts for
the displayed code in `six_branch`, `six_cross`, `six_recovers` and `six_weights`.

**A decoder that passes both bit tests can still fail.** Exchange
2 and 4 in the table. The two terms of each branch now occupy
different rows. The populations survive and both off-diagonal
entries vanish. This exchanged table works perfectly for a different
encoding with markers 1 and 4. Their equal superposition is the
normalized repetition of marker 1 at three. Their difference is
orthogonal to every repeated input.

## Precisely what repetition preserves

**Written proof.** Let $q\mid Q$ be positive, $m=Q/q$, and
$\pi:U_Q\to U_q$ reduction. It is onto. Choose a representative of
each old unit that is one modulo every prime dividing $Q$ but not $q$,
using the Chinese remainder theorem. Every fibre has size
$t=|U_Q|/|U_q|$. Write $H_q=\mathbb C^{\mathbb Z/q}$ for the residue
space. There are isometries on residues and controls respectively,

$$
 (La)(x)=a(x\bmod q)/\sqrt m,\qquad
 (Cb)(u)=b(\pi u)/\sqrt t.
$$

Each norm identity follows by counting copies. With
$R_u a(x)=a(ux)$ one has $R_u L=L R_{\pi u}$. Thus the preparation
$V_q a=|U_q|^{-1/2}\sum_v|v\rangle\otimes R_v a$ satisfies

$$
 V_Q L=(C\otimes L)V_q.
$$

1. **Series.** Literal repetition $\sqrt m\,La$ leaves the infinite
   sequence, mean and continued germs unchanged. Using $La$ instead
   scales the series and its residue by $1/\sqrt m$. Replacing the
   readout by a character extended by zero on new nonunits is a different
   operation. For example $\chi_3(2)=-1$ repeats as $-1$, whereas
   the induced character modulo six vanishes at 2.
2. **Rank.** Local isometries preserve all nonzero Schmidt coefficients.
   Each old character $\psi$ becomes $\psi\circ\pi$. No other wave
   appears, by the displayed identity and orthogonality. The primitive
   polynomials of the literal sequence are unchanged by uniqueness
   in each block. Rank stays fixed but the target for full rank grows
   by $t$. A full-rank input stays full precisely when $t=1$.
   For a proper multiple this happens exactly at $Q=2q$ with $q$ odd.
   Indeed adjoining a prime factor $p$ increases the unit count by a
   factor $p$ if it already divides the modulus and $p-1$ otherwise.
   The displayed marker lifted from 3 to 9 has rank two among six units.
3. **Erasure.** Trace out the control and denote the resulting channel
   by $\mathcal N$. Then
   $\mathcal N_Q(LXL^*)=L\mathcal N_q(X)L^*$ for every matrix $X$.
   A decoder for the lifted code therefore works at $q$ after applying $L$.
   In reverse, undo $L$ on its range and use the old decoder. Complete
   that isometry on the orthogonal complement by using fresh discarded
   labels and a fixed output. This proves equivalence for every lifted
   code, including inputs entangled with an untouched reference.
   The same local isometry argument works if the residue is lost instead.

Only the unrestricted space at $Q$ has additional choices. A character
of conductor $f$ there has dimension $\tau(Q/f)$, with $\tau$ the
positive divisor count. Its dimension inside $LH_q$ is $\tau(q/f)$
if $f\mid q$ and zero otherwise, by the intertwining and the
[sector dimension theorem](../../TDCSG/Physics/PhaseCodeSpace.lean).

## How far from repeated inputs must a qubit go?

**Written result.** Fix attainable character weights $p_\psi$ for
a correctable qubit at $Q$. Equivalently, each sector of positive
weight must have dimension at least two at $Q$. Let $A$ sum the weights of sectors with
old dimension zero and $B$ sum those with old dimension one. Let $b$
be the largest weight in the latter group, or zero for an empty group.
Over all such isometric encoders $J:\mathbb C^2\to H_Q$, the sharp
worst-case squared distance to the repeated subspace is

$$
 \min_J\ \max_{\|x\|=1}\|(I-LL^*)Jx\|^2
 = A+\max\{B/2,b\}.
$$

Indeed, [scalar compression](../../TDCSG/Physics/PhaseCodeChannel.lean)
writes the encoder in each positive-weight sector as
$\sqrt{p_\psi}W_\psi$ with $W_\psi$ an isometry of the qubit.
Conversely these isometries can be chosen independently by the
[capacity construction](../../TDCSG/Physics/PhaseCodeCapacity.lean).
The projection $LL^*$ respects this orthogonal decomposition.
The worst-input cost is the largest eigenvalue of the compression
$J^*(I-LL^*)J$. Missing sectors contribute $AI$. Each one-dimensional
old space gives a positive cost matrix $p_\psi W_\psi^*(I-LL^*)W_\psi$
with eigenvalue $p_\psi$, since some logical direction misses that line.
The sum from the one-dimensional old spaces has
largest eigenvalue at least $b$ and at least half its trace, hence at
least $B/2$.

Use two old directions wherever available. In each active sector
with just one old dimension, send a chosen logical unit vector to a new direction and its
orthogonal mate to the old line. The new direction exists by
attainability. Choosing vectors $(1,e^{i\theta_\psi})/\sqrt2$
makes the largest eigenvalue of the sum
$(B+|\sum p_\psi e^{i\theta_\psi}|)/2$. The minimum resultant length
is $\max(0,2b-B)$. To see this, add segments one at a time. If the
previous lengths fill $[l,h]$, appending length $p$ fills
$[\max(0,l-p,p-h),h+p]$ by continuity of the angle and the triangle
inequality. Induction from $[0,0]$ gives the formula.

* At $3\to6$ this cost equals the odd weight. With equal weights it
  is $1/2$. The displayed code attains it on **every** normalized input,
  since markers 1 and 2 project onto orthogonal repeated lines with
  squared norms $1/2$. The encoding with markers 1 and 4 has
  worst case one. An optimal encoder can concentrate its leakage
  on one logical direction by using two old even directions, one old
  odd direction and one new odd direction. At equal weights its two
  leakage eigenvalues are $0,1/2$, so its mean leakage is $1/4$.
* At $5\to10$ the three nontrivial characters at five have conductor
  five. Each gains a second dimension. For uniform weights the optimum
  is $3/8$, attained with three directions spaced by $120^\circ$
  in the angle formula. This is a prediction of the written proof.

## What the experiment checks

From the repository root run the [integer experiment](../../scripts/physics/PeriodLift.lean).
Omit `--check` to write the SVG instead of comparing it byte for byte.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/PeriodLift.lean --check
```

The script replays powers one through six in fifth-root coordinates,
tests all 84 pairs $q\mid Q\le24$ on basis vectors and branch
destinations, and checks each of the two matched decoders on all 64
branch entries. The mismatched decoder must fix both diagonal
matrix units and send both off-diagonal matrix units to zero.
At moduli 3, 5, 6 and 10 it finds respectively 0, 0, 8 and 32 ordered
pairs of markers with mutually orthonormal branch families. These are
finite tests. The drawing rounds circle positions. The lift and
distance proofs above are written arguments. The
[independent review](referee-report-period-lift.md) records the focused
Lean and rendering checks.

## Where the information lives

The same distinction between a record and its underlying point matters
across the ten directions.

| Question | Relevant results and limit of the comparison |
| --- | --- |
| Can a position supply the history? | **1** [Fivefold depth](walls-depth-window.md) counts distinct local endpoints, with quadratic growth in fixed smaller central disks above the first critical radius. The histories here have just one endpoint. **2** The [tenfold fold](walls-ten-fold.md) retains displacement as an orbit label on a null image. It supplies no winding counter. |
| What can a detector certify? | **3** [Calibrated strips](tensor-strip-recovery.md) recover visible sites in a known countable universe with an injective projection. **9** [Projection gaps](critical-projection-height.md) separate suitable bounded words. Neither can separate identical sites. **5** [Positive detectors](physics-simplex-detector.md) control action on amplitudes. The exchanged decoder shows why checking probabilities alone misses a failure. |
| Is the finite register intrinsic? | **6** [Fivefold weak mixing](walls-weak-mixing.md) excludes nonconstant finite-dimensional invariant spaces for normalized area at and above the union threshold. This experiment records histories. **8** For the [continuous injective twist profiles with $0<|f(r)|,|g(r)|<1/2$ at positive radii](smoothing-invariant.md) there is no common invariant probability on the plane. A uniform control here is chosen separately. |
| What survives a change of period? | **10** [Periodic continuation](holonomy-periodic-series.md) fixes the scalar germ. **7** [Unit rank](physics-phase-sector.md) records the active characters. **4** [Erasure recovery](physics-phase-code.md) needs enough independent directions inside every active sector. The distance formula quantifies the extra freedom required. |
