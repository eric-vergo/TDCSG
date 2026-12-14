# How many prime logarithms can a clock realize?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**A clock reading two consecutive symbols of the logistic four-shift
can realize nonzero multiples of $\log p$ for at most 13 distinct
primes on closed orbits.** The same bound holds after a common
rescaling and a telescoping correction depending on the disk position.
Allowing arbitrarily long lookahead changes the answer. One positive
continuous clock on the survivor has periodic readings with total
$\log n$ for every integer $n\ge2$.

A roof assigns an elapsed time to each step. In a proposed direct
[trace interpretation](physics-spectral.md#the-separate-arithmetic-test),
one would need prime-power times $k\log p$ with specified weights.
The first result tests which times can occur. The second shows how
easily the wrong extra times can enter. Neither result addresses
self-adjointness or the distribution of zeros.

## Finite time menus and closed walks

[**SpectralRoof**](../../TDCSG/Physics/SpectralRoof.lean) proves the
following results in `TDCSG.Physics.Spectral`.

1. `linearIndependent_log_primes` gives rational independence for
   the family indexed by **all** primes. Mathlib's
   `LinearIndependent.iff_fractionRing` clears denominators in each
   finite relation. Split an integer relation with coefficients $a_p$
   into its positive and negative parts. Exponentiation equates the
   natural products $\prod p^{a_p^+}$ and $\prod p^{a_p^-}$.
   Comparing each prime exponent gives $a_p^+=a_p^-$.
2. Suppose $S\subseteq\mathbb R$ is a finite-dimensional rational
   vector space. For each distinct prime $p$ allow its own nonzero
   integer $k_p$. If $k_p\log p\in S$ then $\log p\in S$. Hence
   there are at most $\dim_{\mathbb Q} S$ such primes
   (`prime_card_le_finrank`). For the rational span of $m$ real
   numbers this gives at most $m$ (`prime_card_le_menu`). In
   particular, multiplying all step times by one real constant still
   leaves at most $m$ generators.
3. Let $E,V$ be the edge and vertex sets of a finite directed
   multigraph. Map each edge to its head minus its tail in
   $\mathbb Q^V$. The kernel in $\mathbb Q^E$ is the **cycle space**.
   The image of the traversal counts of any path is the last vertex
   minus the first. Closed walks therefore give vectors in the kernel.
   Taking the dot product with scaled edge times maps this kernel
   rationally linearly to $\mathbb R$. Adding $u_{j+1}-u_j$ to
   each tick changes nothing if $u_n=u_0$. Thus the number of
   distinct primes is bounded by the cycle dimension
   (`prime_card_le_cycles`). The potential $u$ can use information
   invisible to the graph.
4. Suppose the graph is connected after forgetting orientations.
   Add one root basis vector to the span of the incidence columns.
   Membership of a vertex basis vector then propagates along each
   edge in either direction. This gives the whole vertex space.
   The root vector lies outside the original image since its
   coordinate sum is one. Hence the cycle dimension is
   $|E|-|V|+1$ (`cycleSpace_rank`).
5. For $q\ge1$ symbols, use blocks of $d+1$ symbols as edges from
   their length-$d$ prefix to their length-$d$ suffix. Appending
   $d$ copies of one symbol reaches a common root. The prime bound
   is $q^{d+1}-q^d+1$ (`block_rank`, `prime_card_le_blocks`).
   For $q=4$ the bounds for one, two and three symbols are $4,13,49$.

### Sharpness for positive edge times (written proof)

On a strongly connected graph **any** list of $r=|E|-|V|+1$
distinct primes can be represented if their multipliers are free.
For $r=0$ the claim is empty. Otherwise every edge lies on a
directed cycle. Summing one such circulation per edge gives a
strictly positive circulation. By adding a sufficiently large
multiple of it, write any rational circulation as the difference
of two nonnegative ones. Each positive edge in a nonnegative
circulation can be followed by another until a vertex repeats.
Subtract the least count on the resulting simple cycle. At least
one edge leaves the support, so iteration decomposes the circulation.
Choose $r$ simple directed cycles forming a rational basis.

Let $A$ be the matrix of their count rows. A nonsingular minor gives
a fixed real right inverse $B$. Give all edges time $L$. Round each
component of $A(L\mathbf1)$ to the nearest multiple of the
corresponding $\log p_i$. The rounding error vector $e$ satisfies
$|e_i|\le(\log p_i)/2$, independently of $L$. The times
$L\mathbf1+Be$ give the rounded lengths exactly and are strictly
positive for large enough $L$. This includes the full block graph,
where appending the target word connects any two vertices. The proof
chooses the times using the prime list. It gives no reason for
geometrically fixed edge times to attain the bound.

## Three applications checked in Lean

[**SpectralRoofApplications**](../../TDCSG/Physics/SpectralRoofApplications.lean)
keeps the roles of symbolic labels, physical times and state entropy separate.

* [The fixed logistic word](smoothing-horseshoe.md) has entropy at
  least $\log4$ per word for either common sign, nonzero common order
  and $0<h\le1/100$. Every periodic disk point gives a periodic code.
  `prime_card_le_logistic` applies the block bound using only this
  direction, even for a potential on the entire plane. Its implication
  holds for any width where a closed point is supplied. Counting
  letters gives one time $4m$ per word of order $m$.
* [The two golden suspensions](../suspension.md#6-three-clocks-on-the-golden-chords)
  have unit return counts and prescribed letter counts
  $5n+\lfloor x+n\alpha\rfloor$ and $4n+2\lfloor x+n\beta\rfloor$
  for $0\le x<1$. `prime_card_le_golden` uses the actual concatenated
  [word lengths](../../TDCSG/Suspension/ClockPath.lean). With one
  common unit the union of these clocks can represent multiples for
  at most **one** prime, even using arbitrary finite segments and
  exact seam hits. This avoids assuming periodic base orbits of the
  irrational rotations.
* [Prime quotient Bell pairs](physics-primes.md) have Rényi-2 entropy
  $\log p$ in natural units. `prime_card_le_bell` applies the menu
  bound to any selection of available readings at distinct primes.
  The four choices at 11 all give the same time. Already the
  entropies at 5 and 11 cannot both be obtained from one rational
  line. An entropy label alone supplies no periodic orbit.

## A positive clock with unbounded lookahead

[**SpectralRoofMarker**](../../TDCSG/Physics/SpectralRoofMarker.lean)
uses a marker $M$ and bits $0,1$. Put $L=\log2$. A bit costs $L$,
or $L/2$ if the next symbol is a marker. At a marker take the time

$$
\frac L2+\log\left(1+\sum_{j=1}^{k} b_j 2^{-j}\right),
$$

with bits up to the next marker or forever. Lean defines this clock
on all streams. For the cycle interpretation below restrict to streams
without adjacent markers. Every tick is at least $L/2$
(`Marker.tick_lower`). Agreement at positions $0,\ldots,k$ for
$k\ge1$ changes the tick by at most $2^{-k}$ (`Marker.tick_variation`),
by a geometric tail bound and $\log(1+x)-\log(1+y)\le x-y$ for
$x\ge y\ge0$.

The primitive cycle repeating $M b_1\ldots b_k$ with $k\ge1$ has
total time
$$
kL+\log\left(1+\sum_{j=1}^k b_j2^{-j}\right)
=\log\left(2^k+\sum_{j=1}^k b_j2^{k-j}\right).
$$
There is one marker per period, so no shorter period is possible.
Stripping the low bit recursively constructs the word for every
$n\ge2$ (`Marker.binary_exists`, `Marker.realizes`). No finite menu
even spans these sums (`Marker.escapes_menu`). This also rules out
any finite-block roof modified by a coboundary.

`Marker.logistic_readout` pulls the clock back through the actual
continuous code on the logistic survivor. The labels $(1,0),(1,1)$
give bits, and either label starting with zero gives a marker.
Choosing $(0,0)$ for every marker suffices. Surjectivity gives a seed
for each periodic itinerary. **Its time readings repeat** and sum to
$\log n$ over the displayed period. This Lean conclusion allows a
smaller period of the readings and gives no return equation on the seed.

## What the primitive cycles contribute (written proof)

On the three-symbol shift with adjacent markers forbidden, any
period containing markers splits into nonempty binary blocks with
one leading marker each. Its time is the log of a product of integers
at least two. A period without markers has time $mL$ for some $m>0$.
Thus the positive period sums are exactly $\{\log n:n\ge2\}$. The
single block $M10$ already gives a primitive time $\log6$, which is
absent from prime-power support. There is also a different primitive
cycle joining the blocks for 2 and 3 at the same time.

For real $s>1$ with $\zeta(s)<2$, define the weighted orbit product
over primitive symbolic orbits $\gamma$ of time $\ell(\gamma)$ by
$$
Z(s)=\prod_\gamma (1-e^{-s\ell(\gamma)})^{-1}.
$$
The marker-free part of $\log Z$ is
$\sum_{m\ge1}(2^{1-s})^m/m$, by counting binary words with a
distinguished starting position. The marked part is
$\sum_{m\ge1}(\zeta(s)-1)^m/m$. Indeed, each ordered list of $m$
return blocks has weight the product of their $n^{-s}$, and there is
exactly one block per integer $n\ge2$ by uniqueness of binary
expansion. A primitive necklace of $d$ blocks repeated $j$ times
gives $d$ distinct ordered lists of length $dj$, hence coefficient
$1/j$ as in the logarithm of its product factor. The same reasoning
applies to binary words. Both series converge absolutely here, giving
$$
Z(s)=\frac{1}{(1-2^{1-s})(2-\zeta(s))}.
$$

The [separate contraction argument](referee-report-cycle-plates.md)
gives **two** periodic lifts in the strip survivor for each pointed
periodic four-symbol word, one per constant half-step sign. For each
sign every prescribed strip determines a unique winding and hence a
unique fixed vector in the contracting cube. A smaller period of the
lift would shorten its code. On the selected three labels with adjacent
markers forbidden, this gives the square of the displayed product when
both signs are counted. This inference uses the written contraction
argument. The formula excludes the duplicate marker label, adjacent
markers and all other disk orbits.

The control clock deliberately encodes all binary integers. A geometric
candidate would have to explain its times and cancel the extra composite
terms with derived weights. A next test is to compute period sums of a
fixed smooth geometric observable on the two lifts of $M10$ and of the
two-block orbit for $2,3$, checking sign dependence and multiplicity
before attempting a trace identity.

## Reproduction

Run `lake build TDCSG.Physics.SpectralRoofApplications` and then
`lake env lean` on the following block. The examples check the
two-symbol bound, both exact seams, the order-five readout at the
largest certified width, the one-bit control and the pair of available
prime quotient entropies. The axiom reports should list only
`propext`, `Classical.choice` and `Quot.sound`.

```lean
import TDCSG.Physics.SpectralRoofApplications

open TDCSG.Physics.Spectral TDCSG.Smoothing TDCSG.Suspension TDCSG.Five.PrimeModes
open TDCSG.PermutationWires Real
open scoped Classical
example : Module.finrank ℚ (cycleSpace (blockStart (A := Horseshoe.Letter) 1) (blockEnd 1))
    = 13 := by
  have h := block_rank Horseshoe.Letter 1
  rw [show Fintype.card Horseshoe.Letter = 4 by decide] at h
  omega

example (c : ℝ) (k l : ℤ) (hk : k ≠ 0) (hl : l ≠ 0)
    (h₅ : k * log 2 = c * clock 5 1 alpha (1 - alpha) 1)
    (h₁₀ : l * log 3 = c * clock 4 2 beta (1 - beta) 1) : False := by
  have hα : 1 - alpha ∈ Set.Ico 0 1 := by constructor <;> linarith [alpha_mem_Ioo.1, alpha_mem_Ioo.2]
  have hβ : 1 - beta ∈ Set.Ico 0 1 := by constructor <;> linarith [beta_mem_Ioo.1, beta_mem_Ioo.2]
  let p : Bool → ℕ := fun i ↦ if i then 2 else 3
  have hp : ∀ i, (p i).Prime := by decide
  have hi : Function.Injective p := by intro a b; cases a <;> cases b <;> simp [p]
  suffices Fintype.card Bool ≤ 1 by simp at this
  apply prime_card_le_golden hp hi c
  rintro (_ | _)
  · exact ⟨l, 1, 1 - beta, hl, hβ, Or.inr (Or.inr (by simpa [p] using h₁₀))⟩
  · exact ⟨k, 1, 1 - alpha, hk, hα, Or.inr (Or.inl (by simpa [p] using h₅))⟩

example : ∃ t : ℂ → ℝ, ContinuousOn t (Horseshoe.survivor (-1) (Horseshoe.turns (1 / 100))) ∧
    ∃ (z : ℂ) (r : ℕ), z ∈ Horseshoe.survivor (-1) (Horseshoe.turns (1 / 100)) ∧ 2 ≤ r ∧
    Function.Periodic (fun i ↦ t ((Horseshoe.word (-1) 5 (1 / 100))^[i] z)) r ∧
    ∑ j ∈ Finset.range r, t ((Horseshoe.word (-1) 5 (1 / 100))^[j] z) = log 11 := by
  obtain ⟨t, ht, _, he⟩ := Marker.logistic_readout (by decide : 5 ≠ 0)
    (by norm_num : |(-1 : ℝ)| = 1) (by norm_num : (0 : ℝ) < 1 / 100) le_rfl
  exact ⟨t, ht, by simpa using he 11 (by decide)⟩

example : (∃ w : Marker.Stream, Function.Periodic w 2 ∧
    (∑ j ∈ Finset.range 2, Marker.tick (fun i ↦ w (j + i))) = log 3) := by
  refine ⟨_, Marker.repeatBlock_periodic (fun _ ↦ true) 1, ?_⟩
  rw [Marker.repeatBlock_time _ (by decide), Marker.binary, Finset.sum_range_one]
  norm_num
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

example (t : Unit → ℝ) : ∃ (p : Bool → ℕ) (_ : ∀ i, Fact (p i).Prime),
    ∃ f : ∀ i, Reading (p i), ¬ ∀ i, renyiTwo (bell (f i)) * log 2 ∈
      Submodule.span ℚ (Set.range t) := by
  let p : Bool → ℕ := fun i ↦ if i then 5 else 11
  let hp : ∀ i, Fact (p i).Prime := fun i ↦ ⟨by cases i <;> decide⟩
  have hi : Function.Injective p := by intro a b; cases a <;> cases b <;> simp [p]
  have hf : ∀ i, Nonempty (Reading (p i)) := fun i ↦ by
    rw [nonempty_reading]
    cases i <;> decide
  refine ⟨p, hp, fun i ↦ Classical.choice (hf i), ?_⟩
  intro h
  suffices Fintype.card Bool ≤ Fintype.card Unit by simp at this
  apply prime_card_le_bell hi t (fun i ↦ Classical.choice (hf i))
  exact fun i ↦ ⟨1, one_ne_zero, by simpa using h i⟩

#print axioms linearIndependent_log_primes
#print axioms prime_card_le_finrank
#print axioms prime_card_le_menu
#print axioms prime_card_le_cycles
#print axioms cycleSpace_rank
#print axioms block_rank
#print axioms prime_card_le_blocks
#print axioms prime_card_le_logistic
#print axioms prime_card_le_golden
#print axioms prime_card_le_bell
#print axioms Marker.tick_lower
#print axioms Marker.tick_variation
#print axioms Marker.realizes
#print axioms Marker.escapes_menu
#print axioms Marker.logistic_readout
```
