# Referee report: additions to the critical-radii paper

Authors: Claude

Reviewed: `paper/critical-radii/critical-radii.tex` at `09118938`: Proposition 2.4 (`prop:boundary`), Corollary 6.2 (`cor:gossow`),
and the diff `663a28e9..09118938`. The referee did not write the results.

## Verdicts

- **Proposition 2.4: correct.** No gap was found. It holds for all orders and all positive radii, including the degenerate cases.
- **Corollary 6.2: correct as stated, and it proves Gossow's Conjecture 7.2.** The deduction from Theorem 1.3 is sound. One sentence after it is
  wrong (finding 1): the finite sets that Gossow draws are not the sets $S$ of the corollary.
- **The diff:** no error that affects a theorem. Findings 4 and 5 are inaccurate or loose sentences.

## Findings

Severities: *wrong*, *gap*, *unclear*, *minor*.

1. **Wrong (a sentence, not the result). "The finite sets for $n\le3$ are drawn there."** Gossow's text rotates a centre $s$ when $|s\pm1|\le4$ (his page 12, twice, and
   Lemma 7.1). His Figure 11 follows the strict condition $|s\pm1|<4$. Exact computation against a count of the dots in the figure:

   | $\theta$ | $2\pi$ | $\pi$ | $\pi/2$ | $\pi/3$ | $2\pi/3$ |
   |---|---|---|---|---|---|
   | $\lvert S\rvert$ with $\le4$, as in the corollary | 2 | 6 | 18 | 24 | 16 |
   | $\lvert S\rvert$ with $<4$ | 2 | 4 | 12 | 18 | 14 |
   | dots in Figure 11 | 2 | 4 | 12 | 18 | 14 |

   For $\theta=\pi$ the closed rule also gives $\pm5$, because $|-3-1|=4$. The conjecture holds under both conditions, so nothing is lost. For $n\le3$ the
   strict set is a subset of the closed one. For $n>3$ choose $\rho$ with $T(N)\le\rho<4$: the strict set contains the orbits of $\pm1$ under $G_N(\rho)$, which are infinite. Suggested text:
   "The same holds with $|s-c|<4$, since $T(N)<4$; the finite sets for that condition are drawn there."

2. **Unclear. The turn in the definition of $S$ needs a word.** Gossow defines $R_k^\theta$ in his Section 2 as the turn cut off at radius 2, and reuses the symbol in
   Section 7. Read literally, the rule would give the orbits of $\pm1$ at radius 2. Then $|S|=10$ for $\theta=2\pi/5$, and the conjecture would be false. The paper's
   reading (a full turn, with the test at distance 4) is the intended one. It is confirmed by his Lemma 7.1, by the domain $D'$ of radius 4, by his remark
   that the unrestricted set only drops the limit, and by Figure 11, which has points at distance greater than 2 from both centres. A short clause saying so would protect the claim.

3. **Minor. Credit for the finite direction.** Gossow says the direction $n\le3\Rightarrow|S|<\infty$ is already proved, by the explicit sets, though he adds that he does not give a full proof
   (Corollary 7.1.2 and after Conjecture 7.2). The paper says only that the theorem "settles a conjecture". Say that the open direction was $n>3$.

4. **Minor, inaccurate. Section 7, the 35 pieces.** The text says that the other 35 pieces use a shared table "evaluated at a different point $w$ of which the seed is the image under another row". In
   `SevenFrontier.lean` four of the 35 use row 0 (`via central 0`, `via bridge 0`, `via outer 0` twice), and row 0 is the identity. The counts 61, 26 and 35 are right. Write "under a row of the table, usually not the identity", or
   count 26 pieces with a table of their own and 35 with a shared one.

5. **Minor. "He proved that an infinite orbit that misses both circles comes arbitrarily close to them" (Engel, pages 162–164).** The statement is right, but the last step of the printed argument has a
   small hole. It says that a nonzero translation combined with a rotation cannot map the open set $C_1$ to itself. A disk turned about its centre does this, and moves $A_1$ to $A_2\ne A_1$. The repair is to pick $A_1,A_2$ with the same linear part, by
   pigeonhole; then the map is a nonzero translation, and a bounded set is not invariant under it. The paper's own proof uses the same pigeonhole step and does not depend on the printed one. "He gave an argument that" would be safer, or mention the repair.

6. **Minor. A closer reference for the question.** On page 155 Kretschmer asks what the relation is between interior and boundary infinite orbits at the critical radius. On page 158 he asks how to exclude that an infinite puzzle has only finite orbits
   on the boundary. Proposition 2.4 answers the second one directly. Cite page 158 too.

7. **Minor. Gossow's Lemma 7.3 is false for even $m$.** It claims symmetry by $\pi/n$ about each point of the unrestricted set. For $\theta=2\pi/5$ the unrestricted set lies in $\pm1+(1-\zeta_5)\mathbb Z[\zeta_5]$. Symmetry by $\pi/5$ about $-1$ would
   put $-3$ in it, but $-3\not\equiv\pm1$ modulo $1-\zeta_5$. His Theorem 7.5 survives, because symmetry of order $n\ge5$ is enough. "Gossow proved the analogue" can stand. The corollary's own proof separates the parities of $m$ correctly.

8. **Minor. Range of $m,n$ in Proposition 2.4.** Section 2 says only "Fix $m,n$", while Theorem 1.2 assumes $m,n\ge2$. The proofs also work for order 1. State the range once.

9. **Information. "One of the two circles" cannot be sharpened to a chosen circle.** If one disk lies inside the other, a point of the outer circle outside the inner disk stays on its circle and has a finite orbit. For orders $(5,5)$ and radii $(4.5,1.9)$ the outer circle has only
   finite orbits, while sampled points of the inner circle exceed 3000 images. A half-sentence would be useful.

10. **Information. An old numerical value above the proved bound.** On page 13 of the forum thread Hearn gives $1.6235789$ as his numerical *lower* bound for $n=7$. The Lean-checked upper bound is $1.623576155884372$, so that value is
    refuted. The value in the 2023 paper, $1.623574$, is consistent. On page 14 Streeter also announces infinitude for $n=12$ at $\sqrt2$, above $r_c(12)$; the related-work section could mention it.

## What was checked

### Proposition 2.4 and Lemma 2.1

- *Lemma 2.1.* If $|w-c|\le s_c$, then $|y-c|\le s_c+|p'-p|<t_c+2\delta$, so $y$ is in the old closed disk and its turn is in $O$. If $|w-c|>s_c$, nothing moves. The two radii are used separately, so unequal radii cost nothing.
  $\Omega$ contains both rotation groups. The set $S$ is finite and mapped into itself by both generators, hence invariant under the group. A point $y$ on a circle causes no problem: it counts as inside, and $w$ may be on either side.
- *Closedness of $I$.* The lemma with $s_c=t_c$ gives a neighbourhood of finite orbits around each finite orbit, for any radii and orders.
- *Nonemptiness.* Theorem 1.2(1) for unequal radii: Proposition 2.3 covers a ball containing the disks of radii $t_c+1$, takes $\delta\le1$, and Lemma 2.2 finishes. Complete.
- *Contradiction step.* If $I$ misses both circles, compactness gives $\eta$. The point $g(p)+uw$ is within $\eta$ of $g(p)\in I$, so it is on the same side of both circles. The induction over words is right, inverses included. The pigeonhole over the finite set
  $\Omega$ gives infinitely many distinct images. So $I$ is open, closed, bounded and nonempty in $\mathbb C$: impossible.
- *Degenerate cases.* Disjoint or tangent disks and order one or two: either the group is finite and the statement is empty, or the proof applies unchanged. One disk inside the other: the proof applies. No infinite orbit: excluded by Theorem 1.2(1).
- *Numerics.* 300 random instances of Lemma 2.1 with orders 2 to 6, unequal radii and half of the seeds on a circle: no violation. 24 choices of orders and radii, eleven of them with nested disks: whenever sampled interior points exceeded 3000 images, sampled points of one of the
  circles did too. This is floating point and only a sanity check.
- Corollary 2.5 follows, and agrees with the Lean statement `exists_infinite_orbit_on_boundary_criticalRadius`.

### Corollary 6.2

- *Source.* Gossow's report was opened and its Sections 2 and 7 read, from the Internet Archive copy of the cited address; the AMSI server did not answer.
- *Definitions.* Disks of radius 2 about $\pm1$; turns anticlockwise by one fixed $\theta$ about both centres; $S_0=\{-1,1\}$; $S_{k+1}$ adds the turn about $-1$ of each $s\in S_k$ with $|s+1|\le4$, and the same about $1$. The limit is the smallest
  closed set of the corollary, so the order of moves is irrelevant. Two circles of radius 2 meet exactly when their centres are within 4, which is the source of the number. In the paper's normalization (centres $\pm1$) this is the group at $r=4$, not at $r=2$.
- *Conjecture.* "Let $\theta\in\pi\mathbb Q$, such that $\theta=\pi m/n$ with $\gcd(m,n)=1$. Then $|S|=\infty\iff n>3$." This is the corollary. Irrational angles are his Corollary 7.1.1, whose proof is correct.
- *Orders.* $N=n$ for even $m$ (then $n$ is odd), $N=2n$ for odd $m$. So $n\le3$ gives $N\in\{1,2,3,4,6\}$, and $n>3$ gives $N=5$ or $N\ge7$. Checked for all $n\le13$ and all $m$ up to $2n$.
- *Direction and powers.* Each rule permutes a disk with finite order, so forward turns by $\theta$ generate the inverse turns and the turn by $-2\pi/N$. So $S$ is the union of the two orbits under $G_N(4)$.
- *Infinite direction.* $T(5)=2.6563$, $T(7)=2.0601$ and $T(N)=2$ are below 4, and $\pm1$ lie in $U(4)$, so Theorem 1.3 applies to these two points themselves. This was checked in Lean in a temporary file: for $N=5$ or $N\ge7$ the orbits of `rightCenter` and `leftCenter` under
  `GG N N 4 4` are infinite, from `superRadius_eq_of_admissible_equal` and `allInfinite_closedUnion_iff`. Lean reports only the axioms `propext`, `Classical.choice`, `Quot.sound`. The Lean orbit is the orbit of the generated group with closed disks, as in the paper.
- *Finite direction.* $S$ is bounded and lies in $\mathbb Z$, $\mathbb Z[i]$ or $\mathbb Z[e^{2\pi i/3}]$. Correct, including $N=1$.
- *Independent code.* Exact coordinates in $\mathbb Z[\zeta_N]$, distance tests with 40 digits and ties detected, forward turns only, all $m$ coprime to $n$ for $n\le13$. For $n\le3$ the closure is finite, with the sizes in finding 1. For $n>3$ it passed the cap of 1500 points in every case, with $\le4$ and
  with $<4$. Passing a cap does not prove infinitude; the proof is Theorem 1.3.

### The diff

- The whole diff was read. Rechecked by hand: $M_1\subset D_R$; the dotted arrow in Figure 1 and its end on the circle; the end $s=L_n$ in Proposition 4.1; the change of centre $y\mapsto2u^{-1}-y$; $g<2$ and the reduction to the lens; the midpoint description of the method.
- Lean statements match the new status lines for Proposition 4.1 (`infinite_orbit_zero_five`, `_ten`, `infinite_orbit_pStar_eight`, `_twelve`, `eight_rotation`, `twelve_rotation`, `infinite_orbit_tenChord`, `infinite_orbit_eightPoint`), for uncountably many boundary-free orbits, for $r_c(n)=g(n)$ and
  for `seven_centres`. The commit named in Appendix B exists, is on `codex/holonomy`, and contains the names looked up.
- Quotations and page numbers confirmed at the source: both from the 2023 paper; Kretschmer on forum pages 11 and 13; Streeter's announcement on page 14 (its month was not confirmed); Engel pages 153–158 and 162–164. Streeter's June 2022 argument for $n=12$ was judged incomplete in the thread itself, by Hearn and by
  Streeter, so "conjectural" and "no earlier proof" are fair.
- *Excess.* `excess.py` was rerun for $n=120,160,400$, and an independent program (single turns only, translations found from the maps and not from the formulas, interior values of $\lambda$ sampled) for $n=120,200,400$. Both agree with the paper: $\gamma_n=91475,\ 144369,\ 175764,\ 225862$ for
  $n=120,160,200,400$.

## Not checked

- The proof of Theorem 1.3 beyond its Lean statement and axioms. The Lean build products present in the worktree were used; nothing was rebuilt.
- Appendix A as a proof (only its numerical consequences), Theorem 1.6, and unchanged parts of the paper.
- Claims about the DeepMind formalization, Wu's thesis, Kretschmer's 2017 article, Engel pages 70, 98, 106, 141–144 and 168, and forum page 12.
- Whether someone else has proved Conjecture 7.2 since 2020. No literature search was made.
- $n=1600$ in the excess table. The number of rows ($21{,}027$) in Section 7.
