# Referee report: the critical-radii paper

Authors: Claude

Object: [critical-radii.tex](../../paper/critical-radii/critical-radii.tex) at commit `663a28e9`.
The referee did not write the paper. Severity is one of *wrong*, *gap*, *unclear*, *minor*.

## Verdict

No error was found in any statement of a theorem, lemma or proposition, and no gap was found in any
proof that the paper presents as complete. Every Lean theorem listed in the paper's table says at least what the
corresponding sentence says, apart from the citation issue in finding 3. Two side remarks are wrong
as written: one sentence of the introduction and one numerical sentence. Neither is used in a proof.

## Findings

1. **Introduction, "The method". Wrong (informal summary only).** "Every step that changes the
   corrected counter crosses the origin in a short interval." The proofs show that the *midpoint* of such a
   step lies in a short interval about the origin. The step itself need not cross the origin. Counterexample for
   $n=8$, $R$ close to $R_8=0.8557$: take $v$ with $(x,y)=(0.843,0.100)$ and the $A$-step to
   $(0.136,-0.607)$. Both ends are in the disk and unmarked, so $H$ changes, and $x$ stays positive. For $n=5$
   the midpoint may be as far out as $L/2-\eta$ with $L/2=0.559>1/2$, so a step of
   length one can also stay on one side. The next sentence ("no crossing point in that interval") has the same fault.
   Repair: say "has its midpoint in a short interval around the origin".

2. **Section 8, last sentence. Wrong at the lower end of the stated range, and without a source.** "For
   $120\le n\le1600$ the required excess over $g(n)$ was about $1.8\cdot10^5\,\theta^6$." An independent run of the
   appendix construction, following the orbit and taking the largest value of all disk tests minus $g(n)$, gives
   the excess divided by $\theta^6$ as

   | $n$ | 120 | 130 | 140 | 160 | 200 | 400 | 800 | 1600 |
   | --- | --- | --- | --- | --- | --- | --- | --- | --- |
   | excess$/\theta^6$, in $10^5$ | 0.91 | 1.12 | 1.08 | 1.43 | 1.75 | 1.83 | 1.83 | 1.83 |

   So the figure is right for large $n$ and about twice too large at $n=120$. A search of the notes found no record of
   the run the paper refers to. Repair: "increases from about $0.9\cdot10^5$ at $n=120$ to $1.8\cdot10^5$", with a source.

3. **Proposition 5.1, its status line, and its row in the table of Lean names. Unclear.** The row says "In full".
   `Suspension.fiveChord` and `Suspension.tenChord` are definitions (records of checked data), not
   theorems. Their validity fields are stated only at `criticalRadius n`, not for every $r\ge\rho_n$. They
   do not state the infinite orbits, and neither do `eight_rotation` and `twelve_rotation`, which do cover all $r\ge\rho_n$.
   The missing parts exist elsewhere in the library, at least in part: `WordValid.mono` or the theorems
   `applyWord_word₁` and its companions for larger radii, `SC.TenCover.infinite_orbit_tenChord` and `infinite_orbit_eightPoint` (in `SC.EightCover`) for orbits at the critical radius.
   The row should cite those or say what is left to the written argument. No false claim about the mathematics results.

4. **Proposition 5.1, last sentence. Minor.** The rotation is stated for $0\le s<L_n$, but the conclusion is about "every point of the
   segment". The end $s=L_n$ is covered because the last row of the word table holds on a closed interval and sends
   $L_n$ to $\alpha_n$. One clause would say so.

5. **Section 7, outline of the lower bound. Unclear.** "For each piece a finite table lists affine maps
   … that contain the identity." In the formal proof 35 of the 61 pieces use one of three shared tables, evaluated at a
   different point $w=v^{-1}(z)$, where the seed is a row other than the identity. The conclusion is the same.

6. **Section 6, outline for $n\ge8$. Minor.** "A move of the lens sends $y$ to $2u-y$" is true only in coordinates that
   turn with the point. With $w=c(1-y)$ in fixed coordinates a turn by $u$ gives $y'=2-uy$. Add "after a rotation of $y$".

7. **Section 8, proof of $r_c(n)\ge g(n)$. Minor.** Two short steps are used without mention: $g(n)<2$, so
   that neither centre is in the lens; and "if $O$ is infinite, so is $O\cap K$",
   which holds because each point of $O$ outside $K$ is a turn of a point of $O\cap K$ about one centre, or else $O$ is a
   single finite orbit of one rotation. Both are immediate.

8. **Section 4.2, definition of the marks. Minor.** $M_1$ is defined as a set of points $v$ without saying $v\in D_R$. It
   is in fact contained in $D_R$, since $|x|\le1-T<\frac12<T\le x+1$ there.

9. **Figure of the caps, $n=8$. Minor.** The dashed lines at $y=\pm0.187$ are not explained. They play the role of
   $\pm Y$, but $Y=0.0607$. The caption says that the caps are widened but not that these lines are moved. The step that
   reaches the circle at the critical radius goes from $(X-1,Y)$ to $(X-1+A,Y-U)$, that is downwards from the upper corner. The
   dotted arrow shows the upward step, which misses the circle by more.

10. **Notation. Minor.** $K$ is the lens in Section 8 and a constant in the appendix. $B$ is a rotation, a step length and a radius, and
    $c$ is a centre in Section 3 and a cosine in Section 4.1.

## What was checked, and how

**Attainment (Section 2).** Read line by line. The stability lemma handles rims correctly: closed disks,
radii only increased, and the choice of $\delta$ excludes points just outside. The invariant set has at most $|O||\Omega|$ points. The
argument does not use equal radii, so the written extension of part (1) is valid. Part (2) is stated for equal radii only,
as proved. The boundary corollary uses compactness of the set of infinite-orbit points correctly.

**Barrier lemma and its uses (Sections 3 and 4).** The density argument gives good levels of both signs beyond every bound, and
the bound with $\eta$ fails there for every $k$. For $n=5$ all identities for $v_*$, the expansion about $v_*$, the leaf
estimate for $\zeta^{\pm2}$, the counter argument and the formula for the midpoint were rederived. For $n=8,10,12$ every equality was recomputed to 50
digits (residuals below $10^{-49}$) and every strict inequality has a positive margin. The smallest is $X<R_n$: 0.0022, 0.0023, 0.0053. The
step table was compared with the roots of unity. Each case of the marking lemma was redone, including disjointness of the marks,
the horizontal exchange and both signs of the $A$-step. Strictness at the rim is supplied by $R<R_n$ and the
choice of $\eta$. As a sanity check, sampled orbits at $\rho_n-0.02$ all closed up. At $\rho_n-0.004$ all closed up except one seed each for $n=8$ and $n=10$, which reached the
cap of 200,000 points, so that test is inconclusive for those two.

**Segment rotations (Section 5).** Every row was recomputed with a new script in exact arithmetic in
$\mathbb Q(\zeta_5)$, $\mathbb Q(\zeta_8)$ and $\mathbb Q(\zeta_{12})$. Equality was decided exactly, and signs of nonzero numbers at 60 digits. For
all 15 words: each letter acts on both ends of its interval, rim contacts included; the exponent sum is a multiple of $n$; the shift is
the listed one; the intervals tile $[0,L_n]$; the switch is at $L_n-\alpha_n$. $P_8$ and $P_{12}$ lie exactly on the left circle. Validity for every
$r\ge\rho_n$ follows because the points tested do not depend on $r$. The Lean words for orders 8 and 12, freely
reduced, equal the printed ones. All 1,500 plotted points in the orbit figure lie in the orbit of $0$.

**Second threshold (Section 6).** The polygon computation, $\max(2,N_n)=T(n)$, and the implication from one dense orbit to all orbits infinite are
correct, so the three orbit conditions fail below $T(n)$. In the outline, the four order-five words were
checked at all vertices (valid at $S$, with images of modulus at most $1/2$), as were $S-\sqrt{3+\varphi}=0.5073$ and
$T(7)-B=0.4365>0.43$. All of 3,000 random points reached the order-five triangle.

**Order seven, doubling, large orders.** The deduction from the certificate is valid. The doubling proof is valid, including the
condition $4s^2\le h^2+4$ and both inclusions. The proof of $g(n)\le r_c(n)$ is valid. The formula for $\kappa$, the threshold $n\ge25$ for $1<\tau<2$ and
the count $208+64=272$ are consistent. Four-block paths have excess at most $47.3\,t^4$ for $n=25,30,60,200$.

**Appendix.** All identities were rederived by hand: $F=-BA$, $Q_\sigma L_s=R_{s+\sigma}$, the long return with $C_j$, the
range $a_j\le|u|\le\pi$, the involutions, $\Delta$, and the expansion with $-\frac7{12}$. The constants are uniform: $k$ stays in
$[\frac12,1)$, $j<5$, the number of maps $J_j$ is fixed, and the bound on the disk tests does not depend on the step $l$. The construction was also run
at 40 digits for ten orders from 120 to 1600. The formulas for $J_j$, $v$ and $\tau v$ held at each step.

**Lean statements.** The listed theorems, and `criticalRadius_eq_norm_two_sub_exp_iff`, which the text uses without naming,
were elaborated in this worktree. Each axiom printout shows only `propext`, `Classical.choice`, `Quot.sound`. Definitions of the group, orbit,
disks, critical radius, `firstRadius`, `superRadius`, the density predicates, `Admissible` and `necklaceRadius` were
read. The hypothesis "some radius gives an infinite group" was confirmed in Lean to hold for $n=5$ and all $n\ge7$. The
contraction bound $|C|<1$ is not part of `seven_copy`, but follows in the same file through `scaled_centres`.

**Labels.** The arguments for the upper density bounds, the order-seven lower bound and the large-order upper bound are labelled as
outlines. The unequal-radius case and the sixth-order theorem are labelled as written proofs.

**Source paper.** Through a machine-extracted copy of arXiv 2302.12950, the seven numerical values, the three closed forms, the
quotation, the footnote on the critical radius and the open questions agree with what the paper attributes to it.

## What was not checked

1. The Lean proofs themselves, beyond elaboration against the existing build and the axiom printout. The library was not rebuilt from
   scratch, and the order-seven certificates were not recomputed independently.
2. The parts given only as outlines: density at and above $T(n)$, the four order-seven words (not printed), the
   height argument for $n\ge8$, and the claim that $208t^4$ suffices for every $n\ge25$. For these the
   evidence is Lean.
3. The remark that $|h_j|=O(1/(\rho_5^2-r^2))$, which cites the notes.
4. References other than arXiv 2302.12950, including Engel's page numbers, the attributions to Enright and Hearn, the thesis, and the claims that no
   earlier proof exists.
