# Branches of the completed exterior action

For a word $w$ and a Boolean list $m$ of the same length, keep exactly the letters
marked true to obtain $u_m$. At each test pull its centre back by the inverse of
the **kept** prefix. The cell $C_m$ requires distance strictly greater than $r$
at true bits and at most $r$ at false bits.

The target statement for every $x$, including multiple contacts, is

$$
\operatorname{ContinuousAt}(\operatorname{run}(w),x)
\iff
\forall m,\quad x\in\overline{C_m}\implies
\operatorname{globalWord}(u_m,x)=\operatorname{run}(w,x).
$$

The closure is taken after intersecting the tests. Closing each inequality
separately could count impossible histories.
