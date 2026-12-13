# Walks confined to the two middle levels

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

In a generic pentagrid, any two labels of weight two or three with
physical norm at most $B$ can be joined by a walk using only those
levels, within physical radius $B+12$. Each unit step adds or removes
one basis vector, so the two weights alternate. See
[the bounded detour theorem](../../TDCSG/Walls/DeepDetour.lean).

Start with a [grid walk](../../TDCSG/Walls/PentagridWalk.lean) inside
radius $B+10$. The only possible weights are one through four. Hence
any departure from the middle levels is a two-step excursion through
level one or four. Replace these independently, using the
[walk reduction](../../TDCSG/Walls/PentagridDeepWalk.lean). The extra
radius need only accommodate a single replacement.

## A detour at level one

Suppose the middle label of an excursion is $b$ of weight one.
The endpoints are $b+e_i$ and $b+e_j$. If $i=j$, erase the excursion.
Otherwise write $w=I(b)+u$ in the unit pentagon $K$ and let
$d_i=\zeta^i$, $\tau=\varphi-1$, $C_i(w)=\operatorname{Re}(w\overline{d_i})$.
The internal windows for levels two and three are $-\varphi K$ and
$\varphi K$.

Up to reversing the path, $j=i+1$ or $j=i+2$. The
[pentagon inequalities](../../TDCSG/Walls/DeepPentagon.lean)
give the following choices.

* For $j=i+1$, the internal shift $d_i^2+d_j^2$ is a vertex direction
  scaled by $\tau$. Adding it to $w$ stays in $\varphi K$. Pass through
  $b+e_i+e_j$ in two steps.
* For $j=i+2$, put $m=i+1$. If $C_{2m}(w)\ge\tau/2$, then
  $w+d_i^2+d_j^2=w-\varphi d_{2m}\in\varphi K$. The same two-step
  choice works.
* If $C_{2m}(w)\le\tau/2$, then $w+d_m^2\in-\varphi K$. Pass through
  $b+e_m$, using two adjacent-direction detours of two steps each.

All intermediate projections are within two unit steps of $P(b)$.

## A detour at level four

Replace each label $a$ by $\mathbf1-a$, the displacement by $-u$,
and each grid point $x$ by $-x$. The closed-strip conditions are
preserved, projections change sign and weight $n$ becomes $5-n$.
Apply the level-one construction and reflect its walk back.
