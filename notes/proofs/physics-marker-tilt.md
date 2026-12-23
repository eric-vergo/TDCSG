# Improving the ten-column encoder with a marker guess

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On the reflected 27 rows, a route has probability $|a_r|^2$ and appends a unit
marker $z_r$. The decoder measures the marker with a finite rank-one frame,
guesses the route, then applies the original sector decoder. Write $q$ for the
total probability of a wrong guess. The original encoder has entanglement
infidelity $9q/50$ on the maximally mixed ten-dimensional input. The new
encoder attains
$$
L(q)=\frac9{50}\left(1-\sqrt{\frac{1+(1-2q)^2}{2}}\right).
$$
This is strictly smaller for every $q>0$ with the same test and complete
decoder. A second adjustable amplitude pair further reduces the error for
$0<q<1$. [Original bound](physics-marker-rate.md)
[Exact scores and improvements](../../TDCSG/Physics/MarkerTilt.lean)

## The two logical modes

Let $d=1/\sqrt2$ and let $S$ exchange logical columns eight and nine, numbered
from zero. The antisymmetric projection is $P=(I-S)/2$. The symmetric
projection on the same pair is $Q$. The first eight modes have amplitude $d$
in each of the two erased sectors. The last pair has amplitudes $(u,v)$ on
$P$ and $(b,c)$ on $Q$, ordered by sector. The two sector maps are orthogonal
isometries. Each amplitude pair having squared norm one gives an isometric
encoder in `both_isometry`. [Encoder and sector calculation](../../TDCSG/Physics/MarkerTiltBasic.lean)

The rows owned by the last two logical columns have equal erased bits on both
routes. The direct index check `tail_lost_agree` makes the wrong-sector block
vanish for both $P$ and $Q$. The receiver swap acts as $-1$ on $P$ and $+1$
on $Q$. Thus `correct_both` gives trace $8d+b+u$ in sector zero and
$8d+c\pm v$ in sector one, with the minus sign on a wrong guess. The
decoder's other blocks have zero trace on the encoded inputs. Squaring,
summing and averaging yields fidelity times 100,
$$
(8d+b+u)^2+(1-q)(8d+c+v)^2+q(8d+c-v)^2.
$$
[Block calculation](../../TDCSG/Physics/MarkerTiltBasic.lean)
[Average score](../../TDCSG/Physics/MarkerTilt.lean)

With $b=c=d$, the score is $82+18d(u+(1-2q)v)$. Normalizing $(1,1-2q)$ gives
the maximizing pair in `singleMode_optimal`. With this pair fixed, the score
depends on $(b,c)$ through its inner product with
$(8d+u,\,8d+(1-2q)v)$. Its first entry exceeds its second by
$4q(1-q)u$, so normalizing this vector gives a strict increase over $(d,d)$
when $0<q<1$. [Single-mode optimum and symmetric update](../../TDCSG/Physics/MarkerTilt.lean)

## Checks and remaining questions

The script checks an early column whose wrong-sector block is nonzero, basis
markers with $q=0$ and $q=1$, and fair routes with the complex markers
$(1,0)$ and $(3i/5,4/5)$. For the rotated ray the script gets $q=1/10$.
The one-mode error is $9(1-\sqrt{41/50})/50$, below the original $9/500$.
The two-mode isometry gives a further strict gain on that ray.
[Executable examples](../../scripts/physics/MarkerTilt.lean)

Testing the more probable marker gives $L(p_*h^2)$ as an attainable upper
bound, where $p_*$ is the smaller route probability and $h$ is the absolute
marker overlap. At small $q$ the one-mode improvement over $9q/50$ is
quadratic in $q$. The sharp leading coefficient over all isometries and joint
decoders, and the maximum of the two-mode score over both unit circles,
remain open here. The score gives a direct test for that finite optimization.
With $(b,c)$ fixed, the next update is to normalize
$(8d+b,(1-2q)(8d+c))$. [Attainable upper bound](../../TDCSG/Physics/MarkerTilt.lean)
[Complementary lower bound](physics-marker-rate.md)

Schumacher introduces entanglement fidelity. Fletcher, Shor and Win study
recovery optimized for a fixed encoder, and Reimpell and Werner study
iterative adaptation of encoding and recovery. Here the closed-form
improvement changes sector amplitudes with a fixed marker test and
decoder. [Schumacher](https://arxiv.org/abs/quant-ph/9604023)
[Fletcher, Shor and Win](https://arxiv.org/abs/quant-ph/0606035)
[Reimpell and Werner](https://arxiv.org/abs/quant-ph/0307138)

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.MarkerTilt
lake env lean scripts/physics/MarkerTilt.lean
~~~
