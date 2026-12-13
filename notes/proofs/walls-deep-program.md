# Compiling one ordered walk into one exterior word

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take a nonempty list of middle-level labels in a generic pentagrid,
with each consecutive pair joined by a unit coordinate step. Label $a$
selects the left disk at weight two and the right disk at weight three.
Write $L(a)$ for the forward letter on this disk. Place the initial
label $o$ at its disk centre and use the following test centres in
source coordinates.

$$
C(a)=\operatorname{center}(L(o))+2(P(a)-P(o)).
$$

The [ordered trace](../../TDCSG/Walls/DeepProgram.lean) records each test
in order, including repeated sites. A step adding $e_i$ changes disks
from left to right and moves the test by $2\zeta^i$. A step removing
$e_i$ changes disks in the other direction and moves it by $-2\zeta^i$.
The [forward run theorem](../../TDCSG/Physics/ExteriorProgram.lean)
chooses a run of one through five turns to achieve that displacement
after the entire prefix already built. Every turn of the run tests
the same source centre.

Stop before executing the last test. The prefix walls are exactly the
images of the preceding sites under $C$. The pending pull is the last
site's image. Appending its single forward letter gives one switch per
edge, independently of the selected run lengths.

## Where the last test jumps

For a simple walk and $0<r<2(\varphi-1)$, take the horizontal point
$C(a)+r g(a)$ of the final circle, with $g=-1$ on level two and $g=1$
on level three. [Middle-level clearance](../../TDCSG/Walls/DeepClearance.lean)
places that point strictly outside every preceding disk. The prefix
therefore follows the unrestricted itinerary, and the final contact
gives a discontinuity of the completed physical word.

The [ring program](../../TDCSG/Walls/DeepProgramRing.lean) proves this
universal all-active contact statement sharp. The
[eighteen-site walk](walls-deep-ring.md) is simple, yet for every
$r\ge2(\varphi-1)$ its preceding disks cover the final circle.
Translating the whole configuration to the source coordinates above
preserves that obstruction. It applies to every ordered trace of this
walk. The obstruction concerns contact after a strictly active prefix.
It leaves other activation histories open.
