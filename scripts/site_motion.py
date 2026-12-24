# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude Opus 5.5
"""PILean's check of the animations in the site's pages, with the free-running check read in one
frame.

    python3 -I scripts/site_motion.py SITE --expect DIR [--shots DIR] [--workers N] [--engine E]

The arguments, the checks and the exit status are those of PILean's `tools/site/motion_browser.py`.
One check is measured here: that every moving picture plays on its own clock and, not sought, is
where its keys have it at two of its rests. A picture that plays moves on while a program outside
the browser asks for its clock and then for its positions, and on a busy machine the rest can be
over in between. Here the page itself watches each frame, and reads the clock and the positions in
the same frame (`SAMPLE`). A reading counts only if the clock was inside the rest at the frame
before, at this frame and after the positions were read. Which readings count is decided by the
clock alone, never by the positions: the first one that counts, and the next one that counts at a
rest whose picture certainly differs, are the two compared, with PILean's tolerance. A picture
without two such readings within `PASSES` cycles of the page's slowest one fails the check.

A film (a scene of PILean) is no motion of these checks: it plays once, under its own controls.
`motion_ids` leaves it out, and `scripts/site_scenes.py` checks every film of the site.
"""
import http.server
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / ".lake/packages/pilean/tools/site"))

import motion_browser  # noqa: E402

# The cycles of the slowest motion for which a page's readings are waited for.
PASSES = 6

# For each motion `{sid, cycle, rests}`, its two readings: the rest (its place in `rests`), the
# clock and every actor's anchor in the picture's own units. `from` to `until` is the part of the cycle
# in which the rest's key is shown still, `lo` to `hi` the part in which a reading may start, and
# `others` the places of the rests that certainly draw another picture.
SAMPLE = """([motions, seconds]) => new Promise(done => {
  const inside = (t, lo, hi, cycle) => (((t - lo) % cycle) + cycle) % cycle <= hi - lo;
  const anchors = svg => {
    const inv = svg.getScreenCTM().inverse(), pre = svg.id + '-';
    return [...svg.querySelectorAll('[data-pilean-actor]')].map(g => {
      const [x, y] = g.getAttribute('data-pilean-anchor').split(' ').map(Number);
      const id = g.getAttribute('data-pilean-actor'), m = inv.multiply(g.getScreenCTM());
      return [id.startsWith(pre) ? id.slice(pre.length) : '?' + id,
              [m.a * x + m.c * y + m.e, m.b * x + m.d * y + m.f]];
    });
  };
  const seen = Object.fromEntries(motions.map(m => [m.sid, []])), before = {};
  const timer = setTimeout(() => done(seen), seconds * 1000);
  const frame = () => {
    let waiting = false;
    for (const {sid, cycle, rests} of motions) {
      const read = seen[sid];
      if (read.length === 2) continue;
      const svg = document.getElementById(sid), now = svg.getCurrentTime(), last = before[sid];
      before[sid] = now;
      const still = (t, r) => inside(t, r.from, r.until, cycle);
      const k = rests.findIndex((r, i) => (read.length ? rests[read[0].rest].others.includes(i)
        : r.others.length) && last !== undefined && now - last <= r.until - r.from &&
        still(last, r) && still(now, r) && inside(now, r.lo, r.hi, cycle));
      if (k >= 0) {
        const actors = anchors(svg), after = svg.getCurrentTime();
        if (after - now <= rests[k].until - rests[k].from && still(after, rests[k]))
          read.push({rest: k, time: now, actors});
      }
      waiting = waiting || read.length < 2;
    }
    if (waiting) requestAnimationFrame(frame);
    else { clearTimeout(timer); done(seen); }
  };
  requestAnimationFrame(frame);
})"""


def motion_ids(page):
    """The ids of the wide moving pictures of the page's motions, in order, without its films."""
    return page.evaluate("""() => [...document.querySelectorAll('.pilean-motion')]
      .filter(m => !m.hasAttribute('data-pilean-scene'))
      .map(m => m.querySelector('svg.pilean-motion-wide').id)""")


def misplaced(rest, actors):
    """The largest distance (px) of an actor's anchor from its place at `rest`; infinite for an
    actor that is not there."""
    places = [(a["at"], motion_browser.first(actors, a["id"])) for a in rest["actors"]]
    return max([0.0] + [math.inf if xy is None else math.dist(xy, at) for at, xy in places])


def rests_to_read(spec):
    """The rests of a motion as `SAMPLE` takes them: those of more than 0.3 s, and every rest when
    no two of those differ (as PILean's `rest_pair` chooses)."""
    differ, window = motion_browser.rests_differ, motion_browser.rest_window
    rests = [r for r in spec["rests"] if window(r)]
    if not any(differ(a, b) for a in rests for b in rests):
        rests = spec["rests"]
    return rests, [{"from": r["from"], "until": r["until"], "lo": window(r, True)[0],
                    "hi": window(r, True)[1],
                    "others": [i for i, s in enumerate(rests) if differ(r, s)]} for r in rests]


def free_running(page, sids, specs, timeout=None):
    """PILean's `free_running` (the same tolerance and result), read by `SAMPLE`."""
    out, rests, motions = {}, {}, []
    for sid in sids:
        kept, sampled = rests_to_read(specs[sid])
        if any(r["others"] for r in sampled):
            rests[sid] = kept
            motions.append({"sid": sid, "cycle": specs[sid]["cycle"], "rests": sampled})
        else:
            out[sid] = (motion_browser.undecided(specs[sid]), 0.0)
    limit = timeout or PASSES * max([m["cycle"] for m in motions] + [1]) + 2
    seen = page.evaluate(SAMPLE, [motions, limit]) if motions else {}
    for sid, read in seen.items():
        at = [rests[sid][r["rest"]] for r in read]
        errors = [misplaced(rest, r["actors"]) for rest, r in zip(at, read)]
        worst = max([0.0] + errors)
        if worst > motion_browser.REST_TOL:
            times = ", ".join(f"{r['time']:.2f} s" for r in read)
            out[sid] = (f"an actor is {worst:.3g} px from its key at a rest, not sought "
                        f"(read at {times})", worst)
        elif len(read) < 2:
            out[sid] = (f"no two readings inside rests that differ within {limit:.0f} s "
                        f"({len(read)} of 2 read)", math.inf)
        elif read[1]["time"] <= read[0]["time"]:
            out[sid] = (f"the clock did not advance ({read[0]['time']:.2f} s, then "
                        f"{read[1]['time']:.2f} s)", worst)
        elif not any(rest["actors"] for rest in at):
            out[sid] = (None, "its clock advanced; positions not read: no anchored actor (a morph "
                              "is held to its stills by motion-browser-check.py)")
        else:
            out[sid] = (None, worst)
    return out


# At import, so that it holds too in the processes that `--workers` starts: each of them imports
# this file before it runs a page's checks.
motion_browser.free_running = free_running
motion_browser.motion_ids = motion_ids

# As in `site_scenes.py`: many connections may wait for the server of the pages.
http.server.ThreadingHTTPServer.request_queue_size = 128

if __name__ == "__main__":
    sys.exit(motion_browser.main(sys.argv[1:]))
