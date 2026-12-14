/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.Density
public import TDCSG.Smoothing.NoEscape

/-! # Density of forward orbits of radial twists -/

@[expose] public section

open Set

namespace TDCSG.Smoothing

/-- Every nonempty forward-invariant set for these radial twists is dense. -/
theorem Forward.dense {f g : ℝ → ℝ} {S : Set ℂ} (hF : Forward f g S) (hne : S.Nonempty)
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g) : Dense S :=
  dense_of_not_finiteOnBalls hcf hcg hif hig hf hg hF
    (not_finiteOnBalls_of_injOn hcf hcg hif hig hf hg hF hne)

/-- Endpoints of forward words are dense from every seed. -/
theorem dense_forwardOrbit {f g : ℝ → ℝ} (p : ℂ) (hcf : Continuous f) (hcg : Continuous g)
    (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0)) (hf : SmallTurns f) (hg : SmallTurns g) :
    Dense (forwardOrbit f g p) :=
  (forward_forwardOrbit f g p).dense (forwardOrbit_nonempty f g p) hcf hcg hif hig hf hg

end TDCSG.Smoothing
