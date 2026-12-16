/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.PhaseDistanceNodes

/-!
# Rounded powers of the nonperiodic sample frequencies
-/

@[expose] public section

open Complex Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseDistance

-- Each row starts at the scale 10⁹ and repeatedly multiplies by the
-- corresponding rounded frequency, truncating each coordinate toward zero.
def powerTable : List (List GaussianInt) := [
  [⟨1000000000, 0⟩, ⟨447782496, -894142514⟩, ⟨-598981671, -800762733⟩, ⟨-984209511, 177007442⟩,
    ⟨-282441912, 959284401⟩, ⟨731264421, 682094084⟩,
    ⟨937336727, -348424816⟩, ⟨108181538, -994131151⟩,
    ⟨-840453127, -541884240⟩, ⟨-860861935, 508838594⟩,
    ⟨69495313, 997582270⟩, ⟨923099503, 384561165⟩,
    ⟨757200286, -653182752⟩, ⟨-244977434, -969528770⟩,
    ⟨-976593499, -215093273⟩, ⟨-629625514, 776898764⟩,
    ⟨412722930, 910856607⟩, ⟨999245720, 38832526⟩,
    ⟨482166555, -876079555⟩, ⟨-567434232, -823418705⟩,
    ⟨-990340788, 138654587⟩, ⟨-319480308, 947592899⟩,
    ⟨704225407, 709976439⟩, ⟨950159928, -311762854⟩,
    ⟨146704562, -989180336⟩, ⟨-818776457, -574112425⟩,
    ⟨-879972092, 475025345⟩, ⟨30704256, 999528493⟩,
    ⟨907469748, 420117382⟩, ⟨781993881, -623286072⟩,
    ⟨-207143403, -978310568⟩, ⟨-967504261, -252854624⟩,
    ⟨-659319542, 751862817⟩, ⟨377040759, 926196641⟩,
    ⟨996984045, 77606471⟩, ⟨515823249, -856695001⟩],
  [⟨1000000000, 0⟩, ⟨-50194182, -998739477⟩, ⟨-994961087, 100261822⟩, ⟨150076697, 988674356⟩,
    ⟨979895132, -199513222⟩, ⟨-248446765, -968645549⟩,
    ⟨-954953967, 296753963⟩, ⟨344313031, 938854903⟩,
    ⟨920388944, -391004070⟩, ⟨-436709370, -899602643⟩,
    ⟨-876548403, 481313706⟩, ⟨524704629, 851284346⟩,
    ⟨823874163, -566772748⟩, ⟨-607412008, -794386956⟩,
    ⟨-762897064, 646519955⟩, ⟨683997996, 729483874⟩,
    ⟨694231623, -719751647⟩, ⟨-753690772, -657229183⟩,
    ⟨-618569838, 785729809⟩, ⟨815787986, 578351051⟩,
    ⟨536674215, -843789524⟩, ⟨-869663831, -493644399⟩,
    ⟨-449370084, 893345677⟩, ⟨914775358, 403962887⟩,
    ⟨357537281, -933898849⟩, ⟨-950667939, -310210308⟩,
    ⟨-262101281, 965040353⟩, ⟨976979857, 213331485⟩,
    ⟨164023870, -986456351⟩, ⟨-993445944, -114302744⟩,
    ⟨-64293456, 997931015⟩, ⟨999900257, 14122081⟩,
    ⟨-36084895, -999348706⟩, ⟨-996277752, 86200900⟩,
    ⟨136099588, 990695137⟩, ⟨982614935, -185655163⟩],
  [⟨1000000000, 0⟩, ⟨-231722436, -972781944⟩, ⟨-892609423, 450830804⟩, ⟨645397696, 763846718⟩,
    ⟨593503169, -804831648⟩, ⟨-920453696, -390851616⟩,
    ⟨-166923621, 985969825⟩, ⟨997813592, -66091045⟩,
    ⟨-295507972, -955340268⟩, ⟨-860861936, 508838594⟩,
    ⟨694470022, 719521629⟩, ⟨539013364, -842297203⟩,
    ⟨-944273001, -329163308⟩, ⟨-101394882, 994846250⟩,
    ⟨991263939, -131893086⟩, ⟨-358001307, -933721075⟩,
    ⟨-825350068, 564621330⟩, ⟨740505564, 672050214⟩,
    ⟨482166560, -876079555⟩, ⟨-963963183, -266035634⟩,
    ⟨-35422763, 999372405⟩, ⟨980379680, -197118384⟩,
    ⟨-418929173, -908018899⟩, ⟨-786229101, 617935087⟩,
    ⟨783303018, 621640049⟩, ⟨423211331, -906030980⟩,
    ⟨-979438139, -201744635⟩, ⟨30704253, 999528496⟩,
    ⟨965208410, -261481721⟩, ⟨-478025141, -878346132⟩,
    ⟨-743670108, 668546732⟩, ⟨822675239, 568511576⟩,
    ⟨362405485, -932020506⟩, ⟨-990630202, -136571449⟩,
    ⟨96697004, 995313843⟩, ⟨945816470, -324701648⟩],
  [⟨1000000000, 0⟩, ⟨-379362449, -925248146⟩, ⟨-712168264, 702008805⟩, ⟨919702242, 392616586⟩,
    ⟨14367273, -999896784⟩, ⟨-930603049, 366030000⟩,
    ⟨691704430, 722180708⟩, ⟨405789674, -913966483⟩,
    ⟨-999587158, -28731580⟩, ⟨352621991, 935765847⟩,
    ⟨732044073, -681257266⟩, ⟨-908042054, -418878996⟩,
    ⟨-43089957, 999071188⟩, ⟨940735476, -339141189⟩,
    ⟨-670669470, -741756323⟩, ⟨-431881850, 901930179⟩,
    ⟨998348982, 57439439⟩, ⟨-325590380, -945510911⟩,
    ⟨-751315453, 659943230⟩, ⟨895632120, 444795550⟩,
    ⟨71777063, -997420687⟩, ⟨-950091164, 311972360⟩,
    ⟨649080758, 760719489⟩, ⟨457617431, -889149176⟩,
    ⟨-996286496, -86099870⟩, ⟨298289939, 954475291⟩,
    ⟨769966491, -638084296⟩, ⟨-882482685, -470344847⟩,
    ⟨-100404905, 994946641⟩, ⟨958662385, -284545942⟩,
    ⟨-626956115, -779054549⟩, ⟨-482975170, 875634024⟩,
    ⟨993401400, 114689212⟩, ⟨-270743207, -962651584⟩,
    ⟨-787981787, 615698512⟩, ⟨868604607, 495505792⟩]]

/-- The numerator at scale one billion of a rounded frequency power. -/
def powerNumerator (j : Fin 4) (t : Fin 36) : GaussianInt :=
  ((powerTable[j.val]?).getD [])[t.val]?.getD 0

/-- The rounded power used in the determinant check. -/
noncomputable def roundedPower (j : Fin 4) (t : Fin 36) : ℂ :=
  (powerNumerator j t : ℂ) / 1000000000

private theorem numerator_le (j : Fin 4) (t : Fin 36) :
    (powerNumerator j t).re ^ 2 + (powerNumerator j t).im ^ 2 ≤ (1000000000 : ℤ) ^ 2 := by
  fin_cases j <;> fin_cases t <;> decide +kernel

theorem norm_roundedPower_le_one (j : Fin 4) (t : Fin 36) : ‖roundedPower j t‖ ≤ 1 := by
  rw [roundedPower, norm_div, div_le_iff₀ (by norm_num : 0 < ‖(1000000000 : ℂ)‖), one_mul,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  rw [GaussianInt.toComplex_def₂]
  have h : Complex.normSq (1000000000 : ℂ) = (1000000000 : ℝ) ^ 2 := by
    norm_num [Complex.normSq_apply]
  rw [h, Complex.normSq_apply]
  change (↑(powerNumerator j t).re : ℝ) * ↑(powerNumerator j t).re +
    (↑(powerNumerator j t).im : ℝ) * ↑(powerNumerator j t).im ≤ _
  rw [← sq, ← sq]
  exact_mod_cast numerator_le j t

private def stepError (j : Fin 4) (t : Fin 35) : GaussianInt :=
  powerNumerator j t.castSucc * frequencyNumerator j -
    powerNumerator j t.succ * (10000000000 : GaussianInt)

private theorem stepError_le (j : Fin 4) (t : Fin 35) :
    |(stepError j t).re| + |(stepError j t).im| ≤ (20000000000 : ℤ) := by
  fin_cases j <;> fin_cases t <;> decide +kernel

private theorem roundedPower_step (j : Fin 4) (t : Fin 35) :
    ‖roundedPower j t.castSucc * roundedFrequency j - roundedPower j t.succ‖ ≤
      2 / 1000000000 := by
  have h : roundedPower j t.castSucc * roundedFrequency j - roundedPower j t.succ =
      (stepError j t : ℂ) / 10000000000000000000 := by
    simp only [roundedPower, roundedFrequency, stepError, map_sub, map_mul]
    rw [show (10000000000 : GaussianInt) = (↑(10000000000 : ℕ) : GaussianInt) by rfl,
      map_natCast]
    norm_num
    ring
  rw [h, norm_div, div_le_iff₀ (by norm_num : 0 < ‖(10000000000000000000 : ℂ)‖)]
  norm_num
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [GaussianInt.toComplex_def₂]
  change |(↑(stepError j t).re : ℝ)| + |(↑(stepError j t).im : ℝ)| ≤ _
  exact_mod_cast stepError_le j t

/-- The error bound grows linearly with the exponent under unit-norm multiplication. -/
theorem roundedPower_error (j : Fin 4) (t : Fin 36) :
    ‖frequency j ^ (t : ℕ) - roundedPower j t‖ ≤ (t : ℕ) * (3 / 1000000000) := by
  induction t using Fin.induction with
  | zero =>
    have h : powerNumerator j 0 = 1000000000 := by fin_cases j <;> decide +kernel
    rw [roundedPower, h, show (1000000000 : GaussianInt) =
      (↑(1000000000 : ℕ) : GaussianInt) by rfl, map_natCast]
    norm_num
  | succ t ih =>
    change ‖frequency j ^ ((t : ℕ) + 1) - roundedPower j t.succ‖ ≤
      ((t : ℕ) + 1 : ℕ) * (3 / 1000000000)
    rw [pow_succ]
    let a := frequency j ^ (t : ℕ)
    let b := roundedPower j t.castSucc
    let z := frequency j
    let w := roundedFrequency j
    let c := roundedPower j t.succ
    have h₁ : ‖(a - b) * z‖ ≤ (t : ℕ) * (3 / 1000000000 : ℝ) := by
      rw [norm_mul, norm_frequency, mul_one]
      exact ih
    have h₂ : ‖b * (z - w)‖ ≤ 1 / 1000000000 := by
      rw [norm_mul]
      exact (mul_le_mul (norm_roundedPower_le_one _ _) (frequency_rounding_error _)
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have h₃ : ‖b * w - c‖ ≤ 2 / 1000000000 := roundedPower_step j t
    have he : a * z - c = ((a - b) * z + b * (z - w)) + (b * w - c) := by ring
    change ‖a * z - c‖ ≤ _
    rw [he]
    have h₄ := norm_add_le ((a - b) * z + b * (z - w)) (b * w - c)
    have h₅ := norm_add_le ((a - b) * z) (b * (z - w))
    push_cast
    linarith only [h₁, h₂, h₃, h₄, h₅]

end PhaseDistance
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
