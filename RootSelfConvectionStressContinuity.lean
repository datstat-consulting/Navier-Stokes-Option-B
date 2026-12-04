import RootBandlimitedLpThreeTime
import RootBandlimitedLpSix
import RootVelocityStressLp

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual represented self-convection stress is continuous on any
    strip where the velocity is continuous in one fixed compact Fourier
    band and the spatially constant metric is continuous. -/
theorem continuousOn_rootSelfConvectionStress_of_same_slices
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} {W : ℝ → Packet} (hW : ContinuousOn W J)
    (hBand : ∀ t ∈ J, W t ∈ packetFourierBand K)
    {M : ℝ → C³ →L[ℂ] C³} (hM : ContinuousOn M J) {S : ℝ → Stress}
    (hRep : ∀ t ∈ J, (velocityPressureStressL1 (W t) ((M t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress)) : ContinuousOn S J := by
  obtain ⟨E₃, hE₃, h₃⟩ := exists_continuous_packetFourierBand_toLpThree hK
  obtain ⟨_, _, E₆, _, h₆, _⟩ := exists_packetFourierBand_toLpSix hK
  let w (t : J) : packetFourierBand K := ⟨W t, hBand t t.prop⟩
  have hw : Continuous w := (continuousOn_iff_continuous_restrict.mp hW).subtype_mk (fun t => hBand t t.prop)
  have hm : Continuous (fun t : J => M t) := continuousOn_iff_continuous_restrict.mp hM
  let a (t : J) := E₃ (w t)
  let b (t : J) := (M t).compLpL 6 vol (E₆ (w t))
  have ha : Continuous a := hE₃.comp hw
  have hb : Continuous b :=
    (continuous_rootVelocitySixCoefficient.comp hm).clm_apply (E₆.continuous.comp hw)
  have hs : Continuous (fun t : J => rootVelocityStressL2 (a t) (b t)) :=
    (rootVelocityStressL2.continuous.comp ha).clm_apply hb
  apply continuousOn_iff_continuous_restrict.mpr
  refine hs.congr fun t => Lp.ext ?_
  change (rootVelocityStressL2 (a t) (b t) : V → ComplexPressureStress) =ᵐ[vol] (S t : V → ComplexPressureStress)
  exact (ae_velocityPressureStressL1_eq_rootVelocityStressL2 (M t) (W t) (E₃ (w t)) (E₆ (w t))
    (h₃ (w t)).symm (h₆ (w t)).symm).symm.trans (hRep t t.prop)

end NavierStokes
