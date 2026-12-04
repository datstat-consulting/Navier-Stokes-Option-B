import AffineBandContinuumTest
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The real cutoff test inherited from a jointly continuous compact-band
    adjoint is jointly continuous in time and chart position. -/
theorem continuousOn_cutoffRealAdjoint
    {a b : ℝ} (χ : V → ℝ) (hχ : Continuous χ)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × Space => χ (chart.symm p.2) •
      complexPacketRealVelocity (Φ (chart.symm p.2, p.1))) (Icc a b ×ˢ univ) := by
  have hp : ContinuousOn (fun p : ℝ × Space => (chart.symm p.2, p.1)) (Icc a b ×ˢ univ) :=
    (chart.symm.continuous.comp continuous_snd).continuousOn.prodMk continuous_fst.continuousOn
  have hslice : ContinuousOn (fun p : ℝ × Space => Φ (chart.symm p.2, p.1)) (Icc a b ×ˢ univ) :=
    hΦ.comp hp (fun p hp => ⟨mem_univ _, hp.1⟩)
  exact ((hχ.comp (chart.symm.continuous.comp continuous_snd)).continuousOn).smul
    (complexPacketRealVelocity.continuous.comp_continuousOn hslice)

end NavierStokes

