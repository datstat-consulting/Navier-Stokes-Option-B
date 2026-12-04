import AffineMildPairingConvergence
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

set_option maxHeartbeats 2000000 in
/-- Convergence of the negative and positive Bessel coordinates gives
    convergence of the corresponding Sobolev dual pairings. -/
theorem tendsto_integral_realSobolevPairing_of_strong_coordinates
    {F X : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [IsScalarTower ℝ ℂ F] [MeasurableSpace X] {μ : Measure X}
    {d z : ℕ → X → L² F} {d₀ z₀ : X → L² F} {C : ℝ}
    (hd : ∀ n, MemLp (d n) (4 / 3) μ) (hd₀ : MemLp d₀ (4 / 3) μ)
    (hz : ∀ n, MemLp (z n) 4 μ) (hz₀ : MemLp z₀ 4 μ)
    (hbound : ∀ᶠ n in atTop, (eLpNorm (z n) 4 μ).toReal ≤ C)
    (hdlim : Tendsto (fun n => (eLpNorm (fun t => d n t - d₀ t) (4 / 3) μ).toReal)
      atTop (𝓝 0))
    (hzlim : Tendsto (fun n => (eLpNorm (fun t => z n t - z₀ t) 4 μ).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, (⟪d n t, z n t⟫_ℂ).re ∂μ) atTop
      (𝓝 (∫ t, (⟪d₀ t, z₀ t⟫_ℂ).re ∂μ)) := by
  let P := realSobolevResidualPairing (F := F)
  have hmap {w : X → L² F} (hw : MemLp w (4 / 3) μ) :
      MemLp (fun t => P (w t)) (4 / 3) μ := by
    have hnorm : eLpNorm (fun t => P (w t)) (4 / 3) μ ≤ eLpNorm w (4 / 3) μ :=
      eLpNorm_mono_ae (f := fun t => P (w t)) (g := w)
        (Eventually.of_forall fun t => norm_realSobolevResidualPairing_apply_le (F := F) (w t))
    exact ⟨P.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable,
      hnorm.trans_lt hw.eLpNorm_lt_top⟩
  have hdiff (n : ℕ) : MemLp (fun t => d n t - d₀ t) (4 / 3) μ := by
    simpa only [Pi.sub_apply] using (hd n).sub hd₀
  obtain ⟨_, hPdiff⟩ := memLp_and_tendsto_eLpNorm_realSobolevResidualPairing (F := F) hdiff hdlim
  have hPlim : Tendsto (fun n => (eLpNorm (fun t => P (d n t) - P (d₀ t)) (4 / 3) μ).toReal)
      atTop (𝓝 0) := by
    simpa only [P, map_sub] using hPdiff
  have h := tendsto_integral_dualPairing_of_strong_coordinates
    (fun n => hmap (hd n)) (hmap hd₀) hz hz₀ hbound hPlim hzlim
  simpa only [P, realSobolevResidualPairing_apply] using h

set_option maxHeartbeats 2000000 in
/-- The Bessel-coordinate limit is the physical residual work whenever
    the two coordinates represent opposite Sobolev orders. -/
theorem tendsto_integral_physicalResidualPairing_of_strong_coordinates
    {F X : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [IsScalarTower ℝ ℂ F] [MeasurableSpace X] {μ : Measure X} {s : ℝ}
    {r u d z : ℕ → X → L² F} {r₀ u₀ d₀ z₀ : X → L² F} {C : ℝ}
    (hd : ∀ n, MemLp (d n) (4 / 3) μ) (hd₀ : MemLp d₀ (4 / 3) μ)
    (hz : ∀ n, MemLp (z n) 4 μ) (hz₀ : MemLp z₀ 4 μ)
    (hbound : ∀ᶠ n in atTop, (eLpNorm (z n) 4 μ).toReal ≤ C)
    (hdlim : Tendsto (fun n => (eLpNorm (fun t => d n t - d₀ t) (4 / 3) μ).toReal)
      atTop (𝓝 0))
    (hzlim : Tendsto (fun n => (eLpNorm (fun t => z n t - z₀ t) 4 μ).toReal)
      atTop (𝓝 0))
    (hr : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t))
    (hu : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s (u n t) (z n t))
    (hr₀ : ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r₀ t) (d₀ t))
    (hu₀ : ∀ᵐ t ∂μ, RepresentsFourierSobolev s (u₀ t) (z₀ t)) :
    Tendsto (fun n => ∫ t, (⟪r n t, u n t⟫_ℂ).re ∂μ) atTop
      (𝓝 (∫ t, (⟪r₀ t, u₀ t⟫_ℂ).re ∂μ)) := by
  have heq (n : ℕ) :
      (∫ t, (⟪d n t, z n t⟫_ℂ).re ∂μ) = ∫ t, (⟪r n t, u n t⟫_ℂ).re ∂μ := by
    apply integral_congr_ae
    filter_upwards [hr n, hu n] with t hrt hut
    exact congrArg Complex.re (inner_eq_of_opposite_fourierSobolevCoordinates hut hrt)
  have heq₀ :
      (∫ t, (⟪d₀ t, z₀ t⟫_ℂ).re ∂μ) = ∫ t, (⟪r₀ t, u₀ t⟫_ℂ).re ∂μ := by
    apply integral_congr_ae
    filter_upwards [hr₀, hu₀] with t hrt hut
    exact congrArg Complex.re (inner_eq_of_opposite_fourierSobolevCoordinates hut hrt)
  simpa only [heq, heq₀] using
    tendsto_integral_realSobolevPairing_of_strong_coordinates hd hd₀ hz hz₀ hbound hdlim hzlim

end NavierStokes
