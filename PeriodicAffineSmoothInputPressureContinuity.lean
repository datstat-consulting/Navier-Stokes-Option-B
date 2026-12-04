import PeriodicAffineSmoothInputPressureBound
import PeriodicAffineOwnedPressureContinuity

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 3900000 in
/-- The selected pressure sampled with the same smooth input gate and
    cutoff adjoint is continuous on the normalized strip. -/
theorem SolvesOn.continuousOn_smoothInputPressure_cutoffProjectedAdjoint
    {A : Set V} (hA : IsCompact A) {T ν left right origin scale M R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hlr : left ≤ right)
    (e : ℝ → Space ≃L[ℝ] Space)
    (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc left right))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc left right))
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand A)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (E : Finset WaveVector) (w : WaveVector → ℝ) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    let D := affineRetainedInputModes M (4 * R)
    let c (τ : ℝ) (q : WaveVector) :=
      (w q : ℂ) • velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) q
    let pressure (τ : ℝ) := (↑(scale⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff D (c τ) (c τ) q *
        affineScalarFourierTest (scale⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) q)
    ContinuousOn pressure (Icc left right) := by
  intro θ D c pressure
  let J := Icc left right
  let clock := physicalTime scale origin
  let B (τ : ℝ) : Space →L[ℝ] Space := scale⁻¹ • (e τ).toContinuousLinearMap
  have hRight : clock right ∈ Ico 0 T := hTime ⟨hlr, le_rfl⟩
  have hMap : MapsTo clock J (Icc 0 (clock right)) := fun τ hτ =>
    ⟨(hTime hτ).1, physicalTime_monotone _ _ hτ.2⟩
  have hClock : Continuous clock := (continuous_const.mul continuous_id).add continuous_const
  have hcModes (q : WaveVector) : ContinuousOn (fun τ => c τ q) J :=
    ((hu.continuousOn_velocityFourierCoeff hRight.2 q).comp hClock.continuousOn hMap).const_smul (w q : ℂ)
  have hB : ContinuousOn B J := he.const_smul _
  have hScale : ContinuousOn (fun _ : ℝ => (↑(scale⁻¹ ^ 2) : ℂ)) J := continuousOn_const
  apply (hScale.mul (continuousOn_finset_sum E fun q _ =>
    (continuousOn_periodicSelectedPressureCoeff D hcModes hcModes q).mul
      (continuousOn_affineScalarFourierTest_cutoffAdjointDerivative B hB center hc Φ hΦ hχ hcomp q))).congr
  intro τ hτ
  have hdiv (y : Space) : spatialDivergence (θ τ) y =
      fderiv ℝ χ y (complexPacketRealVelocity (Φ (chart.symm y, τ))) :=
    spatialDivergence_cutoff_of_solenoidal (hχ.differentiable one_ne_zero y)
      ((contDiff_projectedCutoffAdjointSlice hA z hz Φ hΦ hrep hτ).differentiable (by simp) y)
      (spatialDivergence_projectedCutoffAdjointSlice_eq_zero hA z hz Φ hΦ hrep hτ y)
  simp only [pressure, hdiv, Pi.mul_apply, B]

#print axioms SolvesOn.continuousOn_smoothInputPressure_cutoffProjectedAdjoint

end NavierStokes
