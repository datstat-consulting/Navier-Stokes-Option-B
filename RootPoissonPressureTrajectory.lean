import RootCompactPressureRepresentative
import RootPoissonPressurePacketPath

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Stress" => Lp ComplexPressureStress 2 vol
local notation "PressurePacket" => Lp ℂ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The real recovered stress pressure and its spatial gradient are
    jointly continuous up to both ends of a closed strip. The shared
    compact Fourier band belongs to the actual covariance stress. -/
theorem exists_continuous_rootRecoveredPressure_on_strip
    {K : Set V} (hK : IsCompact K) {a b c : ℝ} (hc : 0 < c)
    (F : ℝ → Space ≃L[ℝ] Space) (S : ℝ → Stress) :
    let J := Icc a b
    let A (t : ℝ) := (affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint
    ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J → ContinuousOn S J →
    (∀ t ∈ J, ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (S t) : Stress) ξ = 0) →
    ∀ hEll : ∀ t ∈ J, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖A t ξ‖ ^ 2,
    ∃ (P : ℝ → PressurePacket) (p : Pressure),
      (∀ t (ht : t ∈ J), P t = rootRecoveredStressPressure (F t) hc (hEll t ht) (S t)) ∧
      ContinuousOn P J ∧ ContinuousOn p (univ ×ˢ J) ∧
      ContinuousOn (spatialFDeriv p) (univ ×ˢ J) ∧
      ContinuousOn (spatialPressureGradient p) (univ ×ˢ J) ∧
      (∀ t ∈ J, ContDiff ℝ ∞ (fun x => p (x, t))) ∧
      (∀ t ∈ J, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) ∧
      AEStronglyMeasurable p ((volume : Measure Space).prod ((volume : Measure ℝ).restrict J)) := by
  intro J A hF hS hSBand hEll
  obtain ⟨P, hP, hPc, hBand⟩ := exists_continuous_rootRecoveredPressurePacket_on_strip hc F S hF hS hSBand hEll
  obtain ⟨p, hp⟩ := exists_continuous_compactPressureRepresentative hK measurableSet_Icc P hPc hBand
  exact ⟨P, p, hP, hPc, hp⟩

end NavierStokes
