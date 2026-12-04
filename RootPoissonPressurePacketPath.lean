import RootRecoveredStressPressureTime
import RootAffinePressureMetric

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Stress" => Lp ComplexPressureStress 2 vol
local notation "PressurePacket" => Lp ℂ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The recovered Poisson pressure stays in the compact stress band,
    including any frequencies near zero in the stress. -/
theorem ae_fourier_affinePressureL2_off_stressBand
    (A : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hA : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖A ξ‖ ^ 2) {K : Set V} (S : Stress)
    (hS : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 S : Stress) ξ = 0) :
    ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (affinePressureL2 A hc hA S) : PressurePacket) ξ = 0 := by
  have hn : ∀ᵐ ξ ∂vol, ξ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, setOf_eq_eq_singleton] using measure_singleton (0 : V)
  filter_upwards [hn, hS, affinePressureL2_fourier_poisson A hc hA S] with ξ hξ hSξ hp hOut
  rw [hSξ hOut] at hp
  have hPos : 0 < ‖A ξ‖ ^ 2 := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hξ))).trans_le (hA ξ)
  have hNonzero : (↑(‖A ξ‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPos.ne'
  apply (mul_eq_zero.mp ?_).resolve_left hNonzero
  simpa only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] using hp

/-- Raising the first stress index and solving the Poisson equation preserve
    the same Fourier support as the original represented stress. -/
theorem ae_fourier_rootRecoveredStressPressure_off_stressBand
    (F : Space ≃L[ℝ] Space) {c : ℝ} (hc : 0 < c)
    (hA : ∀ ξ : V, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    {K : Set V} (S : Stress) (hS : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 S : Stress) ξ = 0) :
    ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (rootRecoveredStressPressure F hc hA S) : PressurePacket) ξ = 0 := by
  let D := (affineFrameInverseTranspose F).toContinuousLinearMap
  let R := affineStressRaiseFirstIndex (D.adjoint.comp D)
  apply ae_fourier_affinePressureL2_off_stressBand _ hc hA (R.compLpL 2 vol S)
  rw [fourier_compLpL R S]
  filter_upwards [hS, R.coeFn_compLpL (𝓕 S : Stress)] with ξ hSξ hRξ hOut
  rw [hRξ, hSξ hOut, map_zero]

/-- The recovered scalar pressure packet is continuous on the closed strip
    and preserves the Fourier band of the actual represented stress. -/
theorem exists_continuous_rootRecoveredPressurePacket_on_strip
    {K : Set V} {a b c : ℝ} (hc : 0 < c)
    (F : ℝ → Space ≃L[ℝ] Space) (S : ℝ → Stress) :
    let J := Icc a b
    let A (t : ℝ) := (affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint
    ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J → ContinuousOn S J →
    (∀ t ∈ J, ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (S t) : Stress) ξ = 0) →
    ∀ hEll : ∀ t ∈ J, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖A t ξ‖ ^ 2,
    ∃ P : ℝ → PressurePacket,
      (∀ t (ht : t ∈ J), P t = rootRecoveredStressPressure (F t) hc (hEll t ht) (S t)) ∧
      ContinuousOn P J ∧
      (∀ t ∈ J, ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (P t) : PressurePacket) ξ = 0) := by
  classical
  intro J A hF hS hSBand hEll
  let M (t : ℝ) := (affineFrameInverseTranspose (F t)).toContinuousLinearMap.adjoint.comp
    (affineFrameInverseTranspose (F t)).toContinuousLinearMap
  let T (t : ℝ) := (affineStressRaiseFirstIndex (M t)).compLpL 2 vol (S t)
  let P (t : ℝ) := if ht : t ∈ J then rootRecoveredStressPressure (F t) hc (hEll t ht) (S t) else 0
  have hP (t : ℝ) (ht : t ∈ J) : P t = rootRecoveredStressPressure (F t) hc (hEll t ht) (S t) := dif_pos ht
  have hAc : ContinuousOn A J := by
    change ContinuousOn (fun t => (chart.symm.toContinuousLinearMap.comp
      ((F t).symm.toContinuousLinearMap.comp chart.toContinuousLinearMap)).adjoint) J
    exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (continuousOn_const.clm_comp (hF.clm_comp continuousOn_const))
  have hMc : ContinuousOn M J := by
    have hg : ContinuousOn (fun t => affineSharp (F t)) J :=
      hF.clm_comp (spatialTranspose.continuous.comp_continuousOn hF)
    exact (complexAffineOperator.continuous.comp_continuousOn hg).congr
      (fun t _ => affineFramePressureMetric_eq_complexAffineOperator (F t))
  have hTc : ContinuousOn T J :=
    (continuous_affineStressRaiseFirstIndexLp.comp_continuousOn hMc).clm_apply hS
  have hPc : ContinuousOn P J := by
    apply continuousOn_iff_continuous_restrict.mpr
    let pJ (t : J) := affinePressureL2 (A t) hc (hEll t t.prop) (T t)
    have hAJ := continuousOn_iff_continuous_restrict.mp hAc
    have hTJ := continuousOn_iff_continuous_restrict.mp hTc
    have hpJ : Continuous pJ := continuous_iff_continuousAt.mpr fun t =>
      tendsto_affinePressureL2_of_metric_and_stress (X := J) hc (fun r => hEll r r.prop) (hEll t t.prop)
        (hAJ.tendsto t) (hTJ.tendsto t)
    exact hpJ.congr fun t => (hP t t.prop).symm
  have hBand (t : ℝ) (ht : t ∈ J) : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (P t) : PressurePacket) ξ = 0 := by
    rw [hP t ht]
    exact ae_fourier_rootRecoveredStressPressure_off_stressBand (F t) hc (hEll t ht) (S t) (hSBand t ht)
  exact ⟨P, hP, hPc, hBand⟩

end NavierStokes
