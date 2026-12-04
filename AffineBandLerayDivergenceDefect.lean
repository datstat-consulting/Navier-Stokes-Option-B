import FourierMeasurableBandComplement
import AffineLerayAdjointRange

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "ScalarPacket" => Lp ℂ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem norm_affineFrequencyCovector_eq_frequency (ξ : V) : ‖affineFrequencyCovector ξ‖ = ‖ξ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a : ℝ => a ^ 2) (Complex.norm_real (ξ i))

private theorem norm_sub_affineBesselLeraySymbol_le_of_floor
    (D : C³ ≃L[ℂ] C³) {r : ℝ} (hr : 0 < r) (ξ : V) (hξ : r ≤ ‖ξ‖) (v : C³) :
    ‖v - affineBesselLeraySymbol D ξ v‖ ≤ (‖D.symm.toContinuousLinearMap‖ ^ 2 / r) *
      ‖⟪D (affineFrequencyCovector ξ), D v⟫_ℂ‖ := by
  let η := affineFrequencyCovector ξ
  let C := ‖D.symm.toContinuousLinearMap‖
  have hξpos : 0 < ‖ξ‖ := hr.trans_le hξ
  have hηNorm : ‖η‖ = ‖ξ‖ := norm_affineFrequencyCovector_eq_frequency ξ
  have hDη : ‖ξ‖ ≤ C * ‖D η‖ := by
    calc
      ‖ξ‖ = ‖η‖ := hηNorm.symm
      _ = ‖D.symm (D η)‖ := congrArg norm (D.symm_apply_apply η).symm
      _ ≤ _ := D.symm.toContinuousLinearMap.le_opNorm (D η)
  have hDηpos : 0 < ‖D η‖ := by
    by_contra! h
    have hz : ‖D η‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hz, mul_zero] at hDη
    exact hξpos.not_ge hDη
  have hRatio : ‖ξ‖ / ‖D η‖ ^ 2 ≤ C ^ 2 / r := by
    apply (div_le_div_iff₀ (pow_pos hDηpos 2) hr).mpr
    calc
      ‖ξ‖ * r ≤ ‖ξ‖ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
      _ ≤ C ^ 2 * ‖D η‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hDη 2
  rw [affineBesselLeraySymbol_apply, sub_sub_cancel, norm_smul, norm_div,
    Complex.norm_of_nonneg (sq_nonneg ‖D η‖), norm_affineFrequencyCovector_eq_frequency]
  calc
    _ = (‖ξ‖ / ‖D η‖ ^ 2) * ‖⟪D η, D v⟫_ℂ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
/-- On an annulus away from zero, the affine Leray defect of the
    orthogonally band-projected state is controlled by the actual scalar
    metric divergence of that same state before band projection. -/
theorem norm_bandProjection_sub_affinePhysicalLeray_le_metricDivergence
    {K : Set V} (hK : MeasurableSet K) {r : ℝ} (hr : 0 < r) (hFloor : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (D : C³ ≃L[ℂ] C³) (u : Packet) (d : ScalarPacket)
    (hDiv : ∀ᵐ ξ ∂vol, (𝓕 d : ScalarPacket) ξ =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * ⟪D (affineFrequencyCovector ξ), D ((𝓕 u : Packet) ξ)⟫_ℂ) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ‖P u - affinePhysicalLeray D (P u)‖ ≤
      (‖D.symm.toContinuousLinearMap‖ ^ 2 / ((2 * Real.pi) * r)) * ‖d‖ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  intro P
  let v := P u
  let G := affinePhysicalLeray D
  let A : Packet := 𝓕 (v - G v)
  let C := ‖D.symm.toContinuousLinearMap‖ ^ 2 / ((2 * Real.pi) * r)
  let dF : ScalarPacket := 𝓕 d
  let B : ScalarPacket := (C : ℂ) • dF
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hV : v ∈ packetFourierBand K := (packetFourierBand K).starProjection_apply_mem u
  have hSub : u - v ∈ packetFourierBand Kᶜ := packetFourierBand_projection_complement_support_measurable hK u
  have hAnn : ∀ᵐ ξ ∂vol, ξ ∈ K → (𝓕 v : Packet) ξ = (𝓕 u : Packet) ξ := by
    have hSubEq : (𝓕 (u - v) : Packet) = (𝓕 u : Packet) - (𝓕 v : Packet) :=
      (Lp.fourierTransformₗᵢ V C³).map_sub u v
    change ∀ᵐ ξ ∂vol, ξ ∉ Kᶜ → (𝓕 (u - v) : Packet) ξ = 0 at hSub
    rw [hSubEq] at hSub
    filter_upwards [hSub, Lp.coeFn_sub (𝓕 u : Packet) (𝓕 v : Packet)] with ξ hsub hcoe hξ
    have hz := hsub (show ξ ∉ Kᶜ by simpa only [mem_compl_iff, not_not] using hξ)
    change ((𝓕 u : Packet) - (𝓕 v : Packet)) ξ = _ at hcoe
    rw [hcoe] at hz
    exact (sub_eq_zero.mp hz).symm
  have hA : (A : V → C³) =ᵐ[vol] fun ξ =>
      (𝓕 v : Packet) ξ - affineBesselLeraySymbol D ξ ((𝓕 v : Packet) ξ) := by
    have hFourierSub : (𝓕 (v - G v) : Packet) = (𝓕 v : Packet) - (𝓕 (G v) : Packet) :=
      (Lp.fourierTransformₗᵢ V C³).map_sub v (G v)
    change ((𝓕 (v - G v) : Packet) : V → C³) =ᵐ[vol] _
    rw [hFourierSub, show (𝓕 (G v) : Packet) = affineBesselLerayCoordinate D (𝓕 v) from
      fourier_affinePhysicalLeray D v]
    exact (Lp.coeFn_sub (𝓕 v : Packet) (affineBesselLerayCoordinate D (𝓕 v))).trans
      ((coeFn_affineBesselLerayCoordinate D (𝓕 v)).mono fun ξ hξ => by simp only [Pi.sub_apply, hξ])
  have hPoint : ∀ᵐ ξ ∂vol, ‖A ξ‖ ≤ ‖B ξ‖ := by
    filter_upwards [hA, hV, hAnn, hDiv, Lp.coeFn_smul (C : ℂ) dF] with ξ hAξ hVξ hAnnξ hDivξ hBξ
    change B ξ = _ at hBξ
    rw [hBξ, Pi.smul_apply, norm_smul, Complex.norm_of_nonneg hC, hAξ]
    by_cases hξ : ξ ∈ K
    · rw [hAnnξ hξ]
      have hDen : 0 < 2 * Real.pi := by positivity
      have hNorm : ‖dF ξ‖ =
          (2 * Real.pi) * ‖⟪D (affineFrequencyCovector ξ), D ((𝓕 u : Packet) ξ)⟫_ℂ‖ := by
        dsimp only [dF]
        rw [hDivξ, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hDen.le]
      rw [hNorm]
      refine (norm_sub_affineBesselLeraySymbol_le_of_floor D hr ξ (hFloor ξ hξ) _).trans_eq ?_
      dsimp only [C]
      field_simp [hDen.ne', hr.ne']
    · rw [hVξ hξ, map_zero, sub_zero, norm_zero]
      positivity
  have hNorm : ‖A‖ ≤ ‖B‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp B).eLpNorm_lt_top.ne (eLpNorm_mono_ae (p := 2) hPoint)
  change ‖v - G v‖ ≤ C * ‖d‖
  simpa only [A, B, dF, Lp.norm_fourier_eq, norm_smul, Complex.norm_of_nonneg hC] using hNorm

#print axioms norm_bandProjection_sub_affinePhysicalLeray_le_metricDivergence

end NavierStokes
