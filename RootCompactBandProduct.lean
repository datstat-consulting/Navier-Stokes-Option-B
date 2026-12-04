import EuclideanHeatConvolution
import AffineBoundaryFluxLp
import PhaseSpaceCompactness
import AffinePressureL2

open Filter MeasureTheory Set
open scoped Convolution ENNReal FourierTransform Pointwise

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol

private theorem inverseFourier_congr_ae_scalar {f g : V → ℂ} (h : f =ᵐ[vol] g) :
    𝓕⁻ f = 𝓕⁻ g := by
  funext x
  simpa only [Real.fourierInv_eq_fourier_neg] using Real.fourier_congr_ae h (-x)

/-- The product of two compact-band physical slices occupies the sum of
    their Fourier bands. This applies to any (L^2) representative of the
    same product. -/
theorem ae_fourier_product_zero_off_compactBand_add
    {K L : Set V} (hK : IsCompact K) (hL : IsCompact L)
    (u v w : Signal)
    (hu : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u : Signal) ξ = 0)
    (hv : ∀ᵐ ξ ∂vol, ξ ∉ L → (𝓕 v : Signal) ξ = 0)
    (hw : ∀ᵐ x ∂vol, w x = u x * v x) :
    ∀ᵐ ξ ∂vol, ξ ∉ K + L → (𝓕 w : Signal) ξ = 0 := by
  let A : Signal := 𝓕 u
  let B : Signal := 𝓕 v
  let a := K.indicator (A : V → ℂ)
  let b := L.indicator (B : V → ℂ)
  have ha : a =ᵐ[vol] (A : V → ℂ) := by
    filter_upwards [hu] with ξ hξ
    by_cases h : ξ ∈ K
    · exact indicator_of_mem h _
    · rw [show a ξ = 0 from indicator_of_notMem h _, hξ h]
  have hb : b =ᵐ[vol] (B : V → ℂ) := by
    filter_upwards [hv] with ξ hξ
    by_cases h : ξ ∈ L
    · exact indicator_of_mem h _
    · rw [show b ξ = 0 from indicator_of_notMem h _, hξ h]
  have hAi : Integrable (A : V → ℂ) vol := integrable_of_compact_spectrum hK A hu
  have hBi : Integrable (B : V → ℂ) vol := integrable_of_compact_spectrum hL B hv
  have haI : Integrable a vol := hAi.congr ha.symm
  have hbI : Integrable b vol := hBi.congr hb.symm
  have ha₂ : MemLp a 2 vol := (Lp.memLp A).ae_eq ha.symm
  have hb₂ : MemLp b 2 vol := (Lp.memLp B).ae_eq hb.symm
  let M : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  let c := a ⋆[M, vol] b
  have hcI : Integrable c vol := haI.integrable_convolution M hbI
  have hZero (ξ : V) (hξ : ξ ∉ K + L) : c ξ = 0 := by
    change (∫ η, a η * b (ξ - η)) = 0
    have hz (η : V) : a η * b (ξ - η) = 0 := by
      by_cases hη : η ∈ K
      · have hbOut : ξ - η ∉ L := fun h =>
          hξ (Set.mem_add.mpr ⟨η, hη, ξ - η, h, by abel⟩)
        rw [show b (ξ - η) = 0 from indicator_of_notMem hbOut _, mul_zero]
      · rw [show a η = 0 from indicator_of_notMem hη _, zero_mul]
    simp only [hz, integral_zero]
  let C := (eLpNorm a 2 vol).toReal * (eLpNorm b 2 vol).toReal
  have hBound (ξ : V) : ‖c ξ‖ ≤ C := by
    have hn := (volume : Measure V).measurePreserving_neg
    have hShift : MeasurePreserving (fun η : V => ξ - η) vol vol := by
      simpa only [Function.comp_apply, sub_eq_add_neg] using
        (measurePreserving_add_left vol ξ).comp hn
    obtain ⟨_, hprod⟩ := integrable_and_integral_normProduct_le ha₂ (hb₂.comp_measurePreserving hShift)
    rw [eLpNorm_comp_measurePreserving hb₂.aestronglyMeasurable hShift] at hprod
    change ‖∫ η, a η * b (ξ - η)‖ ≤ C
    have hCauchy : ‖∫ η, a η * b (ξ - η)‖ ≤ ∫ η, ‖a η‖ * ‖b (ξ - η)‖ := by
      simpa only [norm_mul] using norm_integral_le_integral_norm (fun η => a η * b (ξ - η))
    exact hCauchy.trans hprod
  let S := K + L
  have hS : IsCompact S := hK.add hL
  let μ := (volume : Measure V).restrict S
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have hcS : MemLp c 2 μ :=
    MemLp.of_bound (hcI.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
      (Eventually.of_forall hBound)
  have hc₂ : MemLp c 2 vol := by
    have hInd := (memLp_indicator_iff_restrict hS.isClosed.measurableSet).mpr hcS
    refine hInd.ae_eq (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ S
    · exact indicator_of_mem hξ _
    · exact (indicator_of_notMem hξ _).trans (hZero ξ hξ).symm
  let T : Signal := hc₂.toLp c
  have hTi : Integrable (T : V → ℂ) vol := hcI.congr hc₂.coeFn_toLp.symm
  have hRepU : (u : V → ℂ) =ᵐ[vol] 𝓕⁻ a := by
    have h := ae_inverseFourierLp_eq_integral_of_integrable A hAi
    change (𝓕⁻ (𝓕 u) : Signal) =ᵐ[vol] 𝓕⁻ (A : V → ℂ) at h
    have hInvU : (𝓕⁻ (𝓕 u) : Signal) = u := (Lp.fourierTransformₗᵢ V ℂ).symm_apply_apply u
    rw [hInvU] at h
    rw [inverseFourier_congr_ae_scalar ha]
    exact h
  have hRepV : (v : V → ℂ) =ᵐ[vol] 𝓕⁻ b := by
    have h := ae_inverseFourierLp_eq_integral_of_integrable B hBi
    change (𝓕⁻ (𝓕 v) : Signal) =ᵐ[vol] 𝓕⁻ (B : V → ℂ) at h
    have hInvV : (𝓕⁻ (𝓕 v) : Signal) = v := (Lp.fourierTransformₗᵢ V ℂ).symm_apply_apply v
    rw [hInvV] at h
    rw [inverseFourier_congr_ae_scalar hb]
    exact h
  have hInv (x : V) : 𝓕⁻ c x = 𝓕⁻ a x * 𝓕⁻ b x := by
    simp only [Real.fourierInv_eq_fourier_neg, c, M]
    exact fourier_smul_convolution_of_integrable haI hbI (-x)
  have hRepT : ((𝓕⁻ T : Signal) : V → ℂ) =ᵐ[vol] 𝓕⁻ c := by
    have hEq := ae_inverseFourierLp_eq_integral_of_integrable T hTi
    exact hEq.trans (Eventually.of_forall (congrFun (inverseFourier_congr_ae_scalar hc₂.coeFn_toLp)))
  have hW : w = (𝓕⁻ T : Signal) := by
    apply Lp.ext
    filter_upwards [hw, hRepU, hRepV, hRepT] with x hwx hux hvx htx
    rw [hwx, hux, hvx, htx, hInv]
  have hF : (𝓕 w : Signal) = T := by
    rw [hW]
    exact (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply T
  rw [hF]
  exact hc₂.coeFn_toLp.mono fun ξ hξ hOut => hξ.trans (hZero ξ hOut)

local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 vol
local notation "Tensor" => Lp ComplexPressureStress 2 vol

private theorem ae_fourier_compLpL_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F] (A : E →L[ℂ] F) (u : Lp E 2 vol) :
    ∀ᵐ ξ ∂vol, (𝓕 (A.compLpL 2 vol u) : Lp F 2 vol) ξ = A ((𝓕 u : Lp E 2 vol) ξ) := by
  rw [fourier_compLpL]
  exact A.coeFn_compLpL (𝓕 u)

set_option maxHeartbeats 1800000 in
/-- The actual velocity stress has Fourier support in the sum of the
    velocity bands, as verified component by component. -/
theorem ae_fourier_velocityStress_zero_off_band_add
    {K L : Set V} (hK : IsCompact K) (hL : IsCompact L)
    (u v : Packet) (S : Tensor)
    (hu : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u : Packet) ξ = 0)
    (hv : ∀ᵐ ξ ∂vol, ξ ∉ L → (𝓕 v : Packet) ξ = 0)
    (hS : ∀ᵐ x ∂vol, S x = velocityPressureStress (u x) (v x)) :
    ∀ᵐ ξ ∂vol, ξ ∉ K + L → (𝓕 S : Tensor) ξ = 0 := by
  have hComponent (i : Fin 3 × Fin 3) : ∀ᵐ ξ ∂vol, ξ ∉ K + L → (𝓕 S : Tensor) ξ i = 0 := by
    let A : C³ →L[ℂ] ℂ := EuclideanSpace.proj i.1
    let B : C³ →L[ℂ] ℂ := EuclideanSpace.proj i.2
    let C : ComplexPressureStress →L[ℂ] ℂ := EuclideanSpace.proj i
    let u₁ := A.compLpL 2 vol u
    let v₁ := B.compLpL 2 vol v
    let s₁ := C.compLpL 2 vol S
    have hu₁ : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u₁ : Signal) ξ = 0 := by
      filter_upwards [hu, ae_fourier_compLpL_apply A u] with ξ hξ hA hOut
      rw [hA, hξ hOut, map_zero]
    have hv₁ : ∀ᵐ ξ ∂vol, ξ ∉ L → (𝓕 v₁ : Signal) ξ = 0 := by
      filter_upwards [hv, ae_fourier_compLpL_apply B v] with ξ hξ hB hOut
      rw [hB, hξ hOut, map_zero]
    have hS₁ : ∀ᵐ x ∂vol, s₁ x = u₁ x * v₁ x := by
      filter_upwards [hS, A.coeFn_compLpL u, B.coeFn_compLpL v, C.coeFn_compLpL S]
        with x hx hAx hBx hCx
      rw [hCx, hAx, hBx, hx]
      rfl
    filter_upwards [ae_fourier_product_zero_off_compactBand_add hK hL u₁ v₁ s₁ hu₁ hv₁ hS₁,
      ae_fourier_compLpL_apply C S] with ξ hξ hC hOut
    exact hC.symm.trans (hξ hOut)
  filter_upwards [ae_all_iff.mpr hComponent] with ξ hξ hOut
  apply PiLp.ext
  intro i
  exact hξ i hOut

/-- A spatially constant affine metric preserves the band of the raised
    velocity. Its actual represented quadratic stress occupies the
    double band, even if the velocity band itself excludes zero. -/
theorem ae_fourier_affineVelocityStress_zero_off_doubleBand
    {K : Set V} (hK : IsCompact K) (M : C³ →L[ℂ] C³)
    (u : Packet) (S : Tensor) (hu : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u : Packet) ξ = 0)
    (hS : (velocityPressureStressL1 u (M.compLpL 2 vol u) : V → ComplexPressureStress) =ᵐ[vol]
      (S : V → ComplexPressureStress)) :
    ∀ᵐ ξ ∂vol, ξ ∉ K + K → (𝓕 S : Tensor) ξ = 0 := by
  let v := M.compLpL 2 vol u
  have hv : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 v : Packet) ξ = 0 := by
    filter_upwards [hu, ae_fourier_compLpL_apply M u] with ξ hξ hM hOut
    rw [hM, hξ hOut, map_zero]
  apply ae_fourier_velocityStress_zero_off_band_add hK hK u v S hu hv
  exact hS.symm.trans (coeFn_velocityPressureStressL1 u v)

end NavierStokes
