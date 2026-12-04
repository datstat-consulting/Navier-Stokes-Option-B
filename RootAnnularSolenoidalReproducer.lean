import AffineAnnularPressureRecovery
import AffineLerayAdjointRange

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Field" => 𝓢(V, C³)
local notation "E" => ContinuousLinearEquiv.refl ℂ C³

private theorem continuous_rootReproducerCovector : Continuous affineFrequencyCovector := by
  let P := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).symm
  exact P.continuous.comp (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)

private theorem fourier_schwartzPressureGradient_apply (p : 𝓢(V, ℂ)) (ξ : V) :
    (𝓕 (schwartzPressureGradient p) : Field) ξ =
      ((2 * Real.pi * Complex.I) * (𝓕 p : 𝓢(V, ℂ)) ξ) • affineFrequencyCovector ξ := by
  let g := schwartzPressureGradient p
  let gFourier : Field := 𝓕 g
  let pFourier : 𝓢(V, ℂ) := 𝓕 p
  let f (ξ : V) := ((2 * Real.pi * Complex.I) * pFourier ξ) • affineFrequencyCovector ξ
  have hf : Continuous f := (continuous_const.mul pFourier.continuous).smul continuous_rootReproducerCovector
  have hL2 := ae_fourier_schwartz_pressure_gradient p g (fun i y => schwartzPressureGradient_apply p y i)
  rw [SchwartzMap.toLp_fourier_eq g, SchwartzMap.toLp_fourier_eq p] at hL2
  have hAE : (gFourier : V → C³) =ᵐ[vol] f := by
    filter_upwards [hL2, gFourier.coeFn_toLp 2 vol, pFourier.coeFn_toLp 2 vol] with z hL hG hP
    change (gFourier.toLp 2 vol : Packet) z = _ at hL
    rw [hG, hP] at hL
    exact hL
  exact congrFun ((gFourier.continuous.ae_eq_iff_eq vol hf).mp hAE) ξ

/-- An annular Schwartz packet has a Schwartz Euclidean Leray representative.
    Its Fourier read on each transverse vector is unchanged pointwise. -/
theorem exists_schwartz_euclideanLeray_with_transverse_read
    (η : 𝓢(V, ℂ)) (hη : HasCompactSupport (η : V → ℂ)) (hηzero : (0 : V) ∉ tsupport (η : V → ℂ))
    (φ : Field) {K : Set V} (hφ : φ.toLp 2 vol ∈ packetFourierBand K)
    (hBand : ∀ ξ, η ξ ≠ 1 → (𝓕 φ : Field) ξ = 0) :
    ∃ ψ : Field, ψ.toLp 2 vol = affinePhysicalLeray E (φ.toLp 2 vol) ∧
      ψ.toLp 2 vol ∈ annularEuclideanSolenoidalBand K ∧
      ∀ ξ z, ⟪affineFrequencyCovector ξ, z⟫_ℂ = 0 →
        ⟪(𝓕 ψ : Field) ξ, z⟫_ℂ = ⟪(𝓕 φ : Field) ξ, z⟫_ℂ := by
  let P := affineAnnularPressure E η φ
  let G := schwartzPressureGradient P
  let ψ := φ - G
  let T := SchwartzMap.toLpCLM ℂ C³ 2 vol
  have hPressure := affinePhysicalLeray_add_annularPressureGradient E η φ hη hηzero hBand
  have hψ : ψ.toLp 2 vol = affinePhysicalLeray E (φ.toLp 2 vol) := by
    change T (φ - G) = _
    rw [map_sub]
    exact (eq_sub_of_add_eq hPressure).symm
  refine ⟨ψ, hψ, mem_annularEuclideanSolenoidalBand.mpr ?_, ?_⟩
  · rw [hψ]
    exact ⟨affinePhysicalLeray_mem_packetFourierBand E K hφ, affinePhysicalLeray_idempotent E _⟩
  · intro ξ z hz
    have hFourier : (𝓕 ψ : Field) = (𝓕 φ : Field) - (𝓕 G : Field) :=
      map_sub (SchwartzMap.fourierTransformCLM ℂ) φ G
    rw [hFourier, SchwartzMap.sub_apply, inner_sub_left, fourier_schwartzPressureGradient_apply P, inner_smul_left,
      hz, mul_zero, sub_zero]

private noncomputable def chartBasisInjection (i : Fin 3) : ℂ →L[ℂ] C³ :=
  ContinuousLinearMap.toSpanSingleton ℂ (complexAffineVelocity (basis i))

/-- Starting with a fixed annular symbol equal to one at the sampling
    frequencies, obtain three fixed solenoidal Schwartz coordinate readers. -/
theorem exists_annularSolenoidal_coordinate_reproducers
    (p η : 𝓢(V, ℂ)) (hη : HasCompactSupport (η : V → ℂ)) (hηzero : (0 : V) ∉ tsupport (η : V → ℂ))
    {K : Set V} (hp : ∀ ξ ∉ K, p ξ = 0) (hBand : ∀ ξ, η ξ ≠ 1 → p ξ = 0) :
    ∃ ψ : Fin 3 → Field,
      (∀ i, (ψ i).toLp 2 vol ∈ annularEuclideanSolenoidalBand K) ∧
      ∀ (i : Fin 3) (ξ : V) (z : C³), p ξ = 1 → ⟪affineFrequencyCovector ξ, z⟫_ℂ = 0 →
        ⟪(𝓕 (ψ i) : Field) ξ, z⟫_ℂ = z i := by
  classical
  let G (i : Fin 3) := SchwartzMap.postcompCLM (chartBasisInjection i) p
  let φ (i : Fin 3) : Field := 𝓕⁻ (G i)
  have hF (i : Fin 3) (ξ : V) : (𝓕 (φ i) : Field) ξ = p ξ • complexAffineVelocity (basis i) := by
    change (𝓕 (𝓕⁻ (G i)) : Field) ξ = _
    rw [FourierTransform.fourier_fourierInv_eq, SchwartzMap.postcompCLM_apply]
    rfl
  have hφ (i : Fin 3) : (φ i).toLp 2 vol ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 ((φ i).toLp 2 vol) : Packet) ξ = 0
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 (φ i) : Field).coeFn_toLp 2 vol] with ξ hRep hOut
    rw [hRep, hF i ξ, hp ξ hOut, zero_smul]
  have hFit (i : Fin 3) (ξ : V) (hξ : η ξ ≠ 1) : (𝓕 (φ i) : Field) ξ = 0 := by
    rw [hF i ξ, hBand ξ hξ, zero_smul]
  choose ψ hψ hSol hRead using fun i =>
    exists_schwartz_euclideanLeray_with_transverse_read η hη hηzero (φ i) (hφ i) (hFit i)
  refine ⟨ψ, hSol, ?_⟩
  intro i ξ z hpξ hz
  rw [hRead i ξ z hz, hF i ξ, hpξ, one_smul, PiLp.inner_apply]
  have hBasis (j : Fin 3) : ⟪(complexAffineVelocity (basis i)) j, z j⟫_ℂ = (if j = i then z j else 0) := by
    change ⟪(basis i j : ℂ), z j⟫_ℂ = _
    rw [RCLike.inner_apply', Complex.conj_ofReal]
    by_cases hj : j = i
    · subst j
      simp [basis, Pi.single_apply]
    · simp [basis, hj]
  simp_rw [hBasis]
  simp

#print axioms exists_schwartz_euclideanLeray_with_transverse_read
#print axioms exists_annularSolenoidal_coordinate_reproducers

end NavierStokes
