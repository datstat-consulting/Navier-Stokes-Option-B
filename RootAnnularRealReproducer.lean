import RootAnnularSolenoidalReproducer
import RootAffineLerayRealProjection

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Field" => 𝓢(V, C³)
local notation "E" => ContinuousLinearEquiv.refl ℂ C³

private theorem affineFrameInverseTranspose_identity :
    affineFrameInverseTranspose (ContinuousLinearEquiv.refl ℝ Space) = E := by
  let F := ContinuousLinearEquiv.refl ℝ Space
  let D := affineFrameInverseTranspose F
  have hTranspose (v : Space) : spatialTranspose F.symm.toContinuousLinearMap v = v := by
    funext i
    simp [F, spatialTranspose_apply, basis, Pi.single_apply]
  have hreal (v : Space) : D (complexAffineVelocity v) = complexAffineVelocity v := by
    rw [affineFrameInverseTranspose_apply_real]
    exact congrArg complexAffineVelocity (hTranspose v)
  apply ContinuousLinearEquiv.ext
  funext z
  change D z = z
  let r (j : Fin 3) := (z j).re
  let s (j : Fin 3) := (z j).im
  have hsplit : complexAffineVelocity r + Complex.I • complexAffineVelocity s = z := by
    apply PiLp.ext
    intro j
    change ((z j).re : ℂ) + Complex.I * ((z j).im : ℂ) = z j
    rw [mul_comm Complex.I, Complex.re_add_im]
  calc
    _ = D (complexAffineVelocity r + Complex.I • complexAffineVelocity s) := congrArg D hsplit.symm
    _ = complexAffineVelocity r + Complex.I • complexAffineVelocity s := by simp only [map_add, map_smul, hreal]
    _ = z := hsplit

private theorem rootPacketRealProjection_eq_self_of_schwartzHermitian
    {K : Set V} (hK : IsCompact K) (φ : Field) (hφ : φ.toLp 2 vol ∈ packetFourierBand K)
    (hHerm : ∀ ξ (j : Fin 3), star ((𝓕 φ : Field) (-ξ) j) = (𝓕 φ : Field) ξ j) :
    rootPacketRealProjection (φ.toLp 2 vol) = φ.toLp 2 vol := by
  let u := φ.toLp 2 vol
  let F := Lp.fourierTransformₗᵢ V C³
  have hF : (𝓕 u : Packet) = (𝓕 φ : Field).toLp 2 vol := SchwartzMap.toLp_fourier_eq φ
  have hRep : ∀ᵐ ξ ∂vol, (𝓕 u : Packet) ξ = (𝓕 φ : Field) ξ := by
    rw [hF]
    exact (𝓕 φ : Field).coeFn_toLp 2 vol
  apply F.injective
  apply Lp.ext
  filter_upwards [ae_rootPacketRealProjection_fourier_of_packetFourierBand hK hφ, hRep,
    (vol).measurePreserving_neg.quasiMeasurePreserving.ae hRep] with ξ hReal hPos hNeg
  have hNeg' : (𝓕 u : Packet) (-ξ) = (𝓕 φ : Field) (-ξ) := hNeg
  apply PiLp.ext
  intro i
  change (𝓕 (rootPacketRealProjection u) : Packet) ξ i = (𝓕 u : Packet) ξ i
  rw [hReal i, hNeg', hPos, hHerm ξ i, ← two_mul, mul_comm 2, mul_div_cancel_right₀ _ (by norm_num)]

private theorem exists_real_schwartz_Leray_with_hermitian_input
    {K : Set V} (hK : IsCompact K) (η : 𝓢(V, ℂ)) (hη : HasCompactSupport (η : V → ℂ))
    (hηzero : (0 : V) ∉ tsupport (η : V → ℂ))
    (φ : Field) (hφ : φ.toLp 2 vol ∈ packetFourierBand K)
    (hBand : ∀ ξ, η ξ ≠ 1 → (𝓕 φ : Field) ξ = 0)
    (hHerm : ∀ ξ (j : Fin 3), star ((𝓕 φ : Field) (-ξ) j) = (𝓕 φ : Field) ξ j) :
    ∃ ψ : Field, ψ.toLp 2 vol ∈ annularEuclideanSolenoidalBand K ∧
      (∀ y, ψ y = complexAffineVelocity (complexPacketRealVelocity (ψ y))) ∧
      ∀ ξ z, ⟪affineFrequencyCovector ξ, z⟫_ℂ = 0 →
        ⟪(𝓕 ψ : Field) ξ, z⟫_ℂ = ⟪(𝓕 φ : Field) ξ, z⟫_ℂ := by
  obtain ⟨ψ, hψ, hSol, hRead⟩ := exists_schwartz_euclideanLeray_with_transverse_read η hη hηzero φ hφ hBand
  have hRealφ := rootPacketRealProjection_eq_self_of_schwartzHermitian hK φ hφ hHerm
  have hComm := affinePhysicalLeray_commutes_rootPacketRealProjection_of_band (ContinuousLinearEquiv.refl ℝ Space) hK hφ
  rw [affineFrameInverseTranspose_identity] at hComm
  have hRealψ : rootPacketRealProjection (ψ.toLp 2 vol) = ψ.toLp 2 vol := by
    rw [hψ, ← hComm, hRealφ]
  let Q := complexAffineVelocityCLM.comp complexPacketRealVelocity
  have hAE : (ψ : V → C³) =ᵐ[vol] fun y => Q (ψ y) := by
    have hRep := coeFn_rootPacketRealProjection (ψ.toLp 2 vol)
    rw [hRealψ] at hRep
    filter_upwards [hRep, ψ.coeFn_toLp 2 vol] with y hP hy
    rw [hy] at hP
    exact hP
  exact ⟨ψ, hSol, congrFun ((ψ.continuous.ae_eq_iff_eq vol (Q.continuous.comp ψ.continuous)).mp hAE), hRead⟩

/-- An even real annular Fourier plateau yields fixed physically real,
    solenoidal Schwartz tests with the exact transverse coordinate read. -/
theorem exists_real_annularSolenoidal_coordinate_reproducers
    (p η : 𝓢(V, ℂ)) (hη : HasCompactSupport (η : V → ℂ)) (hηzero : (0 : V) ∉ tsupport (η : V → ℂ))
    {K : Set V} (hK : IsCompact K) (hp : ∀ ξ ∉ K, p ξ = 0) (hBand : ∀ ξ, η ξ ≠ 1 → p ξ = 0)
    (hpHerm : ∀ ξ, star (p (-ξ)) = p ξ) :
    ∃ ψ : Fin 3 → Field,
      (∀ i, (ψ i).toLp 2 vol ∈ annularEuclideanSolenoidalBand K ∧
        ∀ y, ψ i y = complexAffineVelocity (complexPacketRealVelocity (ψ i y))) ∧
      ∀ (i : Fin 3) (ξ : V) (z : C³), p ξ = 1 → ⟪affineFrequencyCovector ξ, z⟫_ℂ = 0 →
        ⟪(𝓕 (ψ i) : Field) ξ, z⟫_ℂ = z i := by
  classical
  let A (i : Fin 3) := ContinuousLinearMap.toSpanSingleton ℂ (complexAffineVelocity (basis i))
  let G (i : Fin 3) := SchwartzMap.postcompCLM (A i) p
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
  have hHerm (i : Fin 3) (ξ : V) (j : Fin 3) : star ((𝓕 (φ i) : Field) (-ξ) j) = (𝓕 (φ i) : Field) ξ j := by
    rw [hF i ξ, hF i (-ξ)]
    change star (p (-ξ) * (basis i j : ℂ)) = p ξ * (basis i j : ℂ)
    rw [star_mul', hpHerm ξ, Complex.star_def, Complex.conj_ofReal]
  choose ψ hSol hReal hRead using fun i =>
    exists_real_schwartz_Leray_with_hermitian_input hK η hη hηzero (φ i) (hφ i) (hFit i) (hHerm i)
  refine ⟨ψ, fun i => ⟨hSol i, hReal i⟩, ?_⟩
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

#print axioms exists_real_annularSolenoidal_coordinate_reproducers

end NavierStokes
