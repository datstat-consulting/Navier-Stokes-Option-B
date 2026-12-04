import RootCompactPressureGradient
import RootAffinePressureMetric
import PeriodicIntegration
import RootCompactBandProduct
import RootBandedAffineDivergence

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Pointwise Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol
local notation "PressurePacket" => Lp ℂ 2 vol
local notation "Index" => Fin 3 × Fin 3
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private noncomputable abbrev κ : ℂ := 2 * Real.pi * Complex.I

private noncomputable def divergenceEntry (k : Index) : C³ →L[ℂ] C³ :=
  (EuclideanSpace.proj k.2 : C³ →L[ℂ] ℂ).smulRight (EuclideanSpace.single k.1 (1 : ℂ))

private theorem divergenceEntry_apply (k : Index) (u : C³) (i : Fin 3) :
    divergenceEntry k u i = if i = k.1 then u k.2 else 0 := by
  change u k.2 * (EuclideanSpace.single k.1 (1 : ℂ) : C³) i = _
  by_cases h : i = k.1 <;> simp [EuclideanSpace.single, h]

private theorem sum_divergenceEntry (Z : Index → C³) (i : Fin 3) :
    (∑ k, divergenceEntry k (Z k)) i = ∑ j : Fin 3, Z (i, j) j := by
  change (EuclideanSpace.proj i : C³ →L[ℂ] ℂ) (∑ k, divergenceEntry k (Z k)) = _
  rw [map_sum, Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ j : Fin 3, ∑ l : Fin 3, divergenceEntry (l, j) (Z (l, j)) i) = _
  simp only [divergenceEntry_apply]
  simp

private theorem ae_divergencePacket_sum (I : Finset Index) (f : Index → Packet) :
    ((∑ i ∈ I, f i : Packet) : V → C³) =ᵐ[vol] fun ξ => ∑ i ∈ I, f i ξ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := vol) (p := 2) (E := C³))
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih, Lp.coeFn_add (f i) (∑ j ∈ I, f j)] with ξ hξ hsum
    simpa only [Finset.sum_insert hi, Pi.add_apply, hξ] using hsum

set_option maxHeartbeats 950000 in
/-- A compact-band tensor has a raw spatial divergence packet. Its
    Fourier symbol and real coordinate derivatives use the same stress. -/
theorem exists_compactStressDivergencePacket
    {K : Set V} (hK : IsCompact K) (S : Stress)
    (hS : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 S : Stress) ξ = 0)
    (φ : Index → Pressure) (t : ℝ) (hφ : ∀ k, Continuous (fun x : Space => φ k (x, t)))
    (hRep : ∀ᵐ x ∂vol, ∀ k, φ k (chart x, t) = (S x k).re) :
    ∃ B ∈ packetFourierBand K,
      (∀ᵐ ξ ∂vol, (𝓕 B : Packet) ξ = rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ)) ∧
      ∀ᵐ x ∂vol, rootPacketRealProjection B x = complexAffineVelocity
        (fun i => ∑ j : Fin 3, spatialPressureGradient (φ (i, j)) (chart x, t) j) := by
  classical
  let U (k : Index) : PressurePacket := (EuclideanSpace.proj k : ComplexPressureStress →L[ℂ] ℂ).compLpL 2 vol S
  have hFrequency (k : Index) : ∀ᵐ ξ ∂vol, (𝓕 (U k) : PressurePacket) ξ = (𝓕 S : Stress) ξ k := by
    change ∀ᵐ ξ ∂vol, (𝓕 ((EuclideanSpace.proj k : ComplexPressureStress →L[ℂ] ℂ).compLpL 2 vol S) :
      PressurePacket) ξ = (𝓕 S : Stress) ξ k
    rw [fourier_compLpL]
    exact (EuclideanSpace.proj k : ComplexPressureStress →L[ℂ] ℂ).coeFn_compLpL (𝓕 S : Stress)
  have hU (k : Index) : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (U k) : PressurePacket) ξ = 0 := by
    filter_upwards [hFrequency k, hS] with ξ hξ hKξ hOut
    rw [hξ, hKξ hOut, PiLp.zero_apply]
  have hUrep (k : Index) : ∀ᵐ x ∂vol, φ k (chart x, t) = (U k x).re := by
    filter_upwards [hRep, (EuclideanSpace.proj k : ComplexPressureStress →L[ℂ] ℂ).coeFn_compLpL (p := 2) (μ := vol) S]
      with x hx hu
    change U k x = S x k at hu
    rw [hu]
    exact hx k
  have hEach (k : Index) := exists_compactPressureSpatialGradientPacket hK (U k) (hU k) (φ k) t (hφ k) (hUrep k)
  choose G hGBand hGFourier hGReal using hEach
  let E (k : Index) := (divergenceEntry k).compLpL 2 vol
  let B : Packet := ∑ k, E k (G k)
  have hB : B ∈ packetFourierBand K :=
    (packetFourierBand K).sum_mem fun k _ => packetFourierBand_compLpL K (divergenceEntry k) (hGBand k)
  have hFourier : (𝓕 B : Packet) = ∑ k, E k (𝓕 (G k) : Packet) := by
    rw [show (𝓕 B : Packet) = ∑ k, (𝓕 (E k (G k)) : Packet) from
      map_sum (Lp.fourierTransformₗᵢ V C³) (fun k => E k (G k)) Finset.univ]
    exact Finset.sum_congr rfl fun k _ => fourier_compLpL (divergenceEntry k) (G k)
  refine ⟨B, hB, ?_, ?_⟩
  · rw [hFourier]
    have hE : ∀ᵐ ξ ∂vol, ∀ k, E k (𝓕 (G k) : Packet) ξ = divergenceEntry k ((𝓕 (G k) : Packet) ξ) :=
      ae_all_iff.mpr fun k => (divergenceEntry k).coeFn_compLpL (𝓕 (G k) : Packet)
    filter_upwards [ae_divergencePacket_sum Finset.univ (fun k => E k (𝓕 (G k) : Packet)), hE,
      ae_all_iff.mpr hGFourier, ae_all_iff.mpr hFrequency] with ξ hSum hEξ hGξ hUξ
    have hVec : (∑ k, E k (𝓕 (G k) : Packet) ξ) = ∑ k, divergenceEntry k ((𝓕 (G k) : Packet) ξ) :=
      Finset.sum_congr rfl fun k _ => hEξ k
    apply PiLp.ext
    intro i
    rw [hSum, hVec, sum_divergenceEntry]
    simp_rw [hGξ, hUξ]
    change (∑ j : Fin 3, (κ * (𝓕 S : Stress) ξ (i, j)) * (ξ j : ℂ)) =
      (EuclideanSpace.proj i : C³ →L[ℂ] ℂ) (rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ))
    rw [rootStressDivergenceSymbol, map_smul, map_sum]
    change (∑ j : Fin 3, (κ * (𝓕 S : Stress) ξ (i, j)) * (ξ j : ℂ)) =
      κ * ∑ j : Fin 3, (ξ j : ℂ) * (𝓕 S : Stress) ξ (i, j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have hE : ∀ᵐ x ∂vol, ∀ k, E k (G k) x = divergenceEntry k (G k x) :=
      ae_all_iff.mpr fun k => (divergenceEntry k).coeFn_compLpL (G k)
    have hProj : ∀ᵐ x ∂vol, ∀ k, rootPacketRealProjection (G k) x =
        complexAffineVelocity (complexPacketRealVelocity (G k x)) :=
      ae_all_iff.mpr fun k => coeFn_rootPacketRealProjection (G k)
    filter_upwards [coeFn_rootPacketRealProjection B, ae_divergencePacket_sum Finset.univ (fun k => E k (G k)),
      hE, hProj, ae_all_iff.mpr hGReal] with x hR hSum hEx hP hGX
    have hVec : (∑ k, E k (G k) x) = ∑ k, divergenceEntry k (G k x) := Finset.sum_congr rfl fun k _ => hEx k
    change B x = _ at hSum
    rw [hR, hSum, hVec]
    apply PiLp.ext
    intro i
    change (↑(((∑ k : Index, divergenceEntry k (G k x)) i).re) : ℂ) = _
    rw [sum_divergenceEntry, Complex.re_sum]
    change (↑(∑ j : Fin 3, (G (i, j) x j).re) : ℂ) =
      ↑(∑ j : Fin 3, spatialPressureGradient (φ (i, j)) (chart x, t) j)
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have h := congrArg (fun v : C³ => (v j).re) ((hP (i, j)).symm.trans (hGX (i, j)))
    simpa only [Complex.ofReal_re] using h

private theorem stress_product_divergence_eq_transport {W v : Velocity} (t : ℝ)
    (hW : Differentiable ℝ (fun x : Space => W (x, t)))
    (hv : Differentiable ℝ (fun x : Space => v (x, t)))
    (hdiv : ∀ x, spatialDivergence (fun y => v (y, t)) x = 0) (x : Space) :
    (fun i => ∑ j : Fin 3, spatialPressureGradient (fun z => W z i * v z j) (x, t) j) =
      spatialFDeriv W (x, t) (v (x, t)) := by
  let w (y : Space) := W (y, t)
  let u (y : Space) := v (y, t)
  have hw (i : Fin 3) : Differentiable ℝ (fun y => w y i) :=
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).differentiable.comp hW
  have hu (j : Fin 3) : Differentiable ℝ (fun y => u y j) :=
    (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ).differentiable.comp hv
  have hcoord (i j : Fin 3) :
      coordinateDerivative j (fun y => w y i) x = fderiv ℝ w x (basis j) i := by
    have h := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x (hW x).hasFDerivAt
    exact congrArg (fun A : Space →L[ℝ] ℝ => A (basis j)) h.fderiv
  have hBasis : ∑ j : Fin 3, u x j • basis j = u x := by
    ext i
    simp [basis, Finset.sum_apply, Pi.single_apply]
  have hZero : ∑ j : Fin 3, coordinateDerivative j (fun y => u y j) x = 0 :=
    hdiv x
  funext i
  change (∑ j : Fin 3, coordinateDerivative j (fun y => w y i * u y j) x) =
    fderiv ℝ w x (u x) i
  simp_rw [coordinateDerivative_mul (hw i) (hu _), hcoord]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hZero, mul_zero, add_zero]
  conv_rhs => rw [← hBasis]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

set_option maxHeartbeats 1300000 in
/-- The raw Fourier divergence of the raised velocity stress realizes the
    pointwise affine self-convection of the same real field. -/
theorem exists_compactSelfConvectionDivergencePacket
    {K : Set V} (hK : IsCompact K) (F : Space ≃L[ℝ] Space) (u : Packet)
    (S : Stress) (hS : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 S : Stress) ξ = 0)
    (W : Velocity) (t : ℝ) (hW : Differentiable ℝ (fun x : Space => W (x, t)))
    (hU : ∀ᵐ x ∂vol, u x = complexAffineVelocity (W (chart x, t)))
    (hdiv : ∀ x, spatialDivergence (fun y => affineSharp F (W (y, t))) x = 0) :
    let D := (affineFrameInverseTranspose F).toContinuousLinearMap
    let M := D.adjoint.comp D
    ((velocityPressureStressL1 u (M.compLpL 2 vol u) : V → ComplexPressureStress)
      =ᵐ[vol] (S : V → ComplexPressureStress)) →
    ∃ B ∈ packetFourierBand K,
      (∀ᵐ ξ ∂vol, (𝓕 B : Packet) ξ = rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ)) ∧
      ∀ᵐ x ∂vol, rootPacketRealProjection B x = complexAffineVelocity
        (spatialFDeriv W (chart x, t) (affineSharp F (W (chart x, t)))) := by
  intro D M hSRep
  let v (z : Spacetime) := affineSharp F (W z)
  let φ (k : Index) (z : Spacetime) := W z k.1 * v z k.2
  have hv : Differentiable ℝ (fun y : Space => v (y, t)) :=
    (affineSharp F).differentiable.comp hW
  have hφ (k : Index) : Continuous (fun x : Space => φ k (x, t)) :=
    ((continuous_apply k.1).comp hW.continuous).mul ((continuous_apply k.2).comp hv.continuous)
  have hRep : ∀ᵐ x ∂vol, ∀ k, φ k (chart x, t) = (S x k).re := by
    filter_upwards [hU, hSRep, coeFn_velocityPressureStressL1 u (M.compLpL 2 vol u),
      M.coeFn_compLpL (p := 2) (μ := vol) u] with x hu hs ht hm
    have hMetric : M (complexAffineVelocity (W (chart x, t))) =
        complexAffineVelocity (v (chart x, t)) :=
      affineFramePressureMetric_apply_real F _
    have hTensor : S x = velocityPressureStress (complexAffineVelocity (W (chart x, t)))
        (complexAffineVelocity (v (chart x, t))) := by
      rw [← hs, ht, hm, hu, hMetric]
    intro k
    rw [hTensor]
    change W (chart x, t) k.1 * v (chart x, t) k.2 =
      ((W (chart x, t) k.1 : ℂ) * (v (chart x, t) k.2 : ℂ)).re
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨B, hB, hFourier, hReadout⟩ := exists_compactStressDivergencePacket hK S hS φ t hφ hRep
  refine ⟨B, hB, hFourier, ?_⟩
  filter_upwards [hReadout] with x hx
  exact hx.trans (congrArg complexAffineVelocity (stress_product_divergence_eq_transport t hW hv hdiv (chart x)))

set_option maxHeartbeats 1300000 in
/-- The stress of a real affine Leray fixed point in a compact band has
    a raw self-convection packet in the sum of the velocity bands. -/
theorem exists_rootBandSelfConvectionDivergencePacket
    {K : Set V} (hK : IsCompact K) (F : Space ≃L[ℝ] Space) (u : Packet)
    (hu : u ∈ packetFourierBand K) (hReal : rootPacketRealProjection u = u)
    (hLeray : affinePhysicalLeray (affineFrameInverseTranspose F) u = u)
    (S : Stress) (t : ℝ) :
    let D := (affineFrameInverseTranspose F).toContinuousLinearMap
    let M := D.adjoint.comp D
    let W : Velocity := rootBandRealVelocity K hK (fun _ => u)
    ((velocityPressureStressL1 u (M.compLpL 2 vol u) : V → ComplexPressureStress)
      =ᵐ[vol] (S : V → ComplexPressureStress)) →
    ∃ B ∈ packetFourierBand (K + K),
      (∀ᵐ ξ ∂vol, (𝓕 B : Packet) ξ = rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ)) ∧
      ∀ᵐ x ∂vol, rootPacketRealProjection B x = complexAffineVelocity
        (spatialFDeriv W (chart x, t) (affineSharp F (W (chart x, t)))) := by
  intro D M W hS
  have hBand : ∀ᵐ ξ ∂vol, ξ ∉ K + K → (𝓕 S : Stress) ξ = 0 :=
    ae_fourier_affineVelocityStress_zero_off_doubleBand hK M u S hu hS
  have hW : Differentiable ℝ (fun x : Space => W (x, t)) :=
    (contDiff_rootBandRealEvaluation K hK u).differentiable (by simp)
  have hU : ∀ᵐ x ∂vol, u x = complexAffineVelocity (W (chart x, t)) := by
    have hProj := coeFn_rootPacketRealProjection u
    rw [hReal] at hProj
    filter_upwards [hProj, ae_rootBandRealEvaluation hK hu] with x hp hv
    exact hp.trans (congrArg complexAffineVelocity hv)
  exact exists_compactSelfConvectionDivergencePacket (hK.add hK) F u S hBand W t hW hU
    (spatialDivergence_affineSharp_rootBandRealEvaluation_eq_zero F hK hu hLeray) hS

end NavierStokes
