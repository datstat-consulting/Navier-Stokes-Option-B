import PeriodicAffineCutoffDiffusionBridge
import AffineBandDiffusionUpper
import AffineEuclideanLerayOrthogonal
import HilbertInvariantProjection
import AffinePressureExterior

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem ofReal_smul_packetValue (a : ℝ) (v : C³) : (a : ℂ) • v = a • v := by
  apply PiLp.ext
  intro i
  change (a : ℂ) * (v i) = a • v i
  exact Complex.real_smul.symm

/-- The pressure and physical-diffusion constructions use the same
    Euclidean form of the affine frame. -/
theorem euclideanPressureFrame_eq_affineEuclideanFrame (F : Space ≃L[ℝ] Space) :
    euclideanPressureFrame F = affineEuclideanFrame F := by
  ext x i
  rfl

/-- The Euclidean Leray projection commutes with the orthogonal projection
    onto a measurable Fourier band. -/
theorem affineEuclideanLeray_commutes_bandProjection {K : Set V} (hK : MeasurableSet K)
    (u : Packet) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    P (L u) = L (P u) := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  intro P L
  apply starProjection_commutes_of_invariant (packetFourierBand K) L
  · intro x hx
    exact affinePhysicalLeray_mem_packetFourierBand _ K hx
  · intro x hx
    rw [affineEuclideanLeray_selfAdjoint]
    exact affinePhysicalLeray_mem_packetFourierBand _ K hx

/-- A scalar annular diffusion multiplier commutes on the band with the
    physical Leray projection, including its affine variants. -/
theorem affineBandDiffusion_commutes_leray {K : Set V} (A : V ≃L[ℝ] V) (ν : ℝ)
    (D : Packet →L[ℝ] Packet)
    (hD : ∀ w ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D w) : Packet) ξ = ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 w : Packet) ξ)
    (G : C³ ≃L[ℂ] C³) (w : Packet) (hw : w ∈ packetFourierBand K) :
    affinePhysicalLeray G (D w) = D (affinePhysicalLeray G w) := by
  have hband : affinePhysicalLeray G w ∈ packetFourierBand K :=
    affinePhysicalLeray_mem_packetFourierBand G K hw
  have hDL := hD (affinePhysicalLeray G w) hband
  rw [fourier_affinePhysicalLeray] at hDL
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affinePhysicalLeray G (D w)) : Packet) =
    𝓕 (D (affinePhysicalLeray G w))
  rw [fourier_affinePhysicalLeray]
  apply Lp.ext
  filter_upwards [coeFn_affineBesselLerayCoordinate G (𝓕 (D w)),
    coeFn_affineBesselLerayCoordinate G (𝓕 w), hD w hw, hDL] with ξ hPD hP hDξ hDLξ
  rw [hPD, hDLξ, hDξ, hP]
  exact (affineBesselLeraySymbol G ξ).map_smul _ _

private theorem fourier_physicalMetricDiffusion (A : V ≃L[ℝ] V) (z : Packet) :
    (𝓕 (affinePhysicalMetricDiffusion A z) : Packet) = affineBesselMetricDiffusion 1 le_rfl A z := by
  let w := affineBesselMetricDiffusion 1 le_rfl A z
  change (𝓕 (physicalFourierSobolev 0 le_rfl w) : Packet) = w
  rw [fourier_physicalFourierSobolev]
  apply Lp.ext
  filter_upwards [coeFn_lowerFourierSobolev 0 0 le_rfl w] with ξ hξ
  rw [hξ, sub_self, annularSobolevWeight_zero, one_smul]

/-- The physical diffusion of an order-two packet has the expected
    unbounded Fourier symbol on its actual domain. -/
theorem ae_fourier_physicalMetricDiffusion (A : V ≃L[ℝ] V)
    (u z : Packet) (hz : RepresentsFourierSobolev 2 u z) :
    ∀ᵐ ξ ∂vol, (𝓕 (affinePhysicalMetricDiffusion A z) : Packet) ξ =
      affineMetricDiffusionSymbol A ξ • (𝓕 u : Packet) ξ := by
  rw [fourier_physicalMetricDiffusion]
  filter_upwards [coeFn_affineBesselMetricDiffusion le_rfl A z, hz] with ξ hd hrep
  rw [hd, hrep]
  have hc : weightedAffineMetricDiffusionSymbol 1 A ξ * annularSobolevWeight 2 ξ =
      affineMetricDiffusionSymbol A ξ := by
    unfold weightedAffineMetricDiffusionSymbol
    rw [mul_right_comm, ← annularSobolevWeight_add,
      show (-(1 : ℝ)) - 1 + 2 = 0 by norm_num, annularSobolevWeight_zero, one_mul]
  exact (smul_smul (weightedAffineMetricDiffusionSymbol 1 A ξ)
    (annularSobolevWeight 2 ξ) ((𝓕 u : Packet) ξ)).trans
      (congrArg (fun r : ℝ => r • ((𝓕 u : Packet) ξ)) hc)

set_option maxHeartbeats 6000000 in
/-- The physical affine diffusion and the positive annular diffusion
    cancel in the L² pairing, including an off-band forward field. -/
theorem affinePhysicalMetricDiffusion_band_pairing
    {K : Set V} (A : V ≃L[ℝ] V) (ν : ℝ) (D : Packet →L[ℝ] Packet)
    (hD : ∀ w ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D w) : Packet) ξ = ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 w : Packet) ξ)
    (u z w : Packet) (hz : RepresentsFourierSobolev 2 u z) (hw : w ∈ packetFourierBand K) :
    ⟪ν • affinePhysicalMetricDiffusion A z, w⟫_ℝ = -⟪u, D w⟫_ℝ := by
  let d := affinePhysicalMetricDiffusion A z
  let U : Packet := 𝓕 u
  let W : Packet := 𝓕 w
  let X : Packet := 𝓕 d
  let Y : Packet := 𝓕 (D w)
  have hpoint : ∀ᵐ ξ ∂vol, ν * (⟪X ξ, W ξ⟫_ℂ).re = -(⟪U ξ, Y ξ⟫_ℂ).re := by
    filter_upwards [ae_fourier_physicalMetricDiffusion A u z hz, hD w hw] with ξ hx hy
    change ν * (⟪(𝓕 d : Packet) ξ, (𝓕 w : Packet) ξ⟫_ℂ).re =
      -(⟪(𝓕 u : Packet) ξ, (𝓕 (D w) : Packet) ξ⟫_ℂ).re
    rw [hx, hy]
    rw [show affineMetricDiffusionSymbol A ξ • (𝓕 u : Packet) ξ =
      ((affineMetricDiffusionSymbol A ξ : ℝ) : ℂ) • (𝓕 u : Packet) ξ from
      (ofReal_smul_packetValue _ _).symm]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hXW : Integrable (fun ξ : V => (⟪X ξ, W ξ⟫_ℂ).re) :=
    Complex.reCLM.integrable_comp (L2.integrable_inner X W)
  have hUY : Integrable (fun ξ : V => (⟪U ξ, Y ξ⟫_ℂ).re) :=
    Complex.reCLM.integrable_comp (L2.integrable_inner U Y)
  have heq := integral_congr_ae hpoint
  rw [integral_const_mul, integral_neg] at heq
  have hXW' : (∫ ξ, (⟪X ξ, W ξ⟫_ℂ).re) = ⟪d, w⟫_ℝ := by
    change (∫ ξ, (⟪X ξ, W ξ⟫_ℂ).re) = (⟪d, w⟫_ℂ).re
    rw [← Lp.inner_fourier_eq d w, L2.inner_def]
    exact Complex.reCLM.integral_comp_comm (L2.integrable_inner X W)
  have hUY' : (∫ ξ, (⟪U ξ, Y ξ⟫_ℂ).re) = ⟪u, D w⟫_ℝ := by
    change (∫ ξ, (⟪U ξ, Y ξ⟫_ℂ).re) = (⟪u, D w⟫_ℂ).re
    rw [← Lp.inner_fourier_eq u (D w), L2.inner_def]
    exact Complex.reCLM.integral_comp_comm (L2.integrable_inner U Y)
  rw [hXW', hUY'] at heq
  exact (real_inner_smul_left d w ν).trans heq

set_option maxHeartbeats 6000000 in
/-- In a projected adjoint balance, positive annular diffusion cancels
    physical diffusion. The remaining generator is left explicit. -/
theorem affineProjectedAdjoint_diffusion_cancel
    {K : Set V} (hK : MeasurableSet K) (A : V ≃L[ℝ] V) (ν : ℝ)
    (B D X : Packet →L[ℝ] Packet)
    (hD : ∀ w ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D w) : Packet) ξ = ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 w : Packet) ξ)
    (hB : letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
      ∀ v, B.adjoint v = (packetFourierBand K).starProjection
        (D ((packetFourierBand K).starProjection v) + X ((packetFourierBand K).starProjection v)))
    (u v z : Packet) (hv : RepresentsFourierSobolev 2 u v) (hz : z ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ⟪B (L u), z⟫_ℝ + ⟪ν • affinePhysicalMetricDiffusion A v, L z⟫_ℝ =
      ⟪L u, P (X z)⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  intro P L
  have hpz : P z = z := (Submodule.starProjection_eq_self_iff).2 hz
  have hDz : D z ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (D z) : Packet) ξ = 0
    filter_upwards [hD z hz, hz] with ξ hDξ hzξ hξ
    rw [hDξ, hzξ hξ, smul_zero]
  have hpDz : P (D z) = D z := (Submodule.starProjection_eq_self_iff).2 hDz
  have hLz : L z ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand _ K hz
  have hLpair : ⟪L u, D z⟫_ℝ = ⟪u, D (L z)⟫_ℝ := by
    have h := (ContinuousLinearMap.adjoint_inner_right L u (D z)).symm
    rw [affineEuclideanLeray_selfAdjoint] at h
    change ⟪L u, D z⟫_ℝ = ⟪u, L (D z)⟫_ℝ at h
    have hcomm : L (D z) = D (L z) :=
      affineBandDiffusion_commutes_leray A ν D hD (ContinuousLinearEquiv.refl ℂ C³) z hz
    rw [hcomm] at h
    exact h
  have hgenerator : ⟪B (L u), z⟫_ℝ = ⟪u, D (L z)⟫_ℝ + ⟪L u, P (X z)⟫_ℝ := by
    calc
      _ = ⟪L u, B.adjoint z⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right B (L u) z).symm
      _ = ⟪L u, D z⟫_ℝ + ⟪L u, P (X z)⟫_ℝ := by
        rw [hB z, hpz, map_add, hpDz, inner_add_right]
      _ = _ := by rw [hLpair]
  have hcancel := affinePhysicalMetricDiffusion_band_pairing A ν D hD u v (L z) hv hLz
  rw [hgenerator, hcancel]
  ring

set_option maxHeartbeats 6000000 in
/-- The diffusion cancellation in the stopped generator's four-term
    decomposition, retaining stretch, drift, and residual contributions. -/
theorem affineStoppedAdjoint_diffusion_cancel
    {K : Set V} (hK : MeasurableSet K) (F : Space ≃L[ℝ] Space) (ν : ℝ)
    (B D S T R : Packet →L[ℝ] Packet)
    (hD : ∀ w ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D w) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (euclideanPressureFrame F) ξ) : ℝ) : ℂ) • (𝓕 w : Packet) ξ)
    (hB : letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
      ∀ v, B.adjoint v = (packetFourierBand K).starProjection
        (D ((packetFourierBand K).starProjection v) + S ((packetFourierBand K).starProjection v) +
          T ((packetFourierBand K).starProjection v) + R ((packetFourierBand K).starProjection v)))
    (u v z : Packet) (hv : RepresentsFourierSobolev 2 u v) (hz : z ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ⟪B (L u), z⟫_ℝ + ⟪ν • affinePhysicalMetricDiffusion (affineEuclideanFrame F) v, L z⟫_ℝ =
      ⟪L u, P (S z + T z + R z)⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  have hB' : ∀ x, B.adjoint x = (packetFourierBand K).starProjection
      (D ((packetFourierBand K).starProjection x) +
        (S + T + R) ((packetFourierBand K).starProjection x)) := by
    intro x
    simpa only [ContinuousLinearMap.add_apply, add_assoc] using hB x
  have h := affineProjectedAdjoint_diffusion_cancel hK (euclideanPressureFrame F) ν B D (S + T + R)
    hD hB' u v z hv hz
  rw [euclideanPressureFrame_eq_affineEuclideanFrame] at h
  simpa only [ContinuousLinearMap.add_apply] using h

end NavierStokes
