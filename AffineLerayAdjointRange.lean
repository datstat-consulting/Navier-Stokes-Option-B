import AffineSolenoidalGalerkinSections

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- Affine Leray projection does not enlarge Fourier support. -/
theorem affinePhysicalLeray_mem_packetFourierBand (D : C³ ≃L[ℂ] C³)
    (K : Set V) {u : Packet} (hu : u ∈ packetFourierBand K) :
    affinePhysicalLeray D u ∈ packetFourierBand K := by
  change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (affinePhysicalLeray D u) : Packet) ξ = 0
  rw [fourier_affinePhysicalLeray]
  filter_upwards [coeFn_affineBesselLerayCoordinate D (𝓕 u), hu] with ξ hP hzero hξ
  rw [hP, hzero hξ, map_zero]

/-- The pressure correction in every affine frame is a scalar multiple of
    the same Fourier covector. Consequently an ordinary solenoidal packet
    lies in the fixed-point space of every affine Leray adjoint. -/
theorem affinePhysicalLeray_adjoint_eq_self_of_euclidean
    (D : C³ ≃L[ℂ] C³) (w : Packet)
    (hw : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) w = w) :
    (affinePhysicalLeray D).adjoint w = w := by
  let E := ContinuousLinearEquiv.refl ℂ C³
  let F := Lp.fourierTransformₗᵢ V C³
  let q : Packet := 𝓕 w
  have hF : affineBesselLerayCoordinate E q = q := by
    have h := congrArg (fun z : Packet => (𝓕 z : Packet)) hw
    change (𝓕 (affinePhysicalLeray E w) : Packet) = 𝓕 w at h
    rw [fourier_affinePhysicalLeray] at h
    exact h
  have horth : ∀ᵐ ξ ∂vol, ⟪affineFrequencyCovector ξ, q ξ⟫_ℂ = 0 := by
    have h := coeFn_affineBesselLerayCoordinate E q
    rw [hF] at h
    filter_upwards [h] with ξ hξ
    have hs := affineBesselLeraySymbol_solenoidal E ξ (q ξ)
    simp only [E, ContinuousLinearEquiv.refl_apply] at hs
    rw [← hξ] at hs
    exact hs
  have hpair (v : Packet) : ⟪affinePhysicalLeray D v, w⟫_ℂ = ⟪v, w⟫_ℂ := by
    rw [← F.inner_map_map (affinePhysicalLeray D v) w, ← F.inner_map_map v w]
    change ⟪(𝓕 (affinePhysicalLeray D v) : Packet), q⟫_ℂ = ⟪(𝓕 v : Packet), q⟫_ℂ
    rw [fourier_affinePhysicalLeray, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_affineBesselLerayCoordinate D (𝓕 v), horth] with ξ hP hξ
    rw [hP, affineBesselLeraySymbol_apply, inner_sub_left, inner_smul_left, hξ, mul_zero, sub_zero]
  apply ext_inner_left ℝ
  intro v
  calc
    ⟪v, (affinePhysicalLeray D).adjoint w⟫_ℝ = ⟪affinePhysicalLeray D v, w⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right (affinePhysicalLeray D) v w
    _ = ⟪v, w⟫_ℝ := congrArg Complex.re (hpair v)

end NavierStokes
