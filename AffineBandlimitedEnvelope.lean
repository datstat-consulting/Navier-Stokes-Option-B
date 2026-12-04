import AffineFixedMatrixEnvelope
import AffineAnnularSolenoidalDensity

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : FiniteDimensional ℝ MatrixMap := FiniteDimensional.trans ℝ ℂ MatrixMap

/-- The real subspace of vector packets whose Fourier transform vanishes
    almost everywhere outside the specified band. -/
def packetFourierBand (K : Set V) : Submodule ℝ Packet where
  carrier := {u | ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 u : Packet) ξ = 0}
  zero_mem' := by
    let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.restrictScalars ℝ
    change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (T (0 : Packet)) ξ = 0
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (μ := (volume : Measure V)) (p := 2) (E := C³)] with ξ hξ _
    exact hξ
  add_mem' := by
    intro u v hu hv
    let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.restrictScalars ℝ
    change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (T (u + v)) ξ = 0
    rw [map_add]
    filter_upwards [hu, hv, Lp.coeFn_add (T u) (T v)] with ξ h₁ h₂ h₃ hξ
    rw [h₃]
    change (𝓕 u : Packet) ξ + (𝓕 v : Packet) ξ = 0
    rw [h₁ hξ, h₂ hξ, add_zero]
  smul_mem' := by
    intro r u hu
    let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.restrictScalars ℝ
    change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (T (r • u)) ξ = 0
    rw [map_smul]
    filter_upwards [hu, Lp.coeFn_smul r (T u)] with ξ h₁ h₂ hξ
    rw [h₂]
    change (r • ((𝓕 u : Packet) ξ) : C³) = (0 : C³)
    rw [h₁ hξ]
    exact smul_zero r

/-- Constant matrix actions do not enlarge the Fourier support. -/
theorem packetFourierBand_compLpL (K : Set V) (M : MatrixMap) {u : Packet}
    (hu : u ∈ packetFourierBand K) : M.compLpL 2 volume u ∈ packetFourierBand K := by
  change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 (M.compLpL 2 volume u) : Packet) ξ = 0
  rw [fourier_compLpL]
  filter_upwards [hu, M.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) (𝓕 u)] with ξ h₁ h₂ hξ
  rw [h₂, h₁ hξ, map_zero]

/-- An invariant subspace can be imposed on the finite-dimensional
    envelope of a finite packet span. -/
theorem exists_finiteDimensional_operator_envelope_in_submodule
    {L H : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup H] [Module ℝ H]
    (B : L →ₗ[ℝ] H →ₗ[ℝ] H) (centers : Finset H) (S : Submodule ℝ H)
    (hcenters : ∀ z ∈ centers, z ∈ S) (hB : ∀ M z, z ∈ S → B M z ∈ S) :
    ∃ W : Submodule ℝ H, FiniteDimensional ℝ W ∧ W ≤ S ∧
      ∀ M z, z ∈ Submodule.span ℝ (↑centers : Set H) → B M z ∈ W := by
  classical
  let b := Module.finBasis ℝ L
  let generators : Finset H := (Finset.univ ×ˢ centers).image fun q => B (b q.1) q.2
  let W : Submodule ℝ H := Submodule.span ℝ (↑generators : Set H)
  letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ generators.finite_toSet
  have hWS : W ≤ S := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨⟨i, x⟩, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact hB (b i) x (hcenters x (Finset.mem_product.mp hx).2)
  refine ⟨W, inferInstance, hWS, ?_⟩
  intro M z hz
  have hcenter : (↑centers : Set H) ⊆ W.comap (B M) := by
    intro x hx
    change B M x ∈ W
    have hsum : B M x = ∑ i, (b.repr M i) • B (b i) x := by
      conv_lhs => rw [← b.sum_repr M]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [hsum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    apply Finset.mem_coe.mpr
    apply Finset.mem_image.mpr
    exact ⟨(i, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp hx⟩, rfl⟩
  exact (Submodule.span_le.mpr hcenter) hz

/-- All frame lowerings of a finite band-limited packet space lie in one
    fixed finite-dimensional space in the same band. -/
theorem exists_bandlimited_lowering_envelope (K : Set V) (centers : Finset Packet)
    (hcenters : ∀ z ∈ centers, z ∈ packetFourierBand K) :
    ∃ W : Submodule ℝ Packet, FiniteDimensional ℝ W ∧ W ≤ packetFourierBand K ∧
      ∀ (D : C³ ≃L[ℂ] C³) z, z ∈ Submodule.span ℝ (↑centers : Set Packet) →
        affineLoweredPacket D z ∈ W := by
  obtain ⟨W, hW, hband, hcover⟩ :=
    exists_finiteDimensional_operator_envelope_in_submodule affinePointwiseOperatorFamily centers
      (packetFourierBand K) hcenters (fun M z hz => packetFourierBand_compLpL K M hz)
  refine ⟨W, hW, hband, ?_⟩
  intro D z hz
  exact hcover (D.symm.toContinuousLinearMap.comp D.symm.toContinuousLinearMap.adjoint) z hz

end NavierStokes
