import AffineMetricPacketTransport

/-!
# A fixed envelope for framewise packet maps

Constant matrix actions on one finite packet space lie in another finite
space chosen independently of the matrix. This keeps the frame-dependent
lowered approximations in one fixed detector envelope.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

set_option synthInstance.maxHeartbeats 400000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : FiniteDimensional ℝ MatrixMap := FiniteDimensional.trans ℝ ℂ MatrixMap

/-- The pointwise lift is real-linear in the finite-dimensional matrix. -/
noncomputable def affinePointwiseOperatorFamily : MatrixMap →ₗ[ℝ] Packet →ₗ[ℝ] Packet where
  toFun M := ((M.compLpL 2 volume).restrictScalars ℝ).toLinearMap
  map_add' := by
    intro M N
    apply LinearMap.ext
    intro u
    change ((M + N).compLpL 2 volume) u = (M.compLpL 2 volume) u + (N.compLpL 2 volume) u
    rw [ContinuousLinearMap.add_compLpL]
    rfl
  map_smul' := by
    intro a M
    apply LinearMap.ext
    intro u
    change ((a • M).compLpL 2 volume) u = a • (M.compLpL 2 volume) u
    apply Lp.ext
    filter_upwards [(a • M).coeFn_compLpL (p := 2) (μ := (volume : Measure V)) u,
      M.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) u,
      Lp.coeFn_smul a ((M.compLpL 2 volume) u)] with x h₁ h₂ h₃
    rw [h₁, h₃]
    change a • M (u x) = a • (M.compLpL 2 volume u) x
    rw [h₂]

/-- The images of a finite packet span under a finite-dimensional linear
    operator family lie in one fixed finite-dimensional span. -/
theorem exists_finiteDimensional_operator_envelope
    {L H : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup H] [Module ℝ H]
    (B : L →ₗ[ℝ] H →ₗ[ℝ] H) (centers : Finset H) :
    ∃ W : Submodule ℝ H, FiniteDimensional ℝ W ∧
      ∀ M z, z ∈ Submodule.span ℝ (↑centers : Set H) → B M z ∈ W := by
  classical
  let b := Module.finBasis ℝ L
  let generators : Finset H := (Finset.univ ×ˢ centers).image fun q => B (b q.1) q.2
  let W : Submodule ℝ H := Submodule.span ℝ (↑generators : Set H)
  letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ generators.finite_toSet
  refine ⟨W, inferInstance, ?_⟩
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

/-- All metric lowerings of a fixed finite packet span belong to one
    finite-dimensional real packet space chosen before the frame. -/
theorem exists_fixedFiniteDimensional_lowering_envelope (centers : Finset Packet) :
    ∃ W : Submodule ℝ Packet, FiniteDimensional ℝ W ∧
      ∀ (D : C³ ≃L[ℂ] C³) z, z ∈ Submodule.span ℝ (↑centers : Set Packet) →
        affineLoweredPacket D z ∈ W := by
  obtain ⟨W, hW, hcover⟩ := exists_finiteDimensional_operator_envelope affinePointwiseOperatorFamily centers
  refine ⟨W, hW, ?_⟩
  intro D z hz
  exact hcover (D.symm.toContinuousLinearMap.comp D.symm.toContinuousLinearMap.adjoint) z hz

end NavierStokes
