import AffineBandlimitedHilbert
import AffineFixedMatrixEnvelope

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

private noncomputable def matrixBasis := Module.finBasis ℝ MatrixMap

/-- Enlarge each finite annular section by all constant matrix actions.
    A finite matrix basis makes the enlargement finite-dimensional. -/
noncomputable def affineMatrixSection (f : ℕ → Packet) (n : ℕ) : Submodule ℝ Packet :=
  Submodule.span ℝ (Set.range fun q : Fin (Module.finrank ℝ MatrixMap) × Fin n =>
    affinePointwiseOperatorFamily (matrixBasis q.1) (f q.2))

noncomputable instance affineMatrixSection_finiteDimensional (f : ℕ → Packet) (n : ℕ) :
    FiniteDimensional ℝ (affineMatrixSection f n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem affinePointwiseOperatorFamily_comp (M N : MatrixMap) (u : Packet) :
    affinePointwiseOperatorFamily M (affinePointwiseOperatorFamily N u) =
      affinePointwiseOperatorFamily (M.comp N) u := by
  apply Lp.ext
  filter_upwards [M.coeFn_compLpL (p := 2) (μ := (volume : Measure V))
      (N.compLpL 2 volume u), N.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) u,
      (M.comp N).coeFn_compLpL (p := 2) (μ := (volume : Measure V)) u] with x hM hN hMN
  change (M.compLpL 2 volume (N.compLpL 2 volume u)) x = (M.comp N).compLpL 2 volume u x
  rw [hM, hN, hMN]
  rfl

theorem affinePointwiseOperatorFamily_id (u : Packet) :
    affinePointwiseOperatorFamily (ContinuousLinearMap.id ℂ C³) u = u := by
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.id ℂ C³).coeFn_compLpL
    (p := 2) (μ := (volume : Measure V)) u] with x hx
  exact hx

/-- Every constant matrix applied to a registered packet is in the section. -/
theorem affinePointwiseOperatorFamily_mem_section (f : ℕ → Packet) (n : ℕ)
    (M : MatrixMap) (i : Fin n) : affinePointwiseOperatorFamily M (f i) ∈ affineMatrixSection f n := by
  have hsum : affinePointwiseOperatorFamily M (f i) =
      ∑ j, (matrixBasis.repr M j) • affinePointwiseOperatorFamily (matrixBasis j) (f i) := by
    conv_lhs => rw [← matrixBasis.sum_repr M]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hsum]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨(j, i), rfl⟩

theorem mem_affineMatrixSection (f : ℕ → Packet) {i n : ℕ} (hi : i < n) :
    f i ∈ affineMatrixSection f n := by
  have h := affinePointwiseOperatorFamily_mem_section f n (ContinuousLinearMap.id ℂ C³) ⟨i, hi⟩
  simpa only [affinePointwiseOperatorFamily_id] using h

/-- The enlarged sections remain in any prescribed Fourier band. -/
theorem affineMatrixSection_le_band {K : Set V} (f : ℕ → Packet)
    (hf : ∀ i, f i ∈ packetFourierBand K) (n : ℕ) :
    affineMatrixSection f n ≤ packetFourierBand K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, i⟩, rfl⟩
  exact packetFourierBand_compLpL K (matrixBasis j) (hf i)

/-- The section is invariant under every constant matrix, including all
    frame, inverse-frame, and adjoint-frame matrices. -/
theorem affineMatrixSection_invariant (f : ℕ → Packet) (n : ℕ) (M : MatrixMap)
    {u : Packet} (hu : u ∈ affineMatrixSection f n) :
    affinePointwiseOperatorFamily M u ∈ affineMatrixSection f n := by
  have hgen : (Set.range fun q : Fin (Module.finrank ℝ MatrixMap) × Fin n =>
      affinePointwiseOperatorFamily (matrixBasis q.1) (f q.2)) ⊆
        (affineMatrixSection f n).comap (affinePointwiseOperatorFamily M) := by
    rintro _ ⟨⟨j, i⟩, rfl⟩
    change affinePointwiseOperatorFamily M (affinePointwiseOperatorFamily (matrixBasis j) (f i)) ∈
      affineMatrixSection f n
    rw [affinePointwiseOperatorFamily_comp]
    exact affinePointwiseOperatorFamily_mem_section f n (M.comp (matrixBasis j)) i
  exact (Submodule.span_le.mpr hgen) hu

end NavierStokes
