import AffineMatrixBandCommutation

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- A compact annulus has strongly convergent finite sections whose
    projections commute with every spatially constant metric matrix. -/
theorem exists_metricCompatible_annularGalerkinSections {K : Set V} (hK : IsCompact K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet),
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧ (∀ n, Vn n ≤ packetFourierBand K) ∧
      (∀ n x, x ∈ Vn n → ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (x : V → C³)) ∧
      (∀ n, ‖Q n‖ ≤ 3) ∧ (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧
      (∀ n, (Q n).adjoint = Q n) ∧ (∀ n x, Q n (Q n x) = Q n x) ∧
      (∀ n x, x ∈ packetFourierBand K → Q n x ∈ Vn n) ∧
      (∀ n (M : MatrixMap) x, Q n (M.compLpL 2 volume x) = M.compLpL 2 volume (Q n x)) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology Packet := Lp.SecondCountableTopology
  let W := packetFourierBand K
  letI : CompleteSpace W := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq W
  let f (n : ℕ) : Packet := u n
  have hf (i : ℕ) : f i ∈ W := (u i).property
  have hdense (y : Packet) (hy : y ∈ W) (ε : ℝ) (hε : 0 < ε) :
      ∃ i, ‖y - f i‖ < ε := by
    obtain ⟨v, hv, hvdist⟩ := (Metric.mem_closure_iff.mp (hu ⟨y, hy⟩)) ε hε
    obtain ⟨i, rfl⟩ := hv
    refine ⟨i, ?_⟩
    simpa only [Subtype.dist_eq, dist_eq_norm, f] using hvdist
  have hle (n : ℕ) : affineMatrixSection f n ≤ W := affineMatrixSection_le_band f hf n
  refine ⟨affineMatrixBandProjection W f, affineMatrixSection f, ?_, hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    infer_instance
  · intro n x hx
    exact packetFourierBand_compact_exists_smoothRepresentative hK (hle n hx)
  · exact affineMatrixBandProjection_norm_le W f
  · exact tendsto_affineMatrixBandProjection f hle hdense
  · exact affineMatrixBandProjection_adjoint W f
  · exact affineMatrixBandProjection_idempotent f hle
  · intro n x hx
    rw [affineMatrixBandProjection_on_band f n hx]
    exact (affineMatrixSection f n).starProjection_apply_mem x
  · intro n M x
    exact affineMatrixBandProjection_commutes hK.isClosed.measurableSet f n M x

end NavierStokes
