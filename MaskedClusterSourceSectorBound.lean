import FullConvectionSourceLinearity

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- The transposed fixed-output detector is linear before ownership masks
    or frequency-pair selections are expanded. -/
noncomputable def physicalConvectionDetectorLinear
    (J : Finset PeriodicSourceIndex) (E : Finset WaveVector) :
    (WaveVector → ComplexVelocity) →ₗ[ℂ] PhysicalPeriodicSource where
  toFun := physicalConvectionDetectorTest J E
  map_add' := physicalConvectionDetectorTest_add J E
  map_smul' := physicalConvectionDetectorTest_smul J E

/-- Applying the source transposition to a masked output cluster is the
    exact owned cluster of the transposed sector tests. -/
theorem physicalConvectionDetectorTest_maskedCluster
    {ι ρ : Type*} [DecidableEq ι]
    (J : Finset PeriodicSourceIndex) (E : Finset WaveVector)
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity) (t : ℝ) :
    physicalConvectionDetectorTest J E (fun k => maskedOutputCluster primary sectors intervals coeff G t k) =
      ownedSectorCluster primary sectors intervals coeff
        (fun i j t => physicalConvectionDetectorTest J E (G i j t)) t := by
  classical
  let L := physicalConvectionDetectorLinear J E
  have hcluster : (fun k => maskedOutputCluster primary sectors intervals coeff G t k) =
      ∑ i ∈ primary.filter (fun i => t ∈ intervals i),
        coeff i • ∑ j ∈ sectors, G i j t := by
    funext k
    simp only [maskedOutputCluster, Finset.sum_apply, Pi.smul_apply]
  change L _ = _
  rw [hcluster, map_sum]
  unfold ownedSectorCluster
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, map_sum]
  rfl

/-- Under the paper's pointwise sector bound, the complete source test
    inherits the overlap bound with no factor counting primary tests. -/
theorem norm_physicalConvectionDetectorTest_maskedCluster_le
    {ι ρ : Type*} [DecidableEq ι]
    (J : Finset PeriodicSourceIndex) (E : Finset WaveVector)
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity)
    (t C : ℝ) (M : ℕ) (hC : 0 ≤ C)
    (hcoeff : ∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1)
    (hoverlap : (primary.filter (fun i => t ∈ intervals i)).card ≤ M)
    (hsector : ∀ i ∈ primary, t ∈ intervals i → ∀ j ∈ sectors,
      ‖physicalConvectionDetectorTest J E (G i j t)‖ ≤ C) :
    ‖physicalConvectionDetectorTest J E (fun k => maskedOutputCluster primary sectors intervals coeff G t k)‖ ≤
      (sectors.card : ℝ) * C * Real.sqrt M := by
  rw [physicalConvectionDetectorTest_maskedCluster]
  exact norm_ownedSectorCluster_le primary sectors intervals coeff
    (fun i j t => physicalConvectionDetectorTest J E (G i j t)) t C M hC hcoeff hoverlap hsector

end NavierStokes
