import PeriodicDiscreteConvectionExpansion

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxHeartbeats 1400000 in
/-- Fourier evaluation of the grid Parseval expansion converges to the
    actual three component coefficients with the same Leray projection. -/
theorem tendsto_periodicDiscreteReconstructedModes (f : Fin 3 → PeriodicMeanZeroL2) (n : WaveVector) :
    Tendsto (fun S : Finset GridPhase => periodicDiscreteReconstructedModes S f n) atTop
      (𝓝 (lerayMode n (fun i => UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n))) := by
  let F : PeriodicMeanZeroL2 →L[ℂ] ℂ := (periodicModeFunctional n).comp periodicMeanZero.subtypeL
  have hF (g : PeriodicMeanZeroL2) : F g = UnitAddTorus.mFourierCoeff (g : PeriodicSignalL2) n :=
    periodicModeFunctional_apply (g : PeriodicSignalL2) n
  let coeff (i : Fin 3) (z : GridPhase) := periodicDyadicDiscreteGaussianIsometry (f i) z *
    UnitAddTorus.mFourierCoeff (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2) n
  let d (i : Fin 3) := lerayMode n (Pi.single i (1 : ℂ))
  have hCoeff (i : Fin 3) : Tendsto (fun S : Finset GridPhase => ∑ z ∈ S, coeff i z) atTop
      (𝓝 (UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n)) := by
    have h := F.hasSum (hasSum_periodicDyadicDiscreteGaussianAtom (f i))
    have hVal (z : GridPhase) : F (periodicDyadicDiscreteGaussianIsometry (f i) z •
        periodicDyadicDiscreteGaussianAtom z) = coeff i z := by
      rw [map_smul, hF, smul_eq_mul]
    simpa only [hVal, hF] using h
  have hVec : Tendsto (fun S : Finset GridPhase => ∑ i : Fin 3, (∑ z ∈ S, coeff i z) • d i) atTop
      (𝓝 (∑ i : Fin 3, UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n • d i)) :=
    tendsto_finset_sum _ fun i _ => (hCoeff i).smul_const (d i)
  have hSum (S : Finset GridPhase) : periodicDiscreteReconstructedModes S f n =
      ∑ i : Fin 3, (∑ z ∈ S, coeff i z) • d i := by
    unfold periodicDiscreteReconstructedModes
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun z _ => ?_
    change periodicDyadicDiscreteGaussianIsometry (f i) z •
        periodicDiscreteSolenoidalPacketModes z (Pi.single i (1 : ℂ)) n = coeff i z • d i
    rw [periodicDiscreteSolenoidalPacketModes, smul_smul]
  have hMode : (∑ i : Fin 3, UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n • d i) =
      lerayMode n (fun i => UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n) := by
    let v : ComplexVelocity := fun i => UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n
    let L := periodicLerayModeLinear n
    have hBasis : (∑ i : Fin 3, v i • (Pi.single i (1 : ℂ) : ComplexVelocity)) = v := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    change (∑ i : Fin 3, v i • L (Pi.single i (1 : ℂ))) = L v
    conv_rhs => rw [← hBasis, map_sum]
    exact Finset.sum_congr rfl fun i _ => ((periodicLerayModeLinear n).map_smul _ _).symm
  simpa only [hSum, hMode] using hVec

private theorem periodicDiscreteAnalysis_section_eq_zero_of_disjoint_band
    (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) (c : WaveVector → ComplexVelocity)
    (i : Fin 3) (z : GridPhase) (hOff : ∀ n ∈ D, n ∉ periodicDyadicBandModes z.1) :
    periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal D hD₀ c i) z = 0 := by
  rw [periodicDyadicDiscreteGaussianIsometry_apply]
  change ⟪(periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2),
    periodicModeSynthesis D (fun n => lerayMode n (c n) i)⟫_ℂ = 0
  rw [periodicModeSynthesis, inner_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [inner_smul_right, ← inner_conj_symm, ← mFourierCoeff_eq_inner_basis,
    mFourierCoeff_periodicDyadicDiscreteGaussianAtom_eq_zero_of_notMem z (hOff n hn)]
  simp

set_option maxHeartbeats 2100000 in
/-- The signed work of three independently projected Fourier sections is
    the limit of the actual grid-kernel sums on finite packet labels. One
    finite shell cover handles all three sections and their reconstructions. -/
theorem tendsto_periodicDiscreteConvectionAnalysisSum_projectedSection
    (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) (c : Fin 3 → WaveVector → ComplexVelocity) :
    ∃ K : Finset ℤ, (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) ∧
      let f (i : Fin 3) := periodicSolenoidalSectionSignal D hD₀ (c i)
      let v (i : Fin 3) (n : WaveVector) := if n ∈ D then lerayMode n (c i n) else 0
      Tendsto (fun S : Finset GridPhase => periodicDiscreteConvectionAnalysisSum (S.filter (fun z => z.1 ∈ K)) f)
        atTop (𝓝 (periodicConvectionWork D (v 0) (v 1) (v 2))) := by
  classical
  obtain ⟨K, hK⟩ := exists_periodicDyadicScaleCover D
  refine ⟨K, hK, ?_⟩
  intro f v
  let cut (S : Finset GridPhase) := S.filter (fun z => z.1 ∈ K)
  let E := D ∪ K.biUnion periodicDyadicBandModes
  let R (S : Finset GridPhase) (i : Fin 3) := periodicDiscreteReconstructedModes (cut S) (f i)
  have hE (S : Finset GridPhase) (z : GridPhase) (hz : z ∈ cut S) : periodicDyadicBandModes z.1 ⊆ E :=
    fun n hn => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z.1, (Finset.mem_filter.mp hz).2, hn⟩)
  have hCut (S : Finset GridPhase) (i : Fin 3) (n : WaveVector) : R S i n = periodicDiscreteReconstructedModes S (f i) n := by
    unfold R periodicDiscreteReconstructedModes
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hMissing => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    have hOff (k : WaveVector) (hk : k ∈ D) : k ∉ periodicDyadicBandModes z.1 :=
      fun hBand => hMissing (Finset.mem_filter.mpr ⟨hz, hK k hk _ hBand⟩)
    have hz₀ := periodicDiscreteAnalysis_section_eq_zero_of_disjoint_band D hD₀ (c i) j z hOff
    change periodicDyadicDiscreteGaussianIsometry (f i j) z •
      periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n = 0
    rw [show periodicDyadicDiscreteGaussianIsometry (f i j) z = 0 from hz₀, zero_smul]
  have hV (i : Fin 3) (n : WaveVector) :
      lerayMode n (fun j => UnitAddTorus.mFourierCoeff (f i j : PeriodicSignalL2) n) = v i n := by
    have hF : (fun j => UnitAddTorus.mFourierCoeff (f i j : PeriodicSignalL2) n) = v i n := by
      funext j
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis D (fun k => lerayMode k (c i k) j)) n = v i n j
      rw [mFourierCoeff_periodicModeSynthesis]
      by_cases hn : n ∈ D <;> simp [v, hn]
    rw [hF]
    by_cases hn : n ∈ D <;> simp [v, hn]
  have hMode (i : Fin 3) (n : WaveVector) : Tendsto (fun S : Finset GridPhase => R S i n) atTop (𝓝 (v i n)) := by
    simpa only [hCut, hV] using tendsto_periodicDiscreteReconstructedModes (f i) n
  have hFirst (n : WaveVector) (hn : n ∉ E) : v 0 n = 0 := by
    have hnD : n ∉ D := fun h => hn (Finset.mem_union_left _ h)
    simp [v, hnD]
  have hFirstD (n : WaveVector) (hn : n ∉ D) : v 0 n = 0 := by simp [v, hn]
  have hThirdD (n : WaveVector) (hn : n ∉ D) : v 2 n = 0 := by simp [v, hn]
  have hSol (n : WaveVector) : waveDot n (v 2 n) = 0 := by by_cases hn : n ∈ D <;> simp [v, hn]
  let work (a b c : WaveVector → ComplexVelocity) :=
    ∑ q ∈ E, ∑ n ∈ E, (frequencyUnit * waveDot q (a n)) *
      (∑ i : Fin 3, conj (c q i) * b (q - n) i)
  have hWork : Tendsto (fun S : Finset GridPhase => work (R S 0) (R S 1) (R S 2)) atTop
      (𝓝 (work (v 0) (v 1) (v 2))) := by
    unfold work
    refine tendsto_finset_sum _ fun q _ => tendsto_finset_sum _ fun n _ => ?_
    have hCoord (j : Fin 3) (k : WaveVector) (i : Fin 3) :
        Tendsto (fun S : Finset GridPhase => R S j k i) atTop (𝓝 (v j k i)) :=
      (continuous_apply i).continuousAt.tendsto.comp (hMode j k)
    have hDot : Tendsto (fun S : Finset GridPhase => waveDot q (R S 0 n)) atTop (𝓝 (waveDot q (v 0 n))) := by
      unfold waveDot
      exact tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul (hCoord 0 n i)
    exact (tendsto_const_nhds.mul hDot).mul (tendsto_finset_sum _ fun i _ =>
      (Complex.continuous_conj.continuousAt.tendsto.comp (hCoord 2 q i)).mul (hCoord 1 (q - n) i))
  have hPhys : work (v 0) (v 1) (v 2) = periodicConvectionWork D (v 0) (v 1) (v 2) :=
    (inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ hFirst (fun n _ => hSol n)).symm.trans
      (periodicConvectionWork_eq_on_support Finset.subset_union_left _ _ _ hFirstD hThirdD hSol)
  have hKernel (S : Finset GridPhase) : work (R S 0) (R S 1) (R S 2) = periodicDiscreteConvectionAnalysisSum (cut S) f :=
    (inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _
      (fun _ hn => periodicDiscreteReconstructedModes_eq_zero_of_notMem (cut S) E (hE S) _ hn)
      (fun n _ => waveDot_periodicDiscreteReconstructedModes (cut S) _ n)).symm.trans
        (periodicConvectionWork_discrete_reconstruction_eq_analysisSum (cut S) E (hE S) f)
  simpa only [hPhys, hKernel] using hWork

end NavierStokes
