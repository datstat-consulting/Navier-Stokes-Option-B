import PeriodicDiscreteConvectionKernel
import PeriodicConvectionSynthesis

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "GridLabel" => GridPhase × Fin 3

/-- Each ownership-grid Gaussian atom has exactly the Fourier band of its
    physical shell. -/
theorem mFourierCoeff_periodicDyadicDiscreteGaussianAtom_eq_zero_of_notMem
    (z : GridPhase) {n : WaveVector} (hn : n ∉ periodicDyadicBandModes z.1) :
    UnitAddTorus.mFourierCoeff (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2) n = 0 := by
  unfold periodicDyadicDiscreteGaussianAtom
  rw [← periodicModeFunctional_apply, map_smul, periodicModeFunctional_apply,
    periodicBandedPacketAtom, mFourierCoeff_periodicFourierBand, if_neg hn, smul_zero]

theorem periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem
    (z : GridPhase) (e : ComplexVelocity) {n : WaveVector} (hn : n ∉ periodicDyadicBandModes z.1) :
    periodicDiscreteSolenoidalPacketModes z e n = 0 := by
  rw [periodicDiscreteSolenoidalPacketModes,
    mFourierCoeff_periodicDyadicDiscreteGaussianAtom_eq_zero_of_notMem z hn, zero_smul]

private noncomputable def periodicDiscretePacketCoefficient (f : Fin 3 → PeriodicMeanZeroL2)
    (s : GridLabel) : ℂ := periodicDyadicDiscreteGaussianIsometry (f s.2) s.1

private noncomputable def polarizedDiscretePacketModes (s : GridLabel) (n : WaveVector) : ComplexVelocity :=
  periodicDiscreteSolenoidalPacketModes s.1 (Pi.single s.2 (1 : ℂ)) n

/-- Synthesize the selected grid labels of the three physical velocity
    components, with the same Leray projection on their modes. -/
noncomputable def periodicDiscreteReconstructedModes (S : Finset GridPhase)
    (f : Fin 3 → PeriodicMeanZeroL2) (n : WaveVector) : ComplexVelocity :=
  ∑ s ∈ S ×ˢ (Finset.univ : Finset (Fin 3)),
    periodicDiscretePacketCoefficient f s • polarizedDiscretePacketModes s n

/-- The exact signed kernel sum for a finite set of ownership-grid labels. -/
noncomputable def periodicDiscreteConvectionAnalysisSum (S : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) : ℂ :=
  let J := S ×ˢ (Finset.univ : Finset (Fin 3))
  ∑ s ∈ J, ∑ t ∈ J, ∑ u ∈ J,
    (periodicDiscretePacketCoefficient (f 0) s * periodicDiscretePacketCoefficient (f 1) t *
      conj (periodicDiscretePacketCoefficient (f 2) u)) *
      periodicDiscreteConvectionKernel s.1 t.1 u.1
        (Pi.single s.2 (1 : ℂ)) (Pi.single t.2 (1 : ℂ)) (Pi.single u.2 (1 : ℂ))

private noncomputable def periodicConvectionFourierSum (E : Finset WaveVector)
    (a b c : WaveVector → ComplexVelocity) : ℂ :=
  ∑ q ∈ E, ∑ n ∈ E, (frequencyUnit * waveDot q (a n)) *
    (∑ i : Fin 3, (starRingEnd ℂ) (c q i) * b (q - n) i)

private theorem periodicConvectionFourierSum_sum {ι : Type*} (E : Finset WaveVector) (J : Finset ι)
    (a b c : ι → WaveVector → ComplexVelocity) :
    periodicConvectionFourierSum E (∑ s ∈ J, a s) (∑ t ∈ J, b t) (∑ u ∈ J, c u) =
      ∑ s ∈ J, ∑ t ∈ J, ∑ u ∈ J, periodicConvectionFourierSum E (a s) (b t) (c u) := by
  let F₀ (b c : WaveVector → ComplexVelocity) : (WaveVector → ComplexVelocity) →+ ℂ :=
    { toFun := fun a => periodicConvectionFourierSum E a b c
      map_zero' := by simp [periodicConvectionFourierSum]
      map_add' := by
        intro a a'
        simp only [periodicConvectionFourierSum, Pi.add_apply, waveDot_add_value, mul_add, add_mul,
          Finset.sum_add_distrib] }
  let F₁ (a c : WaveVector → ComplexVelocity) : (WaveVector → ComplexVelocity) →+ ℂ :=
    { toFun := fun b => periodicConvectionFourierSum E a b c
      map_zero' := by simp [periodicConvectionFourierSum]
      map_add' := by
        intro b b'
        simp only [periodicConvectionFourierSum, Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  let F₂ (a b : WaveVector → ComplexVelocity) : (WaveVector → ComplexVelocity) →+ ℂ :=
    { toFun := fun c => periodicConvectionFourierSum E a b c
      map_zero' := by simp [periodicConvectionFourierSum]
      map_add' := by
        intro c c'
        simp only [periodicConvectionFourierSum, Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib] }
  let B := ∑ t ∈ J, b t
  let C := ∑ u ∈ J, c u
  have h₀ : periodicConvectionFourierSum E (∑ s ∈ J, a s) B C =
      ∑ s ∈ J, periodicConvectionFourierSum E (a s) B C := map_sum (F₀ B C) a J
  rw [h₀]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h₁ : periodicConvectionFourierSum E (a s) B C =
      ∑ t ∈ J, periodicConvectionFourierSum E (a s) (b t) C := map_sum (F₁ (a s) C) b J
  rw [h₁]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact map_sum (F₂ (a s) (b t)) c J

private theorem periodicConvectionFourierSum_smul (E : Finset WaveVector)
    (x y z : ℂ) (a b c : WaveVector → ComplexVelocity) :
    periodicConvectionFourierSum E (x • a) (y • b) (z • c) =
      (x * y * conj z) * periodicConvectionFourierSum E a b c := by
  simp only [periodicConvectionFourierSum, Pi.smul_apply, waveDot_smul, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem periodicConvectionFourierSum_discrete_packets (E : Finset WaveVector)
    (s t u : GridLabel) (hs : periodicDyadicBandModes s.1.1 ⊆ E) (hu : periodicDyadicBandModes u.1.1 ⊆ E) :
    periodicConvectionFourierSum E (polarizedDiscretePacketModes s) (polarizedDiscretePacketModes t)
      (polarizedDiscretePacketModes u) =
      periodicDiscreteConvectionKernel s.1 t.1 u.1 (Pi.single s.2 1) (Pi.single t.2 1) (Pi.single u.2 1) := by
  let a := polarizedDiscretePacketModes s
  let b := polarizedDiscretePacketModes t
  let v := polarizedDiscretePacketModes u
  let H (q n : WaveVector) := (frequencyUnit * waveDot q (a n)) *
    (∑ i : Fin 3, (starRingEnd ℂ) (v q i) * b (q - n) i)
  have ha (n : WaveVector) (hn : n ∉ periodicDyadicBandModes s.1.1) : a n = 0 :=
    periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem _ _ hn
  have hb (n : WaveVector) (hn : n ∉ periodicDyadicBandModes t.1.1) : b n = 0 :=
    periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem _ _ hn
  have hv (q : WaveVector) (hq : q ∉ periodicDyadicBandModes u.1.1) : v q = 0 :=
    periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem _ _ hq
  change (∑ q ∈ E, ∑ n ∈ E, H q n) = _
  calc
    _ = ∑ q ∈ periodicDyadicBandModes u.1.1, ∑ n ∈ E, H q n :=
      (Finset.sum_subset hu fun q _ hq => Finset.sum_eq_zero fun n _ => by simp [H, hv q hq]).symm
    _ = ∑ q ∈ periodicDyadicBandModes u.1.1, ∑ n ∈ periodicDyadicBandModes s.1.1, H q n := by
      exact Finset.sum_congr rfl fun q _ => (Finset.sum_subset hs fun n _ hn => by simp [H, ha n hn]).symm
    _ = ∑ q ∈ periodicDyadicBandModes u.1.1, ∑ n ∈ (periodicDyadicBandModes s.1.1).filter
        (fun n => q - n ∈ periodicDyadicBandModes t.1.1), H q n := by
      refine Finset.sum_congr rfl fun q _ => (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_).symm
      have hb' : q - n ∉ periodicDyadicBandModes t.1.1 := fun h => hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
      simp [H, hb _ hb']
    _ = _ := rfl

theorem periodicDiscreteReconstructedModes_eq_zero_of_notMem (S : Finset GridPhase) (E : Finset WaveVector)
    (hE : ∀ z ∈ S, periodicDyadicBandModes z.1 ⊆ E) (f : Fin 3 → PeriodicMeanZeroL2)
    {n : WaveVector} (hn : n ∉ E) : periodicDiscreteReconstructedModes S f n = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  have hOff : n ∉ periodicDyadicBandModes s.1.1 := fun hm => hn (hE _ (Finset.mem_product.mp hs).1 hm)
  rw [polarizedDiscretePacketModes, periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem _ _ hOff, smul_zero]

theorem waveDot_periodicDiscreteReconstructedModes (S : Finset GridPhase)
    (f : Fin 3 → PeriodicMeanZeroL2) (n : WaveVector) :
    waveDot n (periodicDiscreteReconstructedModes S f n) = 0 := by
  unfold periodicDiscreteReconstructedModes
  let L : ComplexVelocity →+ ℂ :=
    { toFun := waveDot n
      map_zero' := waveDot_zero_value n
      map_add' := waveDot_add_value n }
  change L (∑ s ∈ S ×ˢ (Finset.univ : Finset (Fin 3)),
    periodicDiscretePacketCoefficient f s • polarizedDiscretePacketModes s n) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  change waveDot n (periodicDiscretePacketCoefficient f s • polarizedDiscretePacketModes s n) = 0
  simp only [waveDot_smul, polarizedDiscretePacketModes, periodicDiscreteSolenoidalPacketModes, waveDot_lerayMode, mul_zero]

set_option maxHeartbeats 1700000 in
/-- On a Fourier section containing the sampled bands, the convection work
    of the three finite reconstructions is their exact signed kernel sum. -/
theorem periodicConvectionWork_discrete_reconstruction_eq_analysisSum
    (S : Finset GridPhase) (E : Finset WaveVector) (hE : ∀ z ∈ S, periodicDyadicBandModes z.1 ⊆ E)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    periodicConvectionWork E (periodicDiscreteReconstructedModes S (f 0))
      (periodicDiscreteReconstructedModes S (f 1)) (periodicDiscreteReconstructedModes S (f 2)) =
      periodicDiscreteConvectionAnalysisSum S f := by
  let J := S ×ˢ (Finset.univ : Finset (Fin 3))
  let R (i : Fin 3) := periodicDiscreteReconstructedModes S (f i)
  let A (i : Fin 3) (s : GridLabel) : WaveVector → ComplexVelocity :=
    periodicDiscretePacketCoefficient (f i) s • polarizedDiscretePacketModes s
  have hR (i : Fin 3) : R i = ∑ s ∈ J, A i s := by
    funext n
    simp only [R, periodicDiscreteReconstructedModes, J, A, Finset.sum_apply, Pi.smul_apply]
  calc
    _ = periodicConvectionFourierSum E (R 0) (R 1) (R 2) :=
      inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _
        (fun n hn => periodicDiscreteReconstructedModes_eq_zero_of_notMem S E hE _ hn)
        (fun n _ => waveDot_periodicDiscreteReconstructedModes S _ n)
    _ = ∑ s ∈ J, ∑ t ∈ J, ∑ u ∈ J, periodicConvectionFourierSum E (A 0 s) (A 1 t) (A 2 u) := by
      rw [hR 0, hR 1, hR 2, periodicConvectionFourierSum_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u hu => ?_
      dsimp only [A]
      rw [periodicConvectionFourierSum_smul, periodicConvectionFourierSum_discrete_packets E s t u
        (hE _ (Finset.mem_product.mp hs).1) (hE _ (Finset.mem_product.mp hu).1)]

/-- The exact finite-section kernel with a fixed Fourier multiplier in each
    slot. The multipliers act on the modes of the sampled atom. -/
noncomputable def periodicDiscreteWeightedConvectionKernel (E : Finset WaveVector)
    (p : Fin 3 → WaveVector → ℂ) (s t u : GridLabel) : ℂ :=
  periodicConvectionFourierSum E
    (fun n => p 0 n • polarizedDiscretePacketModes s n)
    (fun n => p 1 n • polarizedDiscretePacketModes t n)
    (fun n => p 2 n • polarizedDiscretePacketModes u n)

/-- Fourier multipliers preserve the exact three-shell gap cancellation of
    the sampled convection kernel. -/
theorem periodicDiscreteWeightedConvectionKernel_eq_zero_of_scale_gap (E : Finset WaveVector)
    (p : Fin 3 → WaveVector → ℂ) (s t u : GridLabel)
    (hgap : max t.1.1 u.1.1 + 3 ≤ s.1.1 ∨ max s.1.1 u.1.1 + 3 ≤ t.1.1 ∨
      max s.1.1 t.1.1 + 3 ≤ u.1.1) : periodicDiscreteWeightedConvectionKernel E p s t u = 0 := by
  unfold periodicDiscreteWeightedConvectionKernel periodicConvectionFourierSum
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => ?_
  by_cases hq : q ∈ periodicDyadicBandModes u.1.1
  · by_cases hn : n ∈ periodicDyadicBandModes s.1.1
    · have ht : q - n ∉ periodicDyadicBandModes t.1.1 := by
        intro ht
        have hpair := mem_periodicConvectionPairs.mpr ⟨hq, hn, ht⟩
        rw [periodicConvectionPairs_dyadic_eq_empty_of_scale_gap hgap] at hpair
        exact Finset.notMem_empty _ hpair
      simp [polarizedDiscretePacketModes, periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem _ _ ht]
    · simp [polarizedDiscretePacketModes, periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem _ _ hn]
  · simp [polarizedDiscretePacketModes, periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem _ _ hq]

/-- The signed work of the weighted reconstructed inputs uses the same
    analysis coefficients and weights the sampled kernels in Fourier space. -/
theorem periodicConvectionWork_weighted_discrete_reconstruction_eq_analysisSum
    (S : Finset GridPhase) (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ)
    (hSupport : ∀ n ∉ E, p 0 n = 0) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    let J := S ×ˢ (Finset.univ : Finset (Fin 3))
    let R (i : Fin 3) (n : WaveVector) := p i n • periodicDiscreteReconstructedModes S (f i) n
    periodicConvectionWork E (R 0) (R 1) (R 2) =
      ∑ s ∈ J, ∑ t ∈ J, ∑ u ∈ J,
        (periodicDyadicDiscreteGaussianIsometry (f 0 s.2) s.1 *
          periodicDyadicDiscreteGaussianIsometry (f 1 t.2) t.1 *
          conj (periodicDyadicDiscreteGaussianIsometry (f 2 u.2) u.1)) *
          periodicDiscreteWeightedConvectionKernel E p s t u := by
  intro J R
  let A (i : Fin 3) (s : GridLabel) := fun n =>
    periodicDiscretePacketCoefficient (f i) s • (p i n • polarizedDiscretePacketModes s n)
  have hR (i : Fin 3) : R i = ∑ s ∈ J, A i s := by
    funext n
    simp only [R, periodicDiscreteReconstructedModes, Finset.sum_apply, Finset.smul_sum, A, J]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul, smul_smul, mul_comm]
  have h₀ (n : WaveVector) (hn : n ∉ E) : R 0 n = 0 := by
    change p 0 n • periodicDiscreteReconstructedModes S (f 0) n = 0
    rw [hSupport n hn, zero_smul]
  have h₂ (n : WaveVector) : waveDot n (R 2 n) = 0 := by
    change waveDot n (p 2 n • periodicDiscreteReconstructedModes S (f 2) n) = 0
    rw [waveDot_smul, waveDot_periodicDiscreteReconstructedModes, mul_zero]
  calc
    _ = periodicConvectionFourierSum E (R 0) (R 1) (R 2) :=
      inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ h₀ (fun n _ => h₂ n)
    _ = ∑ s ∈ J, ∑ t ∈ J, ∑ u ∈ J, periodicConvectionFourierSum E (A 0 s) (A 1 t) (A 2 u) := by
      rw [hR 0, hR 1, hR 2, periodicConvectionFourierSum_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
      change periodicConvectionFourierSum E (periodicDiscretePacketCoefficient (f 0) s • _)
        (periodicDiscretePacketCoefficient (f 1) t • _) (periodicDiscretePacketCoefficient (f 2) u • _) = _
      rw [periodicConvectionFourierSum_smul]
      rfl

end NavierStokes
