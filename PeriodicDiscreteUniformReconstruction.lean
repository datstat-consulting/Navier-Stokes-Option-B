import PeriodicDiscreteConvectionExpansion

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- A finite Fourier section as a mean-zero signal. -/
noncomputable def periodicDiscreteFiniteSectionSignal (D : Finset WaveVector)
    (hD₀ : (0 : WaveVector) ∉ D) (c : WaveVector → ℂ) : PeriodicMeanZeroL2 :=
  ⟨periodicModeSynthesis D c, (mem_periodicMeanZero _).mpr (by
    rw [mFourierCoeff_periodicModeSynthesis, if_neg hD₀])⟩

/-- Synthesis from the analyzed coefficients of a finite list of grid labels. -/
noncomputable def periodicDiscretePartialSynthesis (S : Finset GridPhase) :
    PeriodicMeanZeroL2 →ₗ[ℂ] PeriodicMeanZeroL2 where
  toFun f := ∑ z ∈ S, periodicDyadicDiscreteGaussianIsometry f z • periodicDyadicDiscreteGaussianAtom z
  map_add' := by
    intro f g
    simp only [map_add, lp.coeFn_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a f
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem periodicDiscretePartialSynthesis_filter_eq_on_fourierSection
    (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) (K : Finset ℤ)
    (hK : ∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K)
    (S : Finset GridPhase) (c : WaveVector → ℂ) :
    periodicDiscretePartialSynthesis (S.filter (fun z => z.1 ∈ K)) (periodicDiscreteFiniteSectionSignal D hD₀ c) =
      periodicDiscretePartialSynthesis S (periodicDiscreteFiniteSectionSignal D hD₀ c) := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hMissing => ?_
  have hOff (n : WaveVector) (hn : n ∈ D) : n ∉ periodicDyadicBandModes z.1 :=
    fun hBand => hMissing (Finset.mem_filter.mpr ⟨hz, hK n hn _ hBand⟩)
  have hAnalysis : periodicDyadicDiscreteGaussianIsometry (periodicDiscreteFiniteSectionSignal D hD₀ c) z = 0 := by
    rw [periodicDyadicDiscreteGaussianIsometry_apply]
    change ⟪(periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2), periodicModeSynthesis D c⟫_ℂ = 0
    rw [periodicModeSynthesis, inner_sum]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [inner_smul_right, ← inner_conj_symm, ← mFourierCoeff_eq_inner_basis,
      mFourierCoeff_periodicDyadicDiscreteGaussianAtom_eq_zero_of_notMem z (hOff n hn)]
    simp
  rw [hAnalysis, zero_smul]

/-- The Fourier modes reconstructed from the sampled vector labels are
    the component syntheses followed by the physical Leray projection. -/
theorem periodicDiscreteReconstructedModes_eq_partialSynthesis
    (S : Finset GridPhase) (f : Fin 3 → PeriodicMeanZeroL2) (n : WaveVector) :
    periodicDiscreteReconstructedModes S f n = lerayMode n (fun i =>
      UnitAddTorus.mFourierCoeff (periodicDiscretePartialSynthesis S (f i) : PeriodicSignalL2) n) := by
  classical
  let F : PeriodicMeanZeroL2 →L[ℂ] ℂ := (periodicModeFunctional n).comp periodicMeanZero.subtypeL
  let v (i : Fin 3) := F (periodicDiscretePartialSynthesis S (f i))
  let L := periodicLerayModeLinear n
  have hBasis : (∑ i : Fin 3, v i • (Pi.single i (1 : ℂ) : ComplexVelocity)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  change periodicDiscreteReconstructedModes S f n = L v
  rw [← hBasis, map_sum]
  unfold periodicDiscreteReconstructedModes
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  have hVal : v i = ∑ z ∈ S, periodicDyadicDiscreteGaussianIsometry (f i) z *
      UnitAddTorus.mFourierCoeff (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2) n := by
    change F (∑ z ∈ S, periodicDyadicDiscreteGaussianIsometry (f i) z • periodicDyadicDiscreteGaussianAtom z) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul]
    rfl
  rw [hVal, Finset.sum_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  change periodicDyadicDiscreteGaussianIsometry (f i) z •
    (UnitAddTorus.mFourierCoeff (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2) n •
      L (Pi.single i 1)) = _
  rw [smul_smul]

/-- A uniform scalar synthesis error bounds the vector Fourier error at
    every mode after Leray projection. -/
theorem norm_periodicDiscreteReconstructedModes_sub_le (S : Finset GridPhase)
    (f : Fin 3 → PeriodicMeanZeroL2) (n : WaveVector) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, ‖periodicDiscretePartialSynthesis S (f i) - f i‖ ≤ ε) :
    ‖periodicDiscreteReconstructedModes S f n -
      lerayMode n (fun i => UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n)‖ ≤ 4 * ε := by
  rw [periodicDiscreteReconstructedModes_eq_partialSynthesis]
  let F : PeriodicMeanZeroL2 →L[ℂ] ℂ := (periodicModeFunctional n).comp periodicMeanZero.subtypeL
  let e (i : Fin 3) := F (periodicDiscretePartialSynthesis S (f i) - f i)
  have hMode : (fun i => UnitAddTorus.mFourierCoeff
      (periodicDiscretePartialSynthesis S (f i) : PeriodicSignalL2) n) -
      (fun i => UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n) = e := by
    funext i
    change F (periodicDiscretePartialSynthesis S (f i)) - F (f i) = _
    exact (map_sub F _ _).symm
  change ‖periodicLerayModeLinear n _ - periodicLerayModeLinear n _‖ ≤ _
  rw [← map_sub, hMode]
  apply (norm_lerayMode_le n e).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro i
  have hF (g : PeriodicMeanZeroL2) : ‖F g‖ ≤ ‖g‖ := by
    change ‖UnitAddTorus.mFourierCoeff (g : PeriodicSignalL2) n‖ ≤ _
    rw [mFourierCoeff_eq_inner_basis]
    calc
      _ ≤ ‖UnitAddTorus.mFourierBasis n‖ * ‖(g : PeriodicSignalL2)‖ := norm_inner_le_norm _ _
      _ = _ := by rw [UnitAddTorus.mFourierBasis.orthonormal.norm_eq_one n, one_mul]; rfl
  exact (hF _).trans (h i)

set_option maxHeartbeats 1600000 in
/-- One finite list of ownership-grid labels works uniformly on the entire
    finite Fourier section. Every larger list has the same relative error
    bound, using only the shells meeting the section. -/
theorem exists_periodicDiscretePartialSynthesis_uniform_on_fourierSection
    (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Finset ℤ) (S₀ : Finset GridPhase),
      (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) ∧
      (∀ z ∈ S₀, z.1 ∈ K) ∧
      ∀ S : Finset GridPhase, S₀ ⊆ S → ∀ c : WaveVector → ℂ,
        let f := periodicDiscreteFiniteSectionSignal D hD₀ c
        ‖periodicDiscretePartialSynthesis (S.filter (fun z => z.1 ∈ K)) f - f‖ ≤ ε * ‖f‖ := by
  classical
  obtain ⟨K, hK⟩ := exists_periodicDyadicScaleCover D
  let B (n : WaveVector) : PeriodicMeanZeroL2 := if hn : n ∈ D then
    periodicDiscreteFiniteSectionSignal {n} (by
      intro hz
      have hz' : 0 = n := Finset.mem_singleton.mp hz
      exact hD₀ (hz'.symm ▸ hn)) (fun _ => 1) else 0
  let δ := ε / ((D.card : ℝ) + 1)
  have hCard : 0 < (D.card : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hCard
  have hEach : ∀ n ∈ D, ∀ᶠ S : Finset GridPhase in atTop,
      ‖periodicDiscretePartialSynthesis S (B n) - B n‖ ≤ δ := by
    intro n _
    have hT : Tendsto (fun S : Finset GridPhase => periodicDiscretePartialSynthesis S (B n)) atTop (𝓝 (B n)) :=
      hasSum_periodicDyadicDiscreteGaussianAtom (B n)
    have hNorm : Tendsto (fun S : Finset GridPhase => ‖periodicDiscretePartialSynthesis S (B n) - B n‖)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self, norm_zero] using (hT.sub (tendsto_const_nhds (x := B n))).norm
    exact (hNorm.eventually (Iio_mem_nhds hδ)).mono fun _ hz => (show _ < δ from hz).le
  obtain ⟨J, hSmall⟩ := eventually_atTop.mp ((eventually_all_finset D).mpr hEach)
  let S₀ : Finset GridPhase := J.filter (fun z => z.1 ∈ K)
  refine ⟨K, S₀, hK, fun z hz => (Finset.mem_filter.mp hz).2, ?_⟩
  intro S hS c f
  have hSame : (S ∪ J).filter (fun z : GridPhase => z.1 ∈ K) = S.filter (fun z => z.1 ∈ K) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hz | hz, hk⟩
      · exact ⟨hz, hk⟩
      · exact ⟨hS (Finset.mem_filter.mpr ⟨hz, hk⟩), hk⟩
    · exact fun hz => ⟨Or.inl hz.1, hz.2⟩
  have hSameSynthesis : periodicDiscretePartialSynthesis (S.filter (fun z => z.1 ∈ K)) f =
      periodicDiscretePartialSynthesis (S ∪ J) f := by
    rw [← hSame]
    exact periodicDiscretePartialSynthesis_filter_eq_on_fourierSection D hD₀ K hK (S ∪ J) c
  have hf : f = ∑ n ∈ D, c n • B n := by
    apply Subtype.ext
    change periodicModeSynthesis D c = periodicMeanZero.subtypeL (∑ n ∈ D, c n • B n)
    rw [map_sum]
    simp_rw [map_smul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hBasis : periodicMeanZero.subtypeL (B n) = UnitAddTorus.mFourierBasis n := by
      dsimp only [B]
      rw [dif_pos hn]
      change periodicModeSynthesis {n} (fun _ => 1) = UnitAddTorus.mFourierBasis n
      simp [periodicModeSynthesis]
    rw [hBasis]
  let R := periodicDiscretePartialSynthesis (S ∪ J)
  have hErr : R f - f = ∑ n ∈ D, c n • (R (B n) - B n) := by
    calc
      _ = R (∑ n ∈ D, c n • B n) - ∑ n ∈ D, c n • B n := congrArg (fun g => R g - g) hf
      _ = _ := by rw [map_sum, ← Finset.sum_sub_distrib]; simp only [map_smul, ← smul_sub]
  have hCoef (n : WaveVector) (hn : n ∈ D) : ‖c n‖ ≤ ‖f‖ := by
    have hNorm : ‖f‖ ^ 2 = ∑ k ∈ D, ‖c k‖ ^ 2 := norm_sq_periodicModeSynthesis D c
    exact le_of_sq_le_sq ((Finset.single_le_sum (fun k _ => sq_nonneg ‖c k‖) hn).trans_eq hNorm.symm) (norm_nonneg _)
  have hFactor : (D.card : ℝ) * δ ≤ ε := by
    calc
      _ = (D.card : ℝ) * ε / ((D.card : ℝ) + 1) := by dsimp only [δ]; ring
      _ ≤ _ := (div_le_iff₀ hCard).mpr (by nlinarith [hε.le])
  rw [hSameSynthesis]
  calc
    _ = ‖∑ n ∈ D, c n • (R (B n) - B n)‖ := congrArg norm hErr
    _ ≤ ∑ n ∈ D, ‖c n • (R (B n) - B n)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ D, ‖f‖ * δ := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [norm_smul]
      exact mul_le_mul (hCoef n hn) (hSmall (S ∪ J) Finset.subset_union_right n hn) (norm_nonneg _) (norm_nonneg _)
    _ = ((D.card : ℝ) * δ) * ‖f‖ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hFactor (norm_nonneg _)

end NavierStokes
