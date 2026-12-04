import PeriodicDiscreteConvectionRegistryPower
import PeriodicDiscreteGradientSectionPower

open Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem sampledAnalysis_sum_sq_le (f : PeriodicMeanZeroL2) (J : Finset GridPhase) :
    ∑ z ∈ J, ‖periodicDyadicDiscreteGaussianIsometry f z‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let a := periodicDyadicDiscreteGaussianIsometry f
  have hs : Summable (fun z => ‖a z‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
  have hA : ‖f‖ ^ 2 = ∑' z, ‖a z‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, a, LinearIsometry.norm_map] using
      (lp.norm_rpow_eq_tsum (by norm_num) a)
  exact (hs.sum_le_tsum J (fun _ _ => sq_nonneg _)).trans_eq hA.symm

private theorem section_power_le_sampled_of_synthesis
    (f F : PeriodicMeanZeroL2) (J : Finset GridPhase) {ε : ℝ}
    (hProj : ⟪f, F⟫_ℂ = (‖f‖ ^ 2 : ℝ))
    (hErr : ‖periodicDiscretePartialSynthesis J f - f‖ ≤ ε * ‖f‖) :
    ‖f‖ ^ 2 ≤ 2 * (∑ z ∈ J, ‖periodicDyadicDiscreteGaussianIsometry F z‖ ^ 2) +
      2 * ε ^ 2 * ‖F‖ ^ 2 := by
  let V := periodicDyadicDiscreteGaussianIsometry
  let A := periodicDiscretePartialSynthesis J f
  let P := Real.sqrt (∑ z ∈ J, ‖V F z‖ ^ 2)
  have hExpand : ⟪A, F⟫_ℂ = ∑ z ∈ J, (starRingEnd ℂ) (V f z) * V F z := by
    change ⟪∑ z ∈ J, V f z • periodicDyadicDiscreteGaussianAtom z, F⟫_ℂ = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun z _ => ?_
    change ⟪V f z • (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2),
      (F : PeriodicSignalL2)⟫_ℂ = _
    rw [inner_smul_left]
    exact congrArg (fun a : ℂ => (starRingEnd ℂ) (V f z) * a)
      (periodicDyadicDiscreteGaussianIsometry_apply F z).symm
  have hA : ‖⟪A, F⟫_ℂ‖ ≤ ‖f‖ * P := by
    rw [hExpand]
    calc
      _ ≤ ∑ z ∈ J, ‖V f z‖ * ‖V F z‖ := by
        simpa only [norm_mul, Complex.norm_conj] using
          (norm_sum_le J (fun z => (starRingEnd ℂ) (V f z) * V F z))
      _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt J (fun z => ‖V f z‖) (fun z => ‖V F z‖)).trans
        (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (sampledAnalysis_sum_sq_le f J)).trans_eq
          (Real.sqrt_sq (norm_nonneg _))) (Real.sqrt_nonneg _))
  have hPair : ‖f‖ ^ 2 ≤ ‖f‖ * (P + ε * ‖F‖) := by
    calc
      _ = ‖⟪f, F⟫_ℂ‖ := by rw [hProj, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ = ‖⟪A, F⟫_ℂ - ⟪A - f, F⟫_ℂ‖ := by rw [inner_sub_left, sub_sub_cancel]
      _ ≤ ‖⟪A, F⟫_ℂ‖ + ‖⟪A - f, F⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖f‖ * P + (ε * ‖f‖) * ‖F‖ := add_le_add hA
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hErr (norm_nonneg _)))
      _ = _ := by ring
  have hPower : 0 ≤ ∑ z ∈ J, ‖V F z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP : P ^ 2 = ∑ z ∈ J, ‖V F z‖ ^ 2 := Real.sq_sqrt hPower
  by_cases hf : ‖f‖ = 0
  · rw [hf, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hPower) (by positivity)
  have hBound : ‖f‖ ≤ P + ε * ‖F‖ := le_of_mul_le_mul_left
    (by simpa only [pow_two] using hPair) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf))
  calc
    _ ≤ (P + ε * ‖F‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    _ ≤ 2 * (∑ z ∈ J, ‖V F z‖ ^ 2) + 2 * ε ^ 2 * ‖F‖ ^ 2 := by
      rw [← hP]
      nlinarith only [sq_nonneg (P - ε * ‖F‖)]

set_option maxHeartbeats 2600000 in
/-- A fixed list of sampled physical input labels captures the Fourier
    gradient energy of an annulus up to an arbitrarily small multiple of
    full gradient energy. Each analysis band in the list meets the annulus. -/
theorem SolvesOn.exists_annular_sampledInputPower_lower
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (O : Finset WaveVector) (hO₀ : (0 : WaveVector) ∉ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset GridPhase,
      (∀ z ∈ J, ∃ n ∈ O, n ∈ periodicDyadicBandModes z.1) ∧
      O ⊆ ownershipInputClusterModes (periodicConvectionGridOwnershipInputs J) ∧
      ∀ t ∈ Ico 0 T,
      (∑ n ∈ O, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n) ≤
        2 * hu.ownershipInputClusterPower (periodicConvectionGridOwnershipInputs J) t +
        2 * ε ^ 2 * cellIntegral 0 (gradientSquared (fun x => u (x, t))) := by
  classical
  obtain ⟨K, S, hK, hSK, hUniform⟩ := exists_periodicDiscretePartialSynthesis_uniform_on_fourierSection O hO₀ hε
  let K' := K.filter fun k => ∃ n ∈ O, n ∈ periodicDyadicBandModes k
  let anchor (k : ℤ) : GridPhase := ⟨k, (0, 0)⟩
  let S' := S ∪ K'.image anchor
  let J := S'.filter fun z => z.1 ∈ K'
  have hJ (z : GridPhase) (hz : z ∈ J) : ∃ n ∈ O, n ∈ periodicDyadicBandModes z.1 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2
  have hK' (n : WaveVector) (hn : n ∈ O) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K' :=
    Finset.mem_filter.mpr ⟨hK n hn k hk, n, hn, hk⟩
  have hCover (n : WaveVector) (hn : n ∈ O) :
      n ∈ ownershipInputClusterModes (periodicConvectionGridOwnershipInputs J) := by
    have hn₀ : n ≠ 0 := fun h => hO₀ (h ▸ hn)
    have hFound : ∃ k, n ∈ periodicDyadicBandModes k := by
      by_contra! h
      have hsum := tsum_periodicDyadicBandWeight_eq_one hn₀
      have hz (k : ℤ) : periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n = 0 := by
        simp only [periodicBandWeight, if_neg (h k)]
      rw [tsum_congr hz, tsum_zero] at hsum
      exact zero_ne_one hsum
    obtain ⟨k, hk⟩ := hFound
    have hkK := hK' n hn k hk
    have hz : anchor k ∈ J := Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkK, rfl⟩), hkK⟩
    let j : OwnershipInputPacketIndex := (Sum.inr (anchor k), (0 : Fin 3))
    have hj : j ∈ periodicConvectionGridOwnershipInputs J := Finset.mem_map.mpr
      ⟨(anchor k, 0), Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, hk⟩
  refine ⟨J, hJ, hCover, ?_⟩
  intro t ht
  let E := O ∪ K'.biUnion periodicDyadicBandModes
  have hE₀ : (0 : WaveVector) ∉ E := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hO₀ h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    exact periodicDyadicBandModes_zero_notMem _ hk
  have hOE : O ⊆ E := Finset.subset_union_left
  have hPad : ∀ z ∈ J, periodicDyadicBandModes z.1 ⊆ E := fun z hz n hn =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z.1, (Finset.mem_filter.mp hz).2, hn⟩)
  let v := fun x => u (x, t)
  let c (i : Fin 3) (n : WaveVector) := gradientAmplitude v (n, i)
  let f (i : Fin 3) := periodicDiscreteFiniteSectionSignal O hO₀ (c i)
  let F (i : Fin 3) := periodicDiscreteGradientSectionSignal E hE₀ v i
  have hFilter : S'.filter (fun z : GridPhase => z.1 ∈ K) = S' := Finset.filter_eq_self.mpr (by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hSK z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hk).1)
  have hSmall (i : Fin 3) : ‖periodicDiscretePartialSynthesis J (f i) - f i‖ ≤ ε * ‖f i‖ := by
    have hS := hUniform S' Finset.subset_union_left (c i)
    rw [hFilter] at hS
    rw [show periodicDiscretePartialSynthesis J (f i) = periodicDiscretePartialSynthesis S' (f i) from
      periodicDiscretePartialSynthesis_filter_eq_on_fourierSection O hO₀ K' hK' S' (c i)]
    exact hS
  have hNorm (i : Fin 3) : ‖f i‖ ^ 2 = ∑ n ∈ O, ‖c i n‖ ^ 2 :=
    norm_sq_periodicModeSynthesis O (c i)
  have hProj (i : Fin 3) : ⟪f i, F i⟫_ℂ = (‖f i‖ ^ 2 : ℝ) := by
    change ⟪periodicModeSynthesis O (c i), periodicModeSynthesis E (c i)⟫_ℂ = _
    rw [hNorm i, periodicModeSynthesis, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [inner_smul_left, ← mFourierCoeff_eq_inner_basis, mFourierCoeff_periodicModeSynthesis, if_pos (hOE hn)]
    exact ((mul_comm _ _).trans (Complex.mul_conj (c i n))).trans
      (congrArg Complex.ofReal (Complex.sq_norm (c i n)).symm)
  have hPower := hu.periodicGradientSection_power_eq_ownershipInputClusterPower ht E hE₀ J hPad
  have hSol (n : WaveVector) :
      waveDot n ((frequencyMagnitude n : ℂ) • velocityFourierCoeff v n) = 0 := by
    rw [waveDot_smul, velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ht) n, mul_zero]
  have hSignal (i : Fin 3) :
      periodicSolenoidalSectionSignal E hE₀
        (fun n => (frequencyMagnitude n : ℂ) • velocityFourierCoeff v n) i = F i := by
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => lerayMode n
      ((frequencyMagnitude n : ℂ) • velocityFourierCoeff v n) i) = periodicModeSynthesis E (c i)
    congr 1
    funext n
    rw [lerayMode_of_solenoidal (hSol n)]
    rfl
  have hPower' : (∑ i : Fin 3, ∑ z ∈ J, ‖periodicDyadicDiscreteGaussianIsometry (F i) z‖ ^ 2) =
      hu.ownershipInputClusterPower (periodicConvectionGridOwnershipInputs J) t := by
    let G (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀
      (fun n => (frequencyMagnitude n : ℂ) • velocityFourierCoeff v n) i
    calc
      _ = ∑ i : Fin 3, ∑ z ∈ J, ‖periodicDyadicDiscreteGaussianIsometry (G i) z‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => congrArg (fun g : PeriodicMeanZeroL2 =>
          ∑ z ∈ J, ‖periodicDyadicDiscreteGaussianIsometry g z‖ ^ 2) (hSignal i).symm
      _ = _ := hPower
  have hGrad := gradientAmplitude_hasSum_sq (hu.smoothPeriodicSolenoidal_slice ht).1
    (hu.smoothPeriodicSolenoidal_slice ht).2.1 0
  have hCap : (∑ i : Fin 3, ‖F i‖ ^ 2) ≤ cellIntegral 0 (gradientSquared v) := by
    calc
      _ = ∑ i : Fin 3, ∑ n ∈ E, ‖c i n‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => norm_sq_periodicModeSynthesis E (c i)
      _ = ∑ z ∈ E ×ˢ (Finset.univ : Finset (Fin 3)), ‖gradientAmplitude v z‖ ^ 2 := by
        rw [Finset.sum_product, Finset.sum_comm]
      _ ≤ _ := (hGrad.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq hGrad.tsum_eq
  have hEnergy : (∑ n ∈ O, frequencyMagnitude n ^ 2 * velocityModeEnergy v n) = ∑ i : Fin 3, ‖f i‖ ^ 2 := by
    simp only [hNorm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold velocityModeEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, gradientAmplitude, norm_mul, Complex.norm_real, Real.norm_of_nonneg (frequencyMagnitude_nonneg n), mul_pow]
  calc
    _ = ∑ i : Fin 3, ‖f i‖ ^ 2 := hEnergy
    _ ≤ ∑ i : Fin 3, (2 * (∑ z ∈ J, ‖periodicDyadicDiscreteGaussianIsometry (F i) z‖ ^ 2) +
        2 * ε ^ 2 * ‖F i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => section_power_le_sampled_of_synthesis (f i) (F i) J (hProj i) (hSmall i)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hPower']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hCap (by positivity : 0 ≤ 2 * ε ^ 2))

#print axioms SolvesOn.exists_annular_sampledInputPower_lower

end NavierStokes
