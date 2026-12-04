import PeriodicAffineSmoothInputTransposition
import PeriodicAffineHighKernelInfinitePairing

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace NavierStokes

private theorem ae_periodicSourceTest_one (H : PeriodicSourceIndex → ℂ)
    (hH : Summable (periodicSourceKernelWeight H)) :
    (periodicSourceTest zero_lt_one H hH : PeriodicSourceIndex → ℂ)
      =ᵐ[(normalizedFrequencyMeasure 1).prod (normalizedFrequencyMeasure 1)]
        fun z => (starRingEnd ℂ) (H z) /
          ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ)) := by
  unfold periodicSourceTest
  exact (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun z => by
    change (1 : ℂ) ^ 4 * (starRingEnd ℂ) (H z) / _ = _
    simp only [one_pow, one_mul])

private theorem norm_outputGatedKernel_le
    (v : WaveVector → ℝ) (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1)
    (H : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) :
    ‖(v (z.1.1 + z.2.1) : ℂ) * H z‖ ≤ ‖H z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hv _).2

/-- Output restriction multiplies the actual untruncated source kernel on
    each ordered pair by the Fourier symbol at the sum frequency. -/
theorem physicalSourceOutputRealMultiplier_periodicSourceTest_eq
    (v : WaveVector → ℝ) (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1)
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H)) :
    let K (z : PeriodicSourceIndex) := (v (z.1.1 + z.2.1) : ℂ) * H z
    ∃ hK : Summable (periodicSourceKernelWeight K),
      physicalSourceOutputRealMultiplier v hv (periodicSourceTest zero_lt_one H hH) =
        periodicSourceTest zero_lt_one K hK := by
  intro K
  have hK : Summable (periodicSourceKernelWeight K) :=
    hH.of_nonneg_of_le (fun z => by unfold periodicSourceKernelWeight; positivity) (fun z => by
      unfold periodicSourceKernelWeight
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_outputGatedKernel_le v hv H z) _)
        (by positivity))
  refine ⟨hK, ?_⟩
  let G := periodicSourceTest zero_lt_one H hH
  let w (z : PeriodicSourceIndex) := v (z.1.1 + z.2.1)
  have hW : ∀ z, |w z| ≤ 1 := fun z => (abs_of_nonneg (hv _).1).trans_le (hv _).2
  have hG := ae_periodicSourceTest_one H hH
  have hF := ae_periodicSourceTest_one K hK
  have hMul := coeFn_realL2Multiplier (measurable_of_countable w) hW G
  apply Lp.ext
  filter_upwards [hG, hF, hMul] with z hGz hFz hMulz
  change (physicalSourceOutputRealMultiplier v hv G : PeriodicSourceIndex → ℂ) z = _ at hMulz
  rw [hMulz, hFz]
  change (G : PeriodicSourceIndex → ℂ) z = _ at hGz
  rw [hGz]
  simp only [w, K, map_mul, Complex.conj_ofReal, mul_div_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The output-gated physical high source has its original signed affine
    work with both input lattices untruncated. -/
theorem SolvesOn.inner_outputGate_affineHighSource_eq_tsum
    {T ν t scale : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space} {S : Set WaveVector}
    {g : PhysicalPeriodicSource} (hG : AffineHighDerivativeSourceBundle scale e center θ S g)
    (v : WaveVector → ℝ) (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    ⟪physicalSourceOutputRealMultiplier v hv g, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      ∑ ji : Fin 3 × Fin 3, ∑' z : PeriodicSourceIndex, (v (z.1.1 + z.2.1) : ℂ) *
        (c z.1.1 z.1.2 * c z.2.1 z.2.2 *
          affineHighDerivativeKernel scale e center θ S ji.1 ji.2 z) := by
  intro c
  let H (ji : Fin 3 × Fin 3) := affineHighDerivativeKernel scale e center θ S ji.1 ji.2
  let K (ji : Fin 3 × Fin 3) (z : PeriodicSourceIndex) := (v (z.1.1 + z.2.1) : ℂ) * H ji z
  let F := normalizedFourierSourceAt hu zero_lt_one 0 t
  obtain ⟨hH, hg⟩ := hG
  change ⟪physicalSourceOutputRealMultiplier v hv g, F⟫_ℂ = _
  rw [hg, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun ji _ => ?_
  obtain ⟨hK, heq⟩ := physicalSourceOutputRealMultiplier_periodicSourceTest_eq
    v hv (H ji) (hH ji.1 ji.2)
  change Summable (periodicSourceKernelWeight (K ji)) at hK
  rw [show physicalSourceOutputRealMultiplier v hv
    (periodicSourceTest zero_lt_one (H ji) (hH ji.1 ji.2)) =
      periodicSourceTest zero_lt_one (K ji) hK from heq]
  have hNorm := summable_norm_affineHighKernel_source_terms (hu.smoothPeriodicSolenoidal_slice ht)
    scale e center θ S ji.1 ji.2
  have hSeries : Summable (fun z : PeriodicSourceIndex => c z.1.1 z.1.2 * c z.2.1 z.2.2 * K ji z) := by
    apply Summable.of_norm
    apply hNorm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    change ‖c z.1.1 z.1.2 * c z.2.1 z.2.2 * K ji z‖ ≤
      ‖c z.1.1 z.1.2 * c z.2.1 z.2.2 * H ji z‖
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_outputGatedKernel_le v hv (H ji) z) (by positivity)
  rw [hu.inner_periodicSourceTest_eq_tsum ht hmean (K ji) hK hSeries]
  apply tsum_congr
  intro z
  simp only [K, H]
  ring

#print axioms physicalSourceOutputRealMultiplier_periodicSourceTest_eq
#print axioms SolvesOn.inner_outputGate_affineHighSource_eq_tsum

end NavierStokes
