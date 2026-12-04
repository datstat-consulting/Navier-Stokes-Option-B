import PeriodicAffinePhysicalOwnership

open MeasureTheory Set

namespace NavierStokes

/-- For a mean-zero solution, deleting the zero Fourier mode does not
    change any finite affine source trace. -/
theorem SolvesOn.affineLowFourierTrace_erase_zero
    {T ν origin M t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (S : Finset WaveVector) (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (Ψ : Space → Space) (ht : physicalTime scale origin t ∈ Ico 0 T) :
    parabolicAffineLowFourierTrace (S.erase 0) scale origin M u center e Ψ t =
      parabolicAffineLowFourierTrace S scale origin M u center e Ψ t := by
  classical
  have hzero : velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0 :=
    (hu.velocityFourierCoeff_zero_eq_initial hν ht).trans hmean
  unfold parabolicAffineLowFourierTrace
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg Complex.re
  apply Finset.sum_subset (Finset.erase_subset 0 S)
  intro k hkS hkErase
  have hk0 : k = 0 := by
    by_contra hk0
    exact hkErase (Finset.mem_erase.mpr ⟨hk0, hkS⟩)
  subst k
  simp only [hzero, Pi.zero_apply, zero_mul]

/-- The uniform finite-list approximation can be chosen without a zero
    input, so that it is admissible for the physical quadratic source. -/
theorem SolvesOn.exists_affineLow_uniform_running_zeroFree_cutoff
    {ι : Type*} {T ν origin M r s b δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hM : 1 ≤ M) (hrs : r ≤ s) (hb : b < T) (hδ : 0 < δ) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Icc 0 b))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc r s))
    (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i)) :
    ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧ ∀ i ∈ labels, ∀ q ∈ Icc r s,
      |(∫ t in r..q, parabolicAffineLowSourceTrace scale origin M u center e (Ψ i) t) -
        (∫ t in r..q, parabolicAffineLowFourierTrace S scale origin M u center e (Ψ i) t)| ≤ δ := by
  classical
  obtain ⟨S, hS⟩ := hu.exists_affineLow_uniform_running_fourier_cutoff hν.le hM hrs hb hδ scale
    center e hclock hchart labels Ψ hΨ hΨc
  refine ⟨S.erase 0, Finset.notMem_erase _ _, ?_⟩
  intro i hi q hq
  have heq : (∫ t in r..q, parabolicAffineLowFourierTrace (S.erase 0) scale origin M u center e (Ψ i) t) =
      ∫ t in r..q, parabolicAffineLowFourierTrace S scale origin M u center e (Ψ i) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hq.1] at ht
    have ht' : t ∈ Icc r s := ⟨ht.1, ht.2.trans hq.2⟩
    have ht'' : physicalTime scale origin t ∈ Ico 0 T := ⟨(hclock ht').1, (hclock ht').2.trans_lt hb⟩
    exact hu.affineLowFourierTrace_erase_zero hν hmean S scale center e (Ψ i) ht''
  rw [heq]
  exact hS i hi q hq

end NavierStokes
