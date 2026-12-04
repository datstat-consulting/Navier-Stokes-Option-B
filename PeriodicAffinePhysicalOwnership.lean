import PeriodicAffinePhysicalSource

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The chart Fourier trace at the normalized physical time is the real
    part of the corresponding physical two-input source pairing. -/
theorem SolvesOn.affineResidualPhysicalTest_pairing
    {T ν origin M t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : Space → Space)
    (ht : t ∈ Ico 0 T) (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    parabolicAffineLowFourierTrace S scale origin M u center e Ψ (normalizedTime scale origin t) =
      (⟪affineResidualPhysicalTest scale origin M S center e Ψ t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re := by
  have htime : physicalTime scale origin (normalizedTime scale origin t) = t :=
    physicalTime_normalizedTime scale.ne_zero origin t
  have ht' : physicalTime scale origin (normalizedTime scale origin t) ∈ Ico 0 T := by simpa only [htime] using ht
  have h := hu.affineLowFourierTrace_eq_bilinearSource (M := M) S hS scale center e Ψ ht' hΨ hΨc
  simpa only [affineResidualPhysicalTest, htime] using h

/-- A packet pair disjoint from either of the two Fourier input sets
    cannot carry this affine source test. -/
theorem affineResidualPhysicalTest_packet_eq_zero_of_disjoint
    (scale : ℝˣ) (origin M : ℝ) (S : Finset WaveVector)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : Space → Space) (t : ℝ)
    (z : OwnershipSpatialSourceIndex)
    (hdis : ¬((ownershipInputPacketModes z.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2 ∩ S).Nonempty)) :
    ⟪physicalSourcePacketAtom z, affineResidualPhysicalTest scale origin M S center e Ψ t⟫_ℂ = 0 := by
  let J := affineResidualInputPairs M S
  have hJ (i : PeriodicSourceIndex) (hi : i ∈ J) :
      i.1.1 ∈ annularCutoffModes M ∧ i.2.1 ∈ S := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hi
    exact ⟨(Finset.mem_product.mp h₁).1, (Finset.mem_product.mp h₂).1⟩
  apply inner_physicalSourcePacketAtom_eq_zero_of_disjoint_input_support
    (annularCutoffModes M) S J hJ _ ?_ z hdis
  intro i hi
  exact finitePeriodicSourceTest_one_repr_eq_zero_of_notMem J _ i hi

end NavierStokes
