import PeriodicStrainHighFamilyReceiver

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

open RecurrentBlockBandExit
open RecurrentBlockBandExit.RegeneratedRetest

set_option maxHeartbeats 6000000 in
/-- Fix one expanded receiver before the strain crossing: an unpaid
    crossing then has its charged heat parent in that receiver. -/
theorem SolvesOn.exists_strain_hit_payment_or_receiver_high_parent
    {T ν θ c₀ δ ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hθ₀ : (1 / 2 : ℝ) < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hε : 0 < ε) (base : Space) :
    let duration := ownershipHeatWindowLength ν 1 δ δ
    ∃ C ≥ (8 : ℝ), ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ r ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ),
      ∀ parent ≥ Λ, ∀ endTime ∈ Ioo r T,
        ∃ J : Finset ℤ, ∃ stages : ∀ j ∈ J, AnnularHeatInputRegistry hu r endTime (periodicDyadicScale j)
          (C * Real.sqrt (periodicDyadicScale j)) (δ / 2) duration,
        ∃ parents : ∀ j ∈ J, Finset FloorTaylorEvent,
        ∀ (B floor charge detector testConstant aboveTestConstant b payment : ℝ)
          (seeds : Finset WaveVector)
          (exit : RecurrentBlockBandExit hu r endTime parent B floor charge detector testConstant aboveTestConstant seeds)
          (regs : exit.RegeneratedInputRegistries b payment)
          (ret : RegeneratedRetest regs base),
        ∀ s ∈ Ioc r endTime, ∀ x : Space,
          c₀ * parent ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (parent / K) (fun y => u (y, s))) x‖ →
          ∃ j : ℤ, ∃ hj : j ∈ J, parent ^ θ ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ parent / K ∧
            ∃ q ∈ Ioc r s,
              let D := periodicDyadicBandModes j
              let a := ownershipHeatWindowStart ν 1 δ δ (periodicDyadicScale j) r q
              periodicDyadicScale j * (∑ k ∈ D, velocityModeEnergy (fun y => u (y, q)) k) = δ ^ 2 ∧
              (∀ i : ℤ, parent ^ θ ≤ periodicDyadicScale i → periodicDyadicScale i ≤ parent / K → ∀ z ∈ Ico r q,
                periodicDyadicScale i * (∑ k ∈ periodicDyadicBandModes i, velocityModeEnergy (fun y => u (y, z)) k) < δ ^ 2) ∧
              (ε ≤ (dissipationMeasure T ν base u (Ioc a q)).toReal ∨
                StrainHeatHighParentRecord (stages j hj)
                  (ret.addSourceEvents (strainHighFamilyEvents parent J parents)).events a q D) := by
  classical
  intro duration
  obtain ⟨C, hC, K₀, hK₀, hstage⟩ := hu.exists_strain_hit_payment_or_uniform_high_parent
    hν hmean hθ₀ hθ₁ hc₀ hδ hε base
  refine ⟨C, hC, K₀, hK₀, fun K hK r hr => ?_⟩
  obtain ⟨Λ, hΛ, hprefix⟩ := hstage K hK r hr
  refine ⟨Λ, hΛ, fun parent hparent endTime hend => ?_⟩
  obtain ⟨J, stages, parents, hparents, hcross⟩ := hprefix parent hparent endTime hend
  refine ⟨J, stages, parents, ?_⟩
  intro B floor charge detector testConstant aboveTestConstant b payment seeds exit regs ret s hs x hstrain
  obtain ⟨j, hj, hjlo, hjhi, q, hq, henergy, hbefore, hroute⟩ := hcross s hs x hstrain
  refine ⟨j, hj, hjlo, hjhi, q, hq, henergy, hbefore, ?_⟩
  rcases hroute with hpay | ⟨hrecord, hfloor⟩
  · exact Or.inl hpay
  · exact Or.inr (StrainHeatHighParentRecord.in_family_receiver ret J parents j hj (stages j hj) hfloor hrecord)

end NavierStokes
