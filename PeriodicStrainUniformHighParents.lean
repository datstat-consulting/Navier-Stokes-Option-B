import PeriodicHeatUniformHighParents
import PeriodicStrainRegeneration
import PeriodicRecurrentRegeneratedHull

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A recorded heat interaction, its charged high-input subbundle, and
    a preassigned first-hit parent for that subbundle. -/
def StrainHeatHighParentRecord
    {T ν r endTime scale ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (stage : AnnularHeatInputRegistry hu r endTime scale ratio d duration)
    (parents : Finset FloorTaylorEvent) (a q : ℝ) (D : Finset WaveVector) : Prop :=
  ∃ v : WaveVector → ComplexVelocity, AnnularRecordedHeatInput stage a q D v ∧
  ∃ Q : Finset OwnershipInteractionPacketIndex,
    (∀ z ∈ Q, z.2 ∈ stage.packets ∧
      z.2.MeetsConvectionSupport (annularCutoffModes (ratio * scale)) D) ∧
    (d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))) ^ 2 ≤
      ∑ z ∈ Q, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
    ∃ second : Bool, ∃ P ⊆ Q, P.Nonempty ∧
      (d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))) ^ 2 / 2 ≤
        ∑ z ∈ P, ‖∫ t in Ioc a q,
          ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
      ∃ x ∈ parents, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
        AffineGlobalParent hu r q x

set_option maxHeartbeats 6000000 in
/-- A large strain crossing produces either the fixed physical payment or
    a charged, preassigned first-hit input parent above the root floor. -/
theorem SolvesOn.exists_strain_hit_payment_or_uniform_high_parent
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
          (∀ j hj, ∀ x ∈ parents j hj, ∀ n ∈ ownershipInputClusterModes x.1,
            periodicDyadicScale j / 16 ≤ frequencyMagnitude n) ∧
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
                  StrainHeatHighParentRecord (stages j hj) (parents j hj) a q D ∧
                  ∀ x ∈ parents j hj, ∀ n ∈ ownershipInputClusterModes x.1,
                    RecurrentBlockBandExit.heatInputFloor parent ≤ frequencyMagnitude n) := by
  classical
  intro duration
  have hduration : 0 < duration := ownershipHeatWindowLength_pos hν zero_lt_one
  obtain ⟨C, hC, K₀, hK₀, hstage⟩ := hu.exists_strain_hit_fixed_payment_or_registered_power_parent
    hν hmean (by linarith : 0 < θ) hθ₁ hc₀ hδ hε base
  refine ⟨C, hC, K₀, hK₀, fun K hK r hr => ?_⟩
  obtain ⟨Λ, hΛ, hprefix⟩ := hstage K hK r hr
  refine ⟨Λ, hΛ, fun parent hparent endTime hend => ?_⟩
  obtain ⟨J, stages, hcross⟩ := hprefix parent hparent endTime hend
  let parents (j : ℤ) (hj : j ∈ J) : Finset FloorTaylorEvent :=
    Classical.choose ((stages j hj).exists_uniform_highOutput_parents hν hr.1 hend.2
      (periodicDyadicScale_pos j) (half_pos hδ) hduration)
  have hparents (j : ℤ) (hj : j ∈ J) := Classical.choose_spec
    ((stages j hj).exists_uniform_highOutput_parents hν hr.1 hend.2
      (periodicDyadicScale_pos j) (half_pos hδ) hduration)
  refine ⟨J, stages, parents, (fun j hj => (hparents j hj).1), ?_⟩
  intro s hs x hstrain
  obtain ⟨j, hj, hjlo, hjhi, q, hq, henergy, hbefore, hroute⟩ := hcross s hs x hstrain
  refine ⟨j, hj, hjlo, hjhi, q, hq, henergy, hbefore, ?_⟩
  rcases hroute with hpay | ⟨v, hrecord⟩
  · exact Or.inl hpay
  · right
    have ha := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one
      (periodicDyadicScale_pos j) hq.1
    have hband (k : WaveVector) (hk : k ∈ periodicDyadicBandModes j) :
        periodicDyadicScale j ≤ frequencyMagnitude k := (mem_periodicDyadicBandModes.mp hk).1.le
    obtain ⟨Q, hQ, hmass, second, P, hPQ, hPne, hPmass, z, hz, hcluster, hglobal⟩ :=
      (hparents j hj).2 ha.1 ha.2.1 (hq.2.trans hs.2) (periodicDyadicBandModes j) v hband hrecord
    refine ⟨⟨v, hrecord, Q, hQ, hmass, second, P, hPQ, hPne, hPmass, z, hz, hcluster, hglobal⟩, ?_⟩
    have hparentone : 1 ≤ parent := hΛ.trans hparent
    have hroot : Real.sqrt parent ≤ parent ^ θ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hparentone (by linarith)
    have hfloor : RecurrentBlockBandExit.heatInputFloor parent ≤ periodicDyadicScale j / 16 := by
      dsimp only [RecurrentBlockBandExit.heatInputFloor]
      linarith [Real.sqrt_nonneg parent]
    intro y hy n hn
    exact hfloor.trans ((hparents j hj).1 y hy n hn)

end NavierStokes
