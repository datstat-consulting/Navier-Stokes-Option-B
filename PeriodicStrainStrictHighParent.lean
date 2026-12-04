import PeriodicHighResetTail
import PeriodicStrainRegeneration
import PeriodicHighLowEnergyBudget

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 7000000 in
/-- A sufficiently large strain crossing either pays physically or
    produces a charged high-input first crossing strictly after the reset.
    The annular registries are fixed before the crossing is chosen. -/
theorem SolvesOn.exists_strain_hit_payment_or_strict_high_parent
    {T ν θ c₀ δ ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hθ₀ : (1 / 2 : ℝ) < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hε : 0 < ε) (base : Space) :
    let duration := ownershipHeatWindowLength ν 1 δ δ
    let W := 1 + (cellEnergy 0 u₀ / 2) / ν
    ∃ C ≥ (8 : ℝ), ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ r ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ),
      ∀ parent ≥ Λ, ∀ endTime ∈ Ioo r T,
        ∃ J : Finset ℤ, ∃ stages : ∀ j ∈ J, AnnularHeatInputRegistry hu r endTime (periodicDyadicScale j)
          (C * Real.sqrt (periodicDyadicScale j)) (δ / 2) duration,
        ∃ registries : ∀ j hj, AnnularHeatHighInputRegistry (stages j hj) W,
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
                  ∃ v, AnnularRecordedHeatInput (stages j hj) a q D v ∧
                    ∃ e, AnnularHeatHighInputRecord (registries j hj) a q D e) := by
  classical
  intro duration W
  have hduration : 0 < duration := ownershipHeatWindowLength_pos hν zero_lt_one
  have henergy : 0 ≤ cellEnergy 0 u₀ := cellEnergy_nonneg 0 u₀
  have hW : 0 < W := by dsimp only [W]; positivity
  have hlevel : 0 < annularHeatHighInputLevel (δ / 2) duration W := by
    dsimp only [annularHeatHighInputLevel]
    positivity
  obtain ⟨C, hC, K₀, hK₀, hstage⟩ := hu.exists_strain_hit_fixed_payment_or_registered_power_parent
    hν hmean (by linarith : 0 < θ) hθ₁ hc₀ hδ hε base
  refine ⟨C, hC, K₀, hK₀, fun K hK r hr => ?_⟩
  obtain ⟨Λ₀, hΛ₀, hprefix⟩ := hstage K hK r hr
  obtain ⟨R, hR, htail⟩ := hu.exists_highInput_reset_power_lt hr hlevel
  refine ⟨max Λ₀ ((16 * R) ^ 2), hΛ₀.trans (le_max_left _ _), fun parent hparent endTime hend => ?_⟩
  have hparent₀ : Λ₀ ≤ parent := (le_max_left _ _).trans hparent
  have hparentone : 1 ≤ parent := hΛ₀.trans hparent₀
  have hroot : 16 * R ≤ Real.sqrt parent :=
    (Real.le_sqrt (by positivity) (by linarith)).mpr ((le_max_right _ _).trans hparent)
  have hpower : Real.sqrt parent ≤ parent ^ θ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hparentone (by linarith)
  obtain ⟨J, stages, hcross⟩ := hprefix parent hparent₀ endTime hend
  let registries (j : ℤ) (hj : j ∈ J) : AnnularHeatHighInputRegistry (stages j hj) W :=
    Classical.choice ((stages j hj).exists_highInputRegistry (W := W) hr.1 hend.2)
  refine ⟨J, stages, registries, ?_⟩
  intro s hs x hstrain
  obtain ⟨j, hj, hjlo, hjhi, q, hq, henergy, hbefore, hroute⟩ := hcross s hs x hstrain
  refine ⟨j, hj, hjlo, hjhi, q, hq, henergy, hbefore, ?_⟩
  rcases hroute with hpay | ⟨v, hrecord⟩
  · exact Or.inl hpay
  · right
    have hscale : 0 < periodicDyadicScale j := periodicDyadicScale_pos j
    have hCpos : 0 < C := (by norm_num : (0 : ℝ) < 8).trans_le hC
    have hratio : 0 < C * Real.sqrt (periodicDyadicScale j) := by positivity
    have ha := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one hscale hq.1
    have hqend : q ≤ endTime := hq.2.trans hs.2
    have hqT : q < T := hqend.trans_lt hend.2
    have hband (k : WaveVector) (hk : k ∈ periodicDyadicBandModes j) :
        periodicDyadicScale j ≤ frequencyMagnitude k := (mem_periodicDyadicBandModes.mp hk).1.le
    have hbudget : (∫ t in Ioc (ownershipHeatWindowStart ν 1 δ δ (periodicDyadicScale j) r q) q,
        cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
      (hu.integral_gradientSquared_le_initial_budget hν (hr.1.trans ha.1) ha.2.1.le hqT).trans
        (le_add_of_nonneg_left zero_le_one)
    have hreset (P : Finset OwnershipInputPacketIndex)
        (hP : ∀ n ∈ ownershipInputClusterModes P, periodicDyadicScale j / 16 ≤ frequencyMagnitude n) :
        hu.ownershipInputClusterPower P r < annularHeatHighInputLevel (δ / 2) duration W := by
      apply htail P
      intro n hn
      have hRscale : R ≤ periodicDyadicScale j / 16 := by linarith
      exact hRscale.trans (hP n hn)
    exact ⟨v, hrecord, AnnularRecordedHeatInput.exists_highInputRecord hrecord (registries j hj) hscale hratio
      (half_pos hδ) hduration hW hr.1 ha.1 ha.2.1 hqT hqend hband hbudget hreset⟩

end NavierStokes
