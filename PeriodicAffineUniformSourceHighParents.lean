import PeriodicAffineUniformHighInputParents
import PeriodicAffineMovingUniformHorizon

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 9000000 in
/-- The root-uniform source cutoff and high-input packet selection provide
    preassigned above-floor parents for every moving source crossing. -/
theorem SolvesOn.exists_uniform_affineSource_highParents
    {T ν t₀ duration θ R E L budget d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht₀ : t₀ ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hbudget : 0 ≤ budget) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∀ horizon < T, ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      let floor := RecurrentBlockBandExit.heatInputFloor a
      let bound := 1 + 2 * Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ d ∧
      ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ origin : ℝ, 0 ≤ origin →
      ∃ events : Finset FloorTaylorEvent,
        (∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 horizon) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t ∈ Icc 0 duration,
        2 * d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ τ| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        ((d / 2) / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) P ∧
      ∃ second : Bool, ∃ Q ⊆ P,
        ((d / 2) / (2 * bound)) ^ 2 / 4 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) Q ∧
        ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  have hhalf : 0 < d / 2 := by linarith
  obtain ⟨Λcut, hΛcut, hcutoff⟩ := hu.exists_recurrent_affineMoving_cutoff_uniform_horizon
    (R := R) (r := 0) (s := duration) hν hmean ht₀ hduration hθ₁ hθ₂ hE hL hd
  obtain ⟨Λparents, hΛparents, hparents⟩ := hu.exists_uniform_affineHighInput_recordedParents
    (L := L) hν hduration hE hR hbudget hhalf
  let Λ := max Λcut Λparents
  have hΛ : 1 ≤ Λ := hΛcut.trans (le_max_left _ _)
  refine ⟨Λ, hΛ, ?_⟩
  intro horizon hh
  obtain ⟨S, hS, hcut⟩ := hcutoff horizon hh
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M floor bound
  have hscaleCut : Λcut ≤ a := (le_max_left Λcut Λparents).trans hscale
  have hscaleParents : Λparents ≤ a := (le_max_right Λcut Λparents).trans hscale
  have ha : 1 ≤ a := hΛ.trans hscale
  have hM : 1 ≤ M := Real.one_le_rpow ha (by linarith)
  have hMscale : M ≤ a := (Real.rpow_le_rpow_of_exponent_le ha (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one a)
  have hsqrt : Real.sqrt a ≤ M := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have hfloorM : 4 * floor ≤ M := by
    have hsqrt0 := Real.sqrt_nonneg a
    dsimp only [floor, RecurrentBlockBandExit.heatInputFloor]
    linarith
  obtain ⟨hreset, happrox⟩ := hcut scale hscaleCut
  obtain ⟨J, hJ⟩ := hparents horizon hh scale hscaleParents M hM hMscale hfloorM S hS
  refine ⟨hreset, J, ?_⟩
  intro origin horigin
  obtain ⟨events, hevents, hparent⟩ := hJ origin horigin
  refine ⟨events, hevents, ?_⟩
  intro center e Ψ hclock hflow hframe hdet geom energy t ht hcross
  have hc : ContinuousOn center (Icc 0 duration) := fun q hq => (hflow q hq).1.continuousWithinAt
  have he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) :=
    fun q hq => (hflow q hq).2.continuousWithinAt
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := geom.support
  have herror := happrox origin hclock center e hflow hframe Ψ K hK hsmooth hsupp hΨ hDΨ
    geom.core geom.testBound t ht
  let F := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ τ
  let G := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ
  have htriangle : |F| ≤ |F - G| + |G| := by
    calc
      |F| = |(F - G) + G| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  have hFourier : 2 * (d / 2) < |G| := by
    change |F - G| ≤ d at herror
    change 2 * d < |F| at hcross
    linarith
  exact hparent center e Ψ hclock hc he hframe hdet geom energy t ht hFourier

end NavierStokes
