import PeriodicAffinePowerCutoffParents
import PeriodicAffineMovingUniformHorizon

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- A charged continuum affine source has either a strict parent below the
    power cutoff or a high-input physical source L² payment. The reset
    threshold and activity level precede the regular prefix. -/
theorem SolvesOn.exists_uniform_affineSource_powerCutoff_parent_or_sourcePayment
    {T ν r duration θ R E L budget d C : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hbudget : 0 ≤ budget) (hd : 0 < d) (hC : 2 ≤ C) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ (horizon : ℝ) (hh : horizon < T),
      ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      let cutoff := C * a * Real.sqrt a
      let floor := RecurrentBlockBandExit.heatInputFloor a
      let bound := 1 + 2 * Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d ∧
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
        (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
        (hclock : MapsTo (physicalTime scale r) (Icc 0 duration) (Icc 0 horizon)),
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale r t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ (t : ℝ) (ht : t ∈ Icc 0 duration),
        3 * d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale r M u center e Ψ τ| →
      let F := normalizedFourierSourceAt hu zero_lt_one 0
      let hF := hu.memLp_physicalPeriodicSource hr.1 ((hclock ht).2.trans_lt hh)
      d ^ 2 * (C * Real.sqrt a) ≤ 2 * budget * ‖hF.toLp F‖ ^ 2 ∨
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S.filter (fun k => frequencyMagnitude k < cutoff)).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        ((d / 2) / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu r (physicalTime scale r t) P ∧
      ∃ second : Bool, ∃ Q ⊆ P,
        ((d / 2) / (2 * bound)) ^ 2 / 2 ≤ affineBundleChargeSq hu r (physicalTime scale r t) Q ∧
        ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineStrictParentAtLevel hu r (physicalTime scale r t) level x ∧
          ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * cutoff := by
  obtain ⟨Λcut, hΛcut, hcut⟩ := hu.exists_recurrent_affineMoving_cutoff_uniform_horizon
    (R := R) (r := 0) (s := duration) hν hmean hr hduration hθ₁ hθ₂ hE hL hd
  obtain ⟨level, hlevel, Λpower, hΛpower, hpower⟩ :=
    hu.exists_uniform_powerCutoff_parent_or_sourcePayment hν hr hduration hθ₁ hθ₂ hE hR hbudget hd hC
  let Λ := max Λcut Λpower
  have hΛ : 1 ≤ Λ := hΛcut.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro horizon hh
  obtain ⟨S, hS, hstage⟩ := hcut horizon hh
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M cutoff floor bound
  have hcutScale : Λcut ≤ a := (le_max_left Λcut Λpower).trans hscale
  have hpowerScale : Λpower ≤ a := (le_max_right Λcut Λpower).trans hscale
  obtain ⟨hreset, happrox⟩ := hstage scale hcutScale
  refine ⟨hreset, ?_⟩
  obtain ⟨J, events, hevents, hparents⟩ := hpower horizon hh scale hpowerScale S hS
  refine ⟨J, events, hevents, ?_⟩
  intro center e Ψ hclock hflow hframe hdet geom energy t ht hcross F hF
  have hc : ContinuousOn center (Icc 0 duration) := fun q hq => (hflow q hq).1.continuousWithinAt
  have he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) :=
    fun q hq => (hflow q hq).2.continuousWithinAt
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := geom.support
  have herror := happrox r hclock center e hflow hframe Ψ K hK hsmooth hsupp hΨ hDΨ
    geom.core geom.testBound t ht
  let Ftrace := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale r M u center e Ψ τ
  let Gtrace := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale r M u center e Ψ τ
  have htriangle : |Ftrace| ≤ |Ftrace - Gtrace| + |Gtrace| := by
    calc
      |Ftrace| = |(Ftrace - Gtrace) + Gtrace| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  have hfourier : 2 * d < |Gtrace| := by
    change |Ftrace - Gtrace| ≤ d at herror
    change 3 * d < |Ftrace| at hcross
    linarith
  exact hparents center e Ψ hclock hc he hframe hdet geom energy t ht hfourier

end NavierStokes
