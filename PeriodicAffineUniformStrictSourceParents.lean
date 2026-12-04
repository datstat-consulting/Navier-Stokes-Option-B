import PeriodicAffineStrictChargedParents
import PeriodicAffineUniformHighInputRecorded
import PeriodicAffineMovingUniformHorizon
import PeriodicHighLowEnergyBudget

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- After a fixed regular reset, a moving source crossing has a charged
    above-floor first-crossing parent strictly later than the reset. Both
    the activity level and root threshold precede the regular prefix. -/
theorem SolvesOn.exists_uniform_affineSource_strictHighParents
    {T ν r duration θ R E L budget d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hbudget : 0 ≤ budget) (hd : 0 < d) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ horizon < T,
      ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      let floor := RecurrentBlockBandExit.heatInputFloor a
      let bound := 1 + 2 * Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d ∧
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
        (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
        MapsTo (physicalTime scale r) (Icc 0 duration) (Icc 0 horizon) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale r t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t ∈ Icc 0 duration,
        2 * d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale r M u center e Ψ τ| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        ((d / 2) / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu r (physicalTime scale r t) P ∧
      ∃ second : Bool, ∃ Q ⊆ P,
        ((d / 2) / (2 * bound)) ^ 2 / 2 ≤ affineBundleChargeSq hu r (physicalTime scale r t) Q ∧
        ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineStrictParentAtLevel hu r (physicalTime scale r t) level x := by
  let bound := 1 + 2 * Real.sqrt budget
  let charge := (d / 2) / (2 * bound)
  let W := 1 + (cellEnergy 0 u₀ / 2) / ν
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hcharge : 0 < charge := by dsimp only [charge]; positivity
  have hW : 0 < W := by
    have hE0 := cellEnergy_nonneg 0 u₀
    dsimp only [W]
    positivity
  obtain ⟨Λcut, hΛcut, hcutoff⟩ := hu.exists_recurrent_affineMoving_cutoff_uniform_horizon
    (R := R) (r := 0) (s := duration) hν hmean hr hduration hθ₁ hθ₂ hE hL hd
  obtain ⟨Λrecord, hΛrecord, hrecord⟩ := hu.exists_uniform_affineHighInput_recordedBundle
    (L := L) hν.le hduration hE hR hbudget (show 0 < d / 2 by linarith)
  obtain ⟨level, hlevel, Λstrict, hΛstrict, hstrict⟩ :=
    hu.exists_uniform_strict_charged_highParents hr hcharge hW
  let Λ := max Λcut (max Λrecord Λstrict)
  have hΛ : 1 ≤ Λ := hΛcut.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro horizon hh
  obtain ⟨S, hS, hcut⟩ := hcutoff horizon hh
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M floor bound'
  have hscaleCut : Λcut ≤ a := (le_max_left Λcut (max Λrecord Λstrict)).trans hscale
  have hscaleRecord : Λrecord ≤ a := ((le_max_left Λrecord Λstrict).trans
    (le_max_right Λcut (max Λrecord Λstrict))).trans hscale
  have hscaleStrict : Λstrict ≤ a := ((le_max_right Λrecord Λstrict).trans
    (le_max_right Λcut (max Λrecord Λstrict))).trans hscale
  have ha : 1 ≤ a := hΛ.trans hscale
  have ha0 : 0 < a := zero_lt_one.trans_le ha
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
  obtain ⟨J, hJ⟩ := hrecord horizon hh scale hscaleRecord M hM hMscale hfloorM S hS
  have hbudgetGrad (q : ℝ) (hq : q ∈ Ioc r horizon) :
      (∫ t in Ioc r q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
    (hu.integral_gradientSquared_le_initial_budget hν hr.1 hq.1.le (hq.2.trans_lt hh)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨events, hevents, hparents⟩ := hstrict a hscaleStrict horizon hh (ownershipInputUniverse J) hbudgetGrad
  refine ⟨hreset, J, events, hevents, ?_⟩
  intro center e Ψ hclock hflow hframe hdet geom energy t ht hcross
  have hc : ContinuousOn center (Icc 0 duration) := fun q hq => (hflow q hq).1.continuousWithinAt
  have he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) :=
    fun q hq => (hflow q hq).2.continuousWithinAt
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := geom.support
  have herror := happrox r hclock center e hflow hframe Ψ K hK hsmooth hsupp hΨ hDΨ
    geom.core geom.testBound t ht
  let F := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale r M u center e Ψ τ
  let G := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale r M u center e Ψ τ
  have htriangle : |F| ≤ |F - G| + |G| := by
    calc
      |F| = |(F - G) + G| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  have hFourier : 2 * (d / 2) < |G| := by
    change |F - G| ≤ d at herror
    change 2 * d < |F| at hcross
    linarith
  obtain ⟨P, hP, hmass⟩ := hJ r center e Ψ hr.1 hclock hc he hframe hdet geom energy t ht hFourier
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hcross
      linarith
    · exact h
  have hhit : r < physicalTime scale r t := by
    dsimp only [physicalTime]
    have h := mul_pos (sq_pos_of_pos (inv_pos.mpr ha0)) ht0
    linarith
  have hU (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) :
      z.2.1 ∈ ownershipInputUniverse J ∧ z.2.2 ∈ ownershipInputUniverse J :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hP z hz).1),
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hP z hz).1)⟩
  have hhigh (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) :
      ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2 :=
    (hP z hz).2.2.2
  obtain ⟨second, Q, hQP, _, hQmass, x, hx, hcluster, hparent⟩ :=
    hparents (physicalTime scale r t) ⟨hhit, (hclock ht).2⟩ P hU hhigh hmass
  exact ⟨P, hP, hmass, second, Q, hQP, hQmass, x, hx, hcluster, hparent⟩

end NavierStokes
