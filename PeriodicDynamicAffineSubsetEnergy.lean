import PeriodicAffineSubsetUniformHorizon
import PeriodicDynamicAffineAutomaticSource
import PeriodicAffineTestEnergyControl

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- A common integrated test-energy budget supplies a source bound fixed
    before the regular prefix and the moving tests are chosen. -/
theorem SolvesOn.exists_recurrent_dynamicAffine_subset_energy
    {T ν t₀ duration θ R E L d budget : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht₀ : t₀ ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 < d) (hbudget : 0 ≤ budget) :
    ∃ Λ ≥ (1 : ℝ), ∀ b < T, ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ d ∧
      ∀ origin : ℝ, 0 ≤ origin →
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 b) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space),
        (∀ active i, i ∈ labels → MovingAffineTestGeometry duration R L e (Ψ active i)) →
        (∀ active i, i ∈ labels → MovingAffineIntegratedEnergy duration E R budget (Ψ active i)) →
        ∀ active i, i ∈ labels → ∀ t ∈ Icc 0 duration,
          2 * d < |∫ τ in (0 : ℝ)..t,
            parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ active i) τ| →
          ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
            (∀ z ∈ P, z.2 ∈ J ∧
              (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
              (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
            (d / (2 * (1 + Real.sqrt budget))) ^ 2 ≤
              (∑ z ∈ P, ‖∫ q in Ioc origin (physicalTime scale origin t),
                ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin t) z q,
                  normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) ∧
            ∃ x ∈ events, x.1 = recurrentOwnershipInputs P ∧
              AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  obtain ⟨Λ₀, hΛ₀, hprefix⟩ := hu.exists_recurrent_affineMoving_subset_uniform_horizon
    hν hmean ht₀ hduration hθ₁ hθ₂ hE hL hd
  let Λ := max Λ₀ (2 * R + 1)
  have hΛ : 1 ≤ Λ := hΛ₀.trans (le_max_left _ _)
  refine ⟨Λ, hΛ, ?_⟩
  intro b hb
  obtain ⟨S, hS, hstage⟩ := hprefix b hb
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M
  have hscale₀ : Λ₀ ≤ (scale : ℝ) := (le_max_left _ _).trans hscale
  obtain ⟨hreset, hstage'⟩ := hstage scale hscale₀
  refine ⟨hreset, ?_⟩
  intro origin horigin
  let bound := 1 + Real.sqrt budget
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  obtain ⟨J, events, hparents⟩ := hstage' origin horigin bound hbound
  refine ⟨J, events, ?_⟩
  intro center e hclock hflow hframe hdet ι labels Ψ hgeometry henergy active i hi t ht hbad
  have ha : 1 ≤ a := hΛ.trans hscale
  have hM : 1 ≤ M := Real.one_le_rpow ha (by linarith)
  have hMscale : M ≤ a := (Real.rpow_le_rpow_of_exponent_le ha (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one a)
  have hlarge : 2 * R < a := by
    have h := (le_max_right Λ₀ (2 * R + 1)).trans hscale
    linarith
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := (hgeometry active i hi).support
  have hsupp' : ∃ K : Set Space, IsCompact K ∧ ∀ q ∈ Icc 0 duration,
      ContDiff ℝ 1 (Ψ active i q) ∧ tsupport (Ψ active i q) ⊆ K :=
    ⟨K, hK, fun q hq => ⟨hsmooth q hq, hsupp q hq⟩⟩
  have hbound' (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e (Ψ active i) q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t))) :
      ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
        affineMovingResidualPhysicalTest scale origin M S center e (Ψ active i) q)‖ ≤ bound := by
    have hs := norm_sq_affineMovingResidualPhysicalTest_le_integrated_energy scale ha hM hMscale hE hR hlarge S hS
      center e (Ψ active i) hframe hdet hsupp' (hgeometry active i hi).core ht
      ((henergy active i hi).prefix_integrable hduration ht) hg
    have hbudget' := (henergy active i hi).prefix_le hduration ht
    have hnorm := Real.sqrt_le_sqrt (hs.trans hbudget')
    rw [Real.sqrt_sq (norm_nonneg _)] at hnorm
    exact hnorm.trans (le_add_of_nonneg_left (by norm_num))
  exact hparents center e hclock hflow hframe (Ψ active i) K hK hsmooth hsupp hΨ hDΨ
    (hgeometry active i hi).core (hgeometry active i hi).testBound t ht hbound' hbad

end NavierStokes
