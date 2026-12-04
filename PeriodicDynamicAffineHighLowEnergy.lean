import PeriodicDynamicAffineSubsetEnergy
import PeriodicHighLowEnergyBudget

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- Exact high/low bundles with a source bound fixed by the common
    integrated test-energy budget. -/
theorem SolvesOn.exists_recurrent_dynamicAffine_highLow_energy
    {T ν t₀ duration θ R E L d budget : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht₀ : t₀ ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 < d) (hbudget : 0 ≤ budget) :
    ∃ Λ ≥ (1 : ℝ), ∀ b < T, ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      let bound := 1 + Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ d ∧
      ∀ origin : ℝ, 0 ≤ origin → ∀ floor : ℝ,
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events highEvents : Finset FloorTaylorEvent,
      (∀ x ∈ highEvents, ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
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
            (d / (2 * bound)) ^ 2 ≤
              (∑ z ∈ P, ‖∫ q in Ioc origin (physicalTime scale origin t),
                ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin t) z q,
                  normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) ∧
            (∃ x ∈ events, x.1 = recurrentOwnershipInputs P ∧
              AffineGlobalParent hu origin (physicalTime scale origin t) x) ∧
            ((∃ second : Bool, ∃ Q ⊆ P,
              (d / (2 * bound)) ^ 2 / 4 ≤ ∑ z ∈ Q, ‖∫ q in Ioc origin (physicalTime scale origin t),
                ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin t) z q,
                  normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2 ∧
              ∃ x ∈ highEvents, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
                AffineGlobalParent hu origin (physicalTime scale origin t) x) ∨
             (∃ Q ⊆ P,
              (∀ z ∈ Q, ¬ ownershipInputPacketAboveFloor floor z.2.1 ∧
                ¬ ownershipInputPacketAboveFloor floor z.2.2) ∧
              (d / (2 * bound)) ^ 2 / 2 ≤ ∑ z ∈ Q, ‖∫ q in Ioc origin (physicalTime scale origin t),
                ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin t) z q,
                  normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2)) := by
  classical
  obtain ⟨Λ, hΛ, hprefix⟩ := hu.exists_recurrent_dynamicAffine_subset_energy
    hν hmean ht₀ hduration hθ₁ hθ₂ hE hR hL hd hbudget
  refine ⟨Λ, hΛ, ?_⟩
  intro b hb
  obtain ⟨S, hS, hstage⟩ := hprefix b hb
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M bound
  obtain ⟨hreset, hstage'⟩ := hstage scale hscale
  refine ⟨hreset, ?_⟩
  intro origin horigin floor
  obtain ⟨J, events, hparents⟩ := hstage' origin horigin
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hcharge : 0 < d / (2 * bound) := div_pos hd (mul_pos (by norm_num) hbound)
  obtain ⟨highEvents, hhighEvents, hsplit⟩ := hu.exists_energyBounded_highParent_or_lowPair_charge
    (floor := floor) hν horigin hb hcharge (ownershipInputUniverse J)
  refine ⟨J, events, highEvents, hhighEvents, ?_⟩
  intro center e hclock hflow hframe hdet ι labels Ψ hgeometry henergy active i hi t ht hbad
  obtain ⟨P, hPne, hP, hmass, x, hx, hcluster, hglobal⟩ :=
    hparents center e hclock hflow hframe hdet ι labels Ψ hgeometry henergy active i hi t ht hbad
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hbad
      linarith
    · exact h
  have hscale0 : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hscale)
  have hphysical : origin < physicalTime scale origin t := by
    dsimp only [physicalTime]
    have h := mul_pos (sq_pos_of_pos (inv_pos.mpr hscale0)) htpos
    linarith
  have hU (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) :
      z.2.1 ∈ ownershipInputUniverse J ∧ z.2.2 ∈ ownershipInputUniverse J :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hP z hz).1),
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hP z hz).1)⟩
  exact ⟨P, hPne, hP, hmass, ⟨x, hx, hcluster, hglobal⟩,
    hsplit (physicalTime scale origin t) ⟨hphysical, (hclock ht).2⟩ P hU hmass⟩

end NavierStokes
