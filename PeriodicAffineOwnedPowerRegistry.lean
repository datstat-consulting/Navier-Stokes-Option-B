import PeriodicAffineOwnedHighInputRegistry
import PeriodicAffineHighOwnedTraceSplit

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- A charged subinterval either pays in squared gradient energy on that
    interval or produces a recorded above-floor bundle below the power cutoff. -/
theorem SolvesOn.exists_uniform_affineOwnedPower_recordedBundle_or_payment
    {T ν duration E R L budget d C : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hbudget : 0 ≤ budget) (hd : 0 < d) (hC : 2 ≤ C) :
    ∃ Λ ≥ (1 : ℝ), ∀ horizon < T, ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let floor := RecurrentBlockBandExit.heatInputFloor a
      let cutoff := C * a * Real.sqrt a
      let bound := 1 + 2 * Real.sqrt budget
      ∀ (M : ℝ), 1 ≤ M → M ≤ a → 4 * floor ≤ M →
      ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
      ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ (origin : ℝ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
        0 ≤ origin →
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 horizon) →
        ContinuousOn center (Icc 0 duration) →
        ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
        2 * d < |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| →
      d ^ 2 * (C * Real.sqrt a) ≤ 2 * budget *
        ∫ q in Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁),
          (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 ∨
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S.filter (fun k => frequencyMagnitude k < cutoff)).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        ((d / 2) / (2 * bound)) ^ 2 ≤
          affineBundleChargeSq hu (physicalTime scale origin t₀) (physicalTime scale origin t₁) P ∧
        ∀ z ∈ P, ∀ second : Bool, ∀ n ∈ ownershipInputPacketModes (if second then z.2.2 else z.2.1),
          frequencyMagnitude n ≤ 4 * cutoff := by
  obtain ⟨Λrecord, hΛrecord, hrecord⟩ := hu.exists_uniform_affineOwnedHighInput_recordedBundle
    (L := L) hν hduration hE hR hbudget (show 0 < d / 2 by linarith)
  let Λ := max Λrecord (2 * R + 1)
  have hΛ : 1 ≤ Λ := hΛrecord.trans (le_max_left _ _)
  refine ⟨Λ, hΛ, ?_⟩
  intro horizon hh scale hscale a floor cutoff bound M hM hMscale hfloorM S hSzero
  have hrecordScale : Λrecord ≤ a := (le_max_left Λrecord (2 * R + 1)).trans hscale
  have ha : 1 ≤ a := hΛ.trans hscale
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hlarge : 2 * R < a := by
    have h := (le_max_right Λrecord (2 * R + 1)).trans hscale
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt a := (Real.le_sqrt zero_le_one ha0.le).mpr (by simpa using ha)
  have hfactor : 2 ≤ C * Real.sqrt a := hC.trans (le_mul_of_one_le_right (by linarith) hsqrt1)
  have hMcut : M ≤ cutoff := by
    have h := mul_le_mul_of_nonneg_left hfactor ha0.le
    dsimp only [cutoff]
    nlinarith [hMscale]
  let slow := S.filter (fun k => frequencyMagnitude k < cutoff)
  have hslowzero : (0 : WaveVector) ∉ slow := fun h => hSzero (Finset.mem_filter.mp h).1
  obtain ⟨J, hJ⟩ := hrecord horizon hh scale hrecordScale M hM hMscale hfloorM slow hslowzero
  refine ⟨J, ?_⟩
  intro origin center e Ψ horigin hclock hc he hframe hdet geom energy t₀ ht₀ t₁ ht₁ htt hcross
  have hclockT : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T) :=
    fun q hq => ⟨(hclock hq).1, (hclock hq).2.trans_lt hh⟩
  rcases hu.affineTrace_lowCutoff_or_owned_gradient_payment hν scale ha hM hMscale hE hR hlarge hC hduration
      horigin S center e Ψ hclockT hc he hframe hdet geom energy ht₀ ht₁ htt hd hcross with hlow | hpay
  · right
    obtain ⟨P, hP, hmass⟩ := hJ origin center e Ψ horigin hclock hc he hframe hdet geom energy t₀ ht₀ t₁ ht₁ htt (by
      change 2 * (d / 2) < _
      linarith only [hlow])
    refine ⟨P, hP, hmass, ?_⟩
    intro z hz second n hn
    apply ownershipInputPacket_frequency_le_of_cutoff_overlap _ hn
    cases second with
    | false =>
      obtain ⟨k, hk⟩ := (hP z hz).2.1
      exact ⟨k, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk).1,
        mem_annularCutoffModes.mpr ⟨(mem_annularCutoffModes.mp (Finset.mem_inter.mp hk).2).1,
          (mem_annularCutoffModes.mp (Finset.mem_inter.mp hk).2).2.trans hMcut⟩⟩⟩
    | true =>
      obtain ⟨k, hk⟩ := (hP z hz).2.2.1
      have hk' := Finset.mem_filter.mp (Finset.mem_inter.mp hk).2
      exact ⟨k, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk).1,
        mem_annularCutoffModes.mpr ⟨fun h => hSzero (h ▸ hk'.1), hk'.2.le⟩⟩⟩
  · exact Or.inl hpay

end NavierStokes
