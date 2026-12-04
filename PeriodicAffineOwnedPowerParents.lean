import PeriodicAffineOwnedPowerRegistry
import PeriodicAffineOwnedStrictParents

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 15000000 in
/-- Every charged affine subinterval either pays on that interval or
    selects a preassigned strict parent from the original reset. -/
theorem SolvesOn.exists_uniform_affineOwnedPower_parent_or_payment
    {T ν r duration E R L budget d C : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : r ∈ Ico 0 T)
    (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hbudget : 0 ≤ budget) (hd : 0 < d) (hC : 2 ≤ C) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ horizon < T, ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let floor := RecurrentBlockBandExit.heatInputFloor a
      let cutoff := C * a * Real.sqrt a
      let bound := 1 + 2 * Real.sqrt budget
      ∀ (M : ℝ), 1 ≤ M → M ≤ a → 4 * floor ≤ M →
      ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
        (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
        MapsTo (physicalTime scale r) (Icc 0 duration) (Icc 0 horizon) →
        ContinuousOn center (Icc 0 duration) →
        ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
        2 * d < |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale r M u center e Ψ τ| →
      d ^ 2 * (C * Real.sqrt a) ≤ 2 * budget *
        ∫ q in Ioc (physicalTime scale r t₀) (physicalTime scale r t₁),
          (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 ∨
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S.filter (fun k => frequencyMagnitude k < cutoff)).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        ((d / 2) / (2 * bound)) ^ 2 ≤
          affineBundleChargeSq hu (physicalTime scale r t₀) (physicalTime scale r t₁) P ∧
      ∃ second : Bool, ∃ Q ⊆ P,
        ((d / 2) / (2 * bound)) ^ 2 / 2 ≤
          affineBundleChargeSq hu (physicalTime scale r t₀) (physicalTime scale r t₁) Q ∧
      ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
        AffineStrictParentAtLevel hu r (physicalTime scale r t₁) level x ∧
        ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * cutoff := by
  let bound := 1 + 2 * Real.sqrt budget
  let charge := (d / 2) / (2 * bound)
  let W := 1 + (cellEnergy 0 u₀ / 2) / ν
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hcharge : 0 < charge := by dsimp only [charge]; positivity
  have hW : 0 < W := by have hE0 := cellEnergy_nonneg 0 u₀; dsimp only [W]; positivity
  obtain ⟨Λrecord, hΛrecord, hrecord⟩ := hu.exists_uniform_affineOwnedPower_recordedBundle_or_payment
    (L := L) hν.le hduration hE hR hbudget hd hC
  obtain ⟨level, hlevel, Λstrict, hΛstrict, hstrict⟩ :=
    hu.exists_uniform_strict_owned_charged_parents hr hcharge hW
  let Λ := max Λrecord Λstrict
  have hΛ : 1 ≤ Λ := hΛrecord.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro horizon hh scale hscale a floor cutoff bound' M hM hMscale hfloorM S hSzero
  have hrecordScale : Λrecord ≤ a := (le_max_left Λrecord Λstrict).trans hscale
  have hstrictScale : Λstrict ≤ a := (le_max_right Λrecord Λstrict).trans hscale
  have ha : 1 ≤ a := hΛ.trans hscale
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hsqrt1 : 1 ≤ Real.sqrt a := (Real.le_sqrt zero_le_one ha0.le).mpr (by simpa using ha)
  have hfactor : 2 ≤ C * Real.sqrt a := hC.trans (le_mul_of_one_le_right (by linarith) hsqrt1)
  have hMcut : M ≤ cutoff := by
    have h := mul_le_mul_of_nonneg_left hfactor ha0.le
    dsimp only [cutoff]
    nlinarith [hMscale]
  obtain ⟨J, hJ⟩ := hrecord horizon hh scale hrecordScale M hM hMscale hfloorM S hSzero
  have hbudgetGrad (start q : ℝ) (hrstart : r ≤ start) (hstartq : start < q) (hqh : q ≤ horizon) :
      (∫ t in Ioc start q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
    (hu.integral_gradientSquared_le_initial_budget hν (hr.1.trans hrstart) hstartq.le (hqh.trans_lt hh)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨events, hevents, hparents⟩ :=
    hstrict a hstrictScale horizon hh (ownershipInputUniverse J) hbudgetGrad
  refine ⟨J, events, hevents, ?_⟩
  intro center e Ψ hclock hc he hframe hdet geom energy t₀ ht₀ t₁ ht₁ htt hcross
  rcases hJ r center e Ψ hr.1 hclock hc he hframe hdet geom energy t₀ ht₀ t₁ ht₁ htt hcross with hpay | ⟨P, hP, hmass, hfreq⟩
  · exact Or.inl hpay
  · right
    have hstart : r ≤ physicalTime scale r t₀ := by
      dsimp only [physicalTime]
      linarith only [mul_nonneg (sq_nonneg (a⁻¹)) ht₀.1]
    have hhit : physicalTime scale r t₀ < physicalTime scale r t₁ := by
      dsimp only [physicalTime]
      linarith only [mul_lt_mul_of_pos_left htt (sq_pos_of_pos (inv_pos.mpr ha0))]
    have hU (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) :
        z.2.1 ∈ ownershipInputUniverse J ∧ z.2.2 ∈ ownershipInputUniverse J :=
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hP z hz).1),
        Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hP z hz).1)⟩
    have hcut (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) (second : Bool) :
        (ownershipInputPacketModes (if second then z.2.2 else z.2.1) ∩ annularCutoffModes cutoff).Nonempty := by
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
    obtain ⟨second, Q, hQP, hQfloor, hQmass, x, hx, hxQ, hparent, hxfreq⟩ :=
      hparents (physicalTime scale r t₀) (physicalTime scale r t₁) hstart hhit (hclock ht₁).2
        P cutoff hU (fun z hz => (hP z hz).2.2.2) hcut hmass
    exact ⟨P, hP, hmass, second, Q, hQP, hQmass, x, hx, hxQ, hparent, hxfreq⟩

end NavierStokes
