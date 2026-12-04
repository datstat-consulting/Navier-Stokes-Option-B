import PeriodicAffineHighTraceSplit
import PeriodicAffineUniformHighInputRecorded
import PeriodicAffineStrictTruncatedParents
import PeriodicHighLowEnergyBudget

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- A charged moving affine Fourier trace either pays in the physical
    source L² norm, or produces a charged strict parent below a fixed
    multiple of the paper's `scale^(3/2)` cutoff. -/
theorem SolvesOn.exists_uniform_powerCutoff_parent_or_sourcePayment
    {T ν r duration θ R E L budget d C : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : r ∈ Ico 0 T)
    (hduration : 0 ≤ duration) (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hbudget : 0 ≤ budget) (hd : 0 < d) (hC : 2 ≤ C) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ (horizon : ℝ) (hh : horizon < T),
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      let cutoff := C * a * Real.sqrt a
      let floor := RecurrentBlockBandExit.heatInputFloor a
      let bound := 1 + 2 * Real.sqrt budget
      ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
        (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
        (hclock : MapsTo (physicalTime scale r) (Icc 0 duration) (Icc 0 horizon)),
        ContinuousOn center (Icc 0 duration) →
        ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ (t : ℝ) (ht : t ∈ Icc 0 duration),
        2 * d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale r M u center e Ψ τ| →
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
  classical
  let bound := 1 + 2 * Real.sqrt budget
  let charge := (d / 2) / (2 * bound)
  let W := 1 + (cellEnergy 0 u₀ / 2) / ν
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hcharge : 0 < charge := by dsimp only [charge]; positivity
  have hW : 0 < W := by have hE0 := cellEnergy_nonneg 0 u₀; dsimp only [W]; positivity
  obtain ⟨Λrecord, hΛrecord, hrecord⟩ := hu.exists_uniform_affineHighInput_recordedBundle
    (L := L) hν.le hduration hE hR hbudget (show 0 < d / 2 by linarith)
  obtain ⟨level, hlevel, Λstrict, hΛstrict, hstrict⟩ :=
    hu.exists_uniform_strict_truncated_parents hr hcharge hW
  let Λ := max (max Λrecord Λstrict) (2 * R + 1)
  have hΛ : 1 ≤ Λ := hΛrecord.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro horizon hh scale hscale a M cutoff floor bound' S hSzero
  have hrecordScale : Λrecord ≤ a := ((le_max_left Λrecord Λstrict).trans (le_max_left _ _)).trans hscale
  have hstrictScale : Λstrict ≤ a := ((le_max_right Λrecord Λstrict).trans (le_max_left _ _)).trans hscale
  have ha : 1 ≤ a := hΛ.trans hscale
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hlarge : 2 * R < a := by
    have h := (le_max_right (max Λrecord Λstrict) (2 * R + 1)).trans hscale
    linarith
  have hM : 1 ≤ M := Real.one_le_rpow ha (by linarith)
  have hMscale : M ≤ a := (Real.rpow_le_rpow_of_exponent_le ha (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one a)
  have hsqrt : Real.sqrt a ≤ M := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have hfloorM : 4 * floor ≤ M := by
    have hsqrt0 := Real.sqrt_nonneg a
    dsimp only [floor, RecurrentBlockBandExit.heatInputFloor]
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt a := (Real.le_sqrt zero_le_one ha0.le).mpr (by simpa using ha)
  have hC0 : 0 ≤ C := by linarith
  have hfactor : 2 ≤ C * Real.sqrt a := hC.trans (le_mul_of_one_le_right hC0 hsqrt1)
  have htwice : 2 * a ≤ cutoff := by
    have h := mul_le_mul_of_nonneg_left hfactor ha0.le
    dsimp only [cutoff]
    nlinarith only [h]
  have hMcut : M ≤ cutoff := hMscale.trans (by linarith [htwice])
  let slow := S.filter (fun k => frequencyMagnitude k < cutoff)
  have hslowzero : (0 : WaveVector) ∉ slow := fun h => hSzero (Finset.mem_filter.mp h).1
  obtain ⟨J, hJ⟩ := hrecord horizon hh scale hrecordScale M hM hMscale hfloorM slow hslowzero
  have hbudgetGrad (q : ℝ) (hq : q ∈ Ioc r horizon) :
      (∫ t in Ioc r q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
    (hu.integral_gradientSquared_le_initial_budget hν hr.1 hq.1.le (hq.2.trans_lt hh)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨events, hevents, hparents⟩ :=
    hstrict a hstrictScale horizon hh (ownershipInputUniverse J) hbudgetGrad
  refine ⟨J, events, hevents, ?_⟩
  intro center e Ψ hclock hc he hframe hdet geom energy t ht hcross F hF
  have hclockT : MapsTo (physicalTime scale r) (Icc 0 duration) (Ico 0 T) :=
    fun q hq => ⟨(hclock hq).1, (hclock hq).2.trans_lt hh⟩
  rcases hu.affineTrace_lowCutoff_or_highSourcePayment hν.le scale ha hM hMscale hE hR hlarge hC hduration
      hr.1 S center e Ψ hclockT hc he hframe hdet geom energy ht hd hcross with hlow | hpay
  · right
    obtain ⟨P, hP, hmass⟩ := hJ r center e Ψ hr.1 hclock hc he hframe hdet geom energy t ht (by
      change 2 * (d / 2) < _
      linarith only [hlow])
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
    have hcut (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) (second : Bool) :
        (ownershipInputPacketModes (if second then z.2.2 else z.2.1) ∩ annularCutoffModes cutoff).Nonempty := by
      cases second
      · obtain ⟨k, hk⟩ := (hP z hz).2.1
        obtain ⟨hkPacket, hkM⟩ := Finset.mem_inter.mp hk
        obtain ⟨hk0, hkBound⟩ := mem_annularCutoffModes.mp hkM
        exact ⟨k, Finset.mem_inter.mpr ⟨hkPacket, mem_annularCutoffModes.mpr ⟨hk0, hkBound.trans hMcut⟩⟩⟩
      · obtain ⟨k, hk⟩ := (hP z hz).2.2.1
        obtain ⟨hkPacket, hkSlow⟩ := Finset.mem_inter.mp hk
        obtain ⟨hkS, hkBound⟩ := Finset.mem_filter.mp hkSlow
        exact ⟨k, Finset.mem_inter.mpr ⟨hkPacket,
          mem_annularCutoffModes.mpr ⟨fun h => hSzero (h ▸ hkS), hkBound.le⟩⟩⟩
    obtain ⟨second, Q, hQP, _, hQmass, x, hx, hcluster, hparent, hfreq⟩ :=
      hparents (physicalTime scale r t) ⟨hhit, (hclock ht).2⟩ P cutoff hU hhigh hcut hmass
    exact ⟨P, hP, hmass, second, Q, hQP, hQmass, x, hx, hcluster, hparent, hfreq⟩
  · exact Or.inl hpay

end NavierStokes
