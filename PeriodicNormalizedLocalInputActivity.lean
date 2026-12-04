import PeriodicLocalizedInputActivity
import DissipationScaling

open MeasureTheory Set

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5900000 in
/-- A normalized collar-work bound of order 1/scale gives an activity
    frontier of order scale on the same parabolically short prefix. -/
theorem SolvesOn.exists_registered_parent_of_normalized_localized_signed_work
    {T ν reset horizon level floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hreset : reset ∈ Ico 0 T)
    (hhorizon : horizon < T) (hlevel : 0 < level) (U : Finset OwnershipInputPacketIndex)
    (hresetEnergy : cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level) :
    ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ U.card ∧
      ∀ {r s scale origin charge duration cap M R : ℝ}, reset ≤ r → r < s → s ≤ horizon →
      0 < scale → 0 < charge → 0 < duration → 0 < cap → scale ^ 2 * (s - r) ≤ duration →
      level ≤ scale * (charge / (2 * cap * duration)) → 1 ≤ R → floor ≤ M / 16 →
      ∀ (work : ℝ → ℝ) (H : Bool → ℝ → Finset OwnershipInputPacketIndex),
      let a := normalizedTime scale origin r
      let b := normalizedTime scale origin s
      let clock := physicalTime scale origin
      IntegrableOn work (Ioc a b) →
      (∀ τ ∈ Ioo a b, ∀ j, H j τ ⊆ U ∧ ∀ n ∈ ownershipInputClusterModes (H j τ),
        M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) →
      (∀ τ ∈ Ioo a b, |work τ| ≤ (scale⁻¹ * cap) *
        (Real.sqrt (hu.ownershipInputClusterPower (H false τ) (clock τ)) *
          Real.sqrt (hu.ownershipInputClusterPower (H true τ) (clock τ)))) →
      charge ≤ |∫ τ in Ioc a b, work τ| →
      ∃ τ ∈ Ioo a b, ∃ j : Bool, ∃ v ∈ Ioc reset (clock τ),
        (H j τ, v) ∈ events ∧
        AffineStrictParentAtLevel hu reset s level (H j τ, v) ∧
        HeatInputVelocityParent u reset v R level (H j τ) := by
  obtain ⟨events, hCard, hFind⟩ :=
    hu.exists_registered_parent_of_localized_signed_work (floor := floor) hreset hhorizon hlevel U hresetEnergy
  refine ⟨events, hCard, ?_⟩
  intro r s scale origin charge duration cap M R hr hrs hs hscale hcharge hdur hcap hwidth hfront hR hfloor
    work H a b clock hwork hLabels hPoint hCharge
  let normTime := normalizedTime scale origin
  let pullWork (x : ℝ) := scale ^ 2 * work (normTime x)
  let pullH (j : Bool) (x : ℝ) := H j (normTime x)
  have hmono : StrictMono normTime := fun _ _ h =>
    mul_lt_mul_of_pos_left (sub_lt_sub_right h origin) (sq_pos_of_pos hscale)
  have hab : a ≤ b := (hmono hrs).le
  have hInv (τ : ℝ) : normTime (clock τ) = τ := by
    dsimp only [normTime, clock, normalizedTime, physicalTime]
    field_simp [hscale.ne'] <;> ring
  have hW : IntervalIntegrable work volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hwork
  have hComp : IntervalIntegrable (fun x => work (normTime x)) volume r s := by
    have h := (hW.comp_mul_left (c := scale ^ 2)).comp_add_right (-origin)
    have ha : a / scale ^ 2 - (-origin) = r := by
      dsimp only [a, normalizedTime]
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hscale.ne')]
      ring
    have hb : b / scale ^ 2 - (-origin) = s := by
      dsimp only [b, normalizedTime]
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hscale.ne')]
      ring
    rw [ha, hb] at h
    simpa only [normTime, normalizedTime, sub_eq_add_neg, mul_comm (scale ^ 2)] using h
  have hInt : IntegrableOn pullWork (Ioc r s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs.le).mp (hComp.const_mul _)
  have hWidth : s - r ≤ duration / scale ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hscale)).mpr (by simpa only [mul_comm] using hwidth)
  have hDuration : 0 < duration / scale ^ 2 := div_pos hdur (sq_pos_of_pos hscale)
  have hFrontEq : charge / (2 * (scale * cap) * (duration / scale ^ 2)) =
      scale * (charge / (2 * cap * duration)) := by
    field_simp [hscale.ne', hcap.ne', hdur.ne']
    <;> ring
  have hClock (x : ℝ) : clock (normTime x) = x := physicalTime_normalizedTime hscale.ne' origin x
  have hEq : (∫ x in Ioc r s, pullWork x) = ∫ τ in Ioc a b, work τ := by
    rw [← intervalIntegral.integral_of_le hrs.le, ← intervalIntegral.integral_of_le hab]
    change (∫ x in r..s, scale ^ 2 * work (normTime x)) = _
    rw [intervalIntegral.integral_const_mul, ← intervalIntegral_comp_physicalTime hscale.ne' origin r s]
    change (∫ τ in a..b, work (normTime (clock τ))) = ∫ τ in a..b, work τ
    simp only [hInv]
  have hImage (x : ℝ) (hx : x ∈ Ioo r s) : normTime x ∈ Ioo a b := ⟨hmono hx.1, hmono hx.2⟩
  have hPullLabel (x : ℝ) (hx : x ∈ Ioo r s) (j : Bool) :
      pullH j x ⊆ U ∧ ∀ n ∈ ownershipInputClusterModes (pullH j x),
        M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R :=
    hLabels _ (hImage x hx) _
  have hPullPoint (x : ℝ) (hx : x ∈ Ioo r s) :
      |pullWork x| ≤ (scale * cap) * (Real.sqrt (hu.ownershipInputClusterPower (pullH false x) x) *
        Real.sqrt (hu.ownershipInputClusterPower (pullH true x) x)) := by
    have hh := hPoint (normTime x) (hImage x hx)
    rw [hClock] at hh
    rw [show pullWork x = scale ^ 2 * work (normTime x) from rfl, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
    change scale ^ 2 * (scale⁻¹ * cap * _) = (scale * cap) * _
    field_simp [hscale.ne']
    <;> ring
  have hPullCharge : charge ≤ |∫ x in Ioc r s, pullWork x| := hEq.symm ▸ hCharge
  obtain ⟨x, hx, j, v, hv, hEvent, hStrict, hParent⟩ :=
    hFind hr hrs hs hcharge hDuration (mul_pos hscale hcap) hWidth (hfront.trans_eq hFrontEq.symm)
      hR hfloor pullWork pullH hInt hPullLabel hPullPoint hPullCharge
  exact ⟨normTime x, hImage x hx, j, v, by simpa only [hClock] using hv, hEvent, hStrict, hParent⟩

#print axioms SolvesOn.exists_registered_parent_of_normalized_localized_signed_work

end NavierStokes
