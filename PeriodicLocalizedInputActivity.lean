import PeriodicAffineLocalClusterFirstHit

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

/-- A charged signed work with local input power bounds reaches its
    balanced frontier at a time strictly inside the same prefix. The
    coefficient lists defining the powers may vary with the time. -/
theorem exists_localized_input_power_of_signed_work
    {r s charge duration cap : ℝ} (hcharge : 0 < charge) (hdur : 0 < duration)
    (hcap : 0 < cap) (hrs : r < s) (hwidth : s - r ≤ duration)
    (work power₀ power₁ : ℝ → ℝ) (hInt : IntegrableOn work (Ioc r s))
    (hpoint : ∀ τ ∈ Ioo r s, |work τ| ≤ cap * (Real.sqrt (power₀ τ) * Real.sqrt (power₁ τ)))
    (hwork : charge ≤ |∫ τ in Ioc r s, work τ|) :
    ∃ τ ∈ Ioo r s,
      charge / (2 * cap * duration) ≤ power₀ τ ∨ charge / (2 * cap * duration) ≤ power₁ τ := by
  let d := charge / (2 * cap * duration)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  by_contra! hlow
  have hp (τ : ℝ) (hτ : τ ∈ Ioo r s) : |work τ| ≤ cap * d := by
    obtain ⟨h₀, h₁⟩ := hlow τ hτ
    refine (hpoint τ hτ).trans (mul_le_mul_of_nonneg_left ?_ hcap.le)
    exact (mul_le_mul (Real.sqrt_le_sqrt h₀.le) (Real.sqrt_le_sqrt h₁.le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hd)
  have hAbsInt : IntegrableOn (fun τ => |work τ|) (Ioc r s) := hInt.abs
  have hInt' : IntegrableOn (fun τ => |work τ|) (Ioo r s) :=
    hAbsInt.mono_set (fun _ hτ => ⟨hτ.1, hτ.2.le⟩)
  have hbound : |∫ τ in Ioc r s, work τ| ≤ charge / 2 := by
    calc
      _ ≤ ∫ τ in Ioc r s, |work τ| := abs_integral_le_integral_abs
      _ = ∫ τ in Ioo r s, |work τ| := integral_Ioc_eq_integral_Ioo
      _ ≤ ∫ _ : ℝ in Ioo r s, cap * d := setIntegral_mono_on hInt' (integrable_const _)
        measurableSet_Ioo hp
      _ = cap * d * (s - r) := by
        rw [← integral_Ioc_eq_integral_Ioo, setIntegral_const, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hrs.le), smul_eq_mul, mul_comm]
      _ ≤ cap * d * duration := mul_le_mul_of_nonneg_left hwidth (mul_nonneg hcap.le hd)
      _ = _ := by
        dsimp only [d]
        field_simp [hcap.ne', hdur.ne']
  linarith only [hwork, hbound, hcharge]

set_option maxHeartbeats 2800000 in
/-- When the signed work controls only the two local clusters, the
    preassigned registry records one of those same clusters at a strict
    earlier crossing. Its labels come from the observed local power. -/
theorem SolvesOn.exists_registered_parent_of_localized_signed_work
    {T ν reset horizon level floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hreset : reset ∈ Ico 0 T)
    (hhorizon : horizon < T) (hlevel : 0 < level) (U : Finset OwnershipInputPacketIndex)
    (hresetEnergy : cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level) :
    ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ U.card ∧
      ∀ {r s charge duration cap M R : ℝ}, reset ≤ r → r < s → s ≤ horizon →
      0 < charge → 0 < duration → 0 < cap → s - r ≤ duration →
      level ≤ charge / (2 * cap * duration) → 1 ≤ R → floor ≤ M / 16 →
      ∀ (work : ℝ → ℝ) (H : Bool → ℝ → Finset OwnershipInputPacketIndex),
      IntegrableOn work (Ioc r s) →
      (∀ τ ∈ Ioo r s, ∀ b, H b τ ⊆ U ∧ ∀ n ∈ ownershipInputClusterModes (H b τ),
        M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) →
      (∀ τ ∈ Ioo r s, |work τ| ≤ cap *
        (Real.sqrt (hu.ownershipInputClusterPower (H false τ) τ) *
          Real.sqrt (hu.ownershipInputClusterPower (H true τ) τ))) →
      charge ≤ |∫ τ in Ioc r s, work τ| →
      ∃ τ ∈ Ioo r s, ∃ b : Bool, ∃ v ∈ Ioc reset τ,
        (H b τ, v) ∈ events ∧
        AffineStrictParentAtLevel hu reset s level (H b τ, v) ∧
        HeatInputVelocityParent u reset v R level (H b τ) := by
  obtain ⟨events, hcard, _, hfind⟩ :=
    hu.exists_preassigned_localAnnular_strictParentRegistry (floor := floor)
      hreset.1 hhorizon hlevel U
  refine ⟨events, hcard, ?_⟩
  intro r s charge duration cap M R hr hrs hs hcharge hdur hcap hwidth hfront hR hfloor
    work H hInt hlabels hpoint hwork
  let power (b : Bool) (τ : ℝ) := hu.ownershipInputClusterPower (H b τ) τ
  obtain ⟨τ, hτ, hActivity⟩ :=
    exists_localized_input_power_of_signed_work hcharge hdur hcap hrs hwidth
      work (power false) (power true) hInt hpoint hwork
  have ht : τ ∈ Ioo reset s := ⟨hr.trans_lt hτ.1, hτ.2⟩
  have hchoose : ∃ b : Bool, level ≤ power b τ := by
    rcases hActivity with h | h
    · exact ⟨false, hfront.trans h⟩
    · exact ⟨true, hfront.trans h⟩
  obtain ⟨b, hb⟩ := hchoose
  have hStart : hu.ownershipInputClusterPower (H b τ) reset < level :=
    (hu.ownershipInputClusterPower_le_gradientSquared hreset (H b τ) 0).trans_lt hresetEnergy
  obtain ⟨hHU, hann⟩ := hlabels τ hτ b
  obtain ⟨v, hv, hEvent, hStrict, hParent⟩ :=
    hfind hs ht hR hfloor (H b τ) hHU hStart hb hann
  exact ⟨τ, hτ, b, v, hv, hEvent, hStrict, hParent⟩

end NavierStokes
