import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicRecordedAffineAnnularVelocityShellPayment
import PeriodicAffineFilteredShellPressureWindow
import PeriodicAffineRecurrentShellVelocityProfile
import PeriodicAffineShellPressureProfileEnergy
import AffineCutoffShellTransposition
import AffineBandContinuousRepresentative

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The cutoff shell of the annular equation uses the projected velocity and
    pressure with the low drift of the original solution. -/
noncomputable def periodicTerminalAnnularCutoffShellSource
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (χ : Space → ℝ) (u : Velocity) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let frame := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center frame (periodicTerminalAnnularForward O u)
  let P := affinePressure clock center frame (periodicTerminalAnnularForwardPressure O u)
  let low := parabolicAffineRemainderDrift scale (F z.2)
    (periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))) (center z.2)
  affineLowFrequencyCutoffResidual (F z.2) ν ((scale : ℝ)⁻¹ ^ 2) χ W P low z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The shell pairing transfers spatial derivatives to the detector on the
    original chart and keeps the projected pressure term. -/
theorem integral_periodicTerminalAnnularCutoffShellSource_eq_split
    {ν M origin t : ℝ} (scale : ℝˣ) (O : Finset WaveVector) (u : Velocity)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Ψ : V → C³) (hΨ : ContDiff ℝ 1 Ψ) :
    let χS := χ ∘ chart.symm
    let ΨS (x : Space) := complexPacketRealVelocity (Ψ (chart.symm x))
    let clock := physicalTime scale origin
    let frame := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center frame (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center frame (periodicTerminalAnnularForwardPressure O u)
    let low := parabolicAffineRemainderDrift scale (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let Φ := affineCutoffShellVelocityDetector (F t) ν χS low ΨS
    let g (x : Space) : Space := fun i => fderiv ℝ χS x (basis i)
    (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
      (periodicTerminalAnnularCutoffShellSource ν M scale origin O F center χS u (chart y, t))) =
      (∫ x : Space, dotVelocity (Φ x) (W (x, t))) +
        ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
          ((((scale : ℝ)⁻¹ ^ 2) * P (chart y, t)) • g (chart y)) := by
  intro χS ΨS clock frame W P low Φ g
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hΨS : ContDiff ℝ 1 ΨS := complexPacketRealVelocity.contDiff.comp (hΨ.comp chart.symm.contDiff)
  have hpos : ContDiff ℝ ∞ (fun x : Space => frame t x + center t) := (frame t).contDiff.add contDiff_const
  have hW : ContDiff ℝ 1 (fun x => W (x, t)) := by
    have h := (spatialTranspose (frame t).toContinuousLinearMap).contDiff.comp
      ((smooth_periodicTerminalAnnularVelocity O (fun x => u (x, clock t))).comp hpos)
    exact h.of_le (by simp)
  have hP : Continuous (fun x : Space => P (x, t)) :=
    Complex.continuous_re.comp ((smooth_scalarPolynomial O (fourierPressure
      (velocityFourierCoeff (fun x => u (x, clock t))))).continuous.comp hpos.continuous)
  have hlow : ContDiff ℝ 1 low := contDiff_parabolicAffineRemainderDrift scale (F t)
    ((smooth_periodicLowFrequencyVelocity M _).of_le (by simp)) (center t)
  have hpull (f : Space → ℝ) : (∫ y : V, f (chart y)) = ∫ x : Space, f x :=
    (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp chart.toHomeomorph.measurableEmbedding f
  let A (x : Space) := dotVelocity (ΨS x)
    (affineLowFrequencyCutoffResidual (F t) ν ((scale : ℝ)⁻¹ ^ 2) χS W P low (x, t))
  let B (x : Space) := dotVelocity (ΨS x) ((((scale : ℝ)⁻¹ ^ 2) * P (x, t)) • g x)
  have hsplit : (∫ x, A x) = (∫ x : Space, dotVelocity (Φ x) (W (x, t))) + ∫ x, B x :=
    integral_affineCutoffShell_work_eq_velocityDetector_add_pressure ν ((scale : ℝ)⁻¹ ^ 2) t (F t)
      hχS (hc.comp_homeomorph chart.symm.toHomeomorph) hlow hΨS hW hP
  rw [← hpull A, ← hpull B] at hsplit
  simpa only [A, B, ΨS, chart.symm_apply_apply] using hsplit

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
/-- A fixed charge in the exact projected shell work is paid on the original
    physical ownership interval. Both profile bounds come from the same
    compact-band adjoint. -/
theorem SolvesOn.annularAffineCutoffShell_charge_pays_dissipation
    {K : Set V} (hK : IsCompact K) {T ν Eframe cutCap R K₀ rout : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hE : 0 ≤ Eframe) (hcut : 0 ≤ cutCap) (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀)
    (hrout : 0 ≤ rout) (hball : K ⊆ Metric.closedBall (0 : V) rout)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall (0 : V) R) :
    ∃ Cp ≥ (0 : ℝ), ∃ Cv ≥ (0 : ℝ),
    ∀ {M origin r s d cap : ℝ}, 0 ≤ r → r < s → s < T → 0 < d → 0 ≤ cap →
    ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → 1 ≤ M → M ≤ cutCap * (scale : ℝ) ^ (5 / 9 : ℝ) →
    ∀ (O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space)
      (z : ℝ → Packet) (Ψ : V × ℝ → C³) (cell : Space),
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let χS := χ ∘ chart.symm
    let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicTerminalAnnularCutoffShellSource ν M scale origin O F center χS u (chart y, t))
    ContinuousOn (fun t => (F t).toContinuousLinearMap) J → ContinuousOn center J →
    ContinuousOn Ψ (univ ×ˢ J) → (∀ t ∈ J, z t ∈ packetFourierBand K) →
    (∀ t ∈ J, ‖z t‖ ≤ cap) →
    (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ Eframe ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ Eframe) →
    (∀ t ∈ J, tsupport χS ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    ContinuousOn shell J → d ≤ |∫ t in a..b, shell t| →
    (min (ν * (d / 2) / (1 + Real.sqrt (360 * (Cp * cap ^ 2))))
      (ν * (d / 2) ^ 2 / ((b - a) * (1 + 3 * (Cv * cap ^ 2))))) * (scale : ℝ)⁻¹ ≤
      (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  obtain ⟨Cp, hCp, hp⟩ := exists_affineCutoffShellPressureProfile_energy_le_packetNorm χ hχ hc
  obtain ⟨Cv, hCv, hv⟩ := hu.exists_periodicAffine_shellVelocity_profile_energy_le_packetNorm hν.le
    hE hcut hR hK₀ hK hrout hball χ hχ hc hχ₁ hχ' hsupp
  refine ⟨Cp, hCp, Cv, hCv, ?_⟩
  intro M origin r s d cap hr hrs hs hd hcap scale hscale hM hMcut O hO F center corner z Ψ cell
    a b J χS shell hF hcenter hΨ hz hzc hrep hdet hframe hcell hshell hcharge
  let l : ℝ := scale
  have hl := zero_lt_one.trans_le hscale
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs.le
  let clock := physicalTime scale origin
  let frame := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center frame (periodicTerminalAnnularForward O u)
  let P := affinePressure clock center frame (periodicTerminalAnnularForwardPressure O u)
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  let w (t : ℝ) := L (z t)
  let g (x : Space) : Space := fun i => fderiv ℝ χS x (basis i)
  let ΨS (t : ℝ) (x : Space) := complexPacketRealVelocity (Ψ (chart.symm x, t))
  let profile (t : ℝ) (x : Space) : ℂ := (dotVelocity (ΨS t x) (g x) : ℝ)
  let low (t : ℝ) := parabolicAffineRemainderDrift scale (F t)
    (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
  let Φ (t : ℝ) := affineCutoffShellVelocityDetector (F t) ν χS (low t) (ΨS t)
  let vwork (t : ℝ) := ∫ x : Space, dotVelocity (Φ t x) (W (x, t))
  let pwork (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (((l⁻¹ ^ 2) * P (chart y, t)) • g (chart y))
  have hΨc (t : ℝ) (ht : t ∈ J) : Continuous (fun y : V => Ψ (y, t)) := by
    apply continuousOn_univ.mp
    exact hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _, ht⟩)
  have hWband (t : ℝ) (ht : t ∈ J) : w t ∈ packetFourierBand K :=
    affinePhysicalLeray_mem_packetFourierBand _ K (hz t ht)
  have hWcap (t : ℝ) (ht : t ∈ J) : ‖w t‖ ≤ cap :=
    ((L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z t)).trans_eq (one_mul _)).trans (hzc t ht)
  have hΨsmooth (t : ℝ) (ht : t ∈ J) : ContDiff ℝ 1 (fun y : V => Ψ (y, t)) :=
    (continuous_representative_of_compact_packetBand_smooth hK (hWband t ht) (hΨc t ht)
      (hrep t ht)).of_le (by simp)
  have hpressureEnergy (t : ℝ) (ht : t ∈ J) :
      2 * (∫ x, ‖profile t x‖) ^ 2 + (∫ x, ‖profile t x‖ ^ 2) ≤ Cp * cap ^ 2 :=
    (hp (w t) (fun y => Ψ (y, t)) (hΨc t ht) (hrep t ht)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hWcap t ht) 2) hCp)
  have hpwork : ContinuousOn pwork J ∧
      ν * |∫ t in a..b, pwork t| ≤ (l * Real.sqrt (360 * (Cp * cap ^ 2))) *
        (dissipationMeasure T ν cell u (Ioc r s)).toReal :=
    hu.affineCutoffAnnularPressure_window_le_dissipation hν hmean hr hrs.le hs (by positivity)
      O scale hscale F center χ hχ hc corner Ψ cell hF hcenter hΨ hdet hcell hpressureEnergy
  have hsplit (t : ℝ) (ht : t ∈ J) : shell t = vwork t + pwork t :=
    integral_periodicTerminalAnnularCutoffShellSource_eq_split scale O u F center χ hχ hc _ (hΨsmooth t ht)
  have hvwork : ContinuousOn vwork J := (hshell.sub hpwork.1).congr fun t ht => by
    rw [hsplit t ht, add_sub_cancel_right]
  have htime : (∫ t in a..b, shell t) = (∫ t in a..b, vwork t) + ∫ t in a..b, pwork t := by
    rw [← intervalIntegral.integral_add (hvwork.intervalIntegrable_of_Icc hab) (hpwork.1.intervalIntegrable_of_Icc hab)]
    exact intervalIntegral.integral_congr (fun t ht => hsplit t (by simpa only [uIcc_of_le hab] using ht))
  rw [htime] at hcharge
  have hsum := hcharge.trans (abs_add_le (∫ t in a..b, vwork t) (∫ t in a..b, pwork t))
  by_cases hvCharge : d / 2 ≤ |∫ t in a..b, vwork t|
  · have hΦ (t : ℝ) (ht : t ∈ J) : Continuous (Φ t) ∧ HasCompactSupport (Φ t) ∧ tsupport (Φ t) ⊆ tsupport χS :=
      shellDetector_continuous_compact_support (F t) ν (hχ.comp chart.symm.contDiff)
        (hc.comp_homeomorph chart.symm.toHomeomorph)
        (contDiff_parabolicAffineRemainderDrift scale (F t)
          ((smooth_periodicLowFrequencyVelocity M _).of_le (by simp)) (center t))
        (complexPacketRealVelocity.contDiff.comp ((hΨsmooth t ht).comp chart.symm.contDiff))
    have hvelocityEnergy (t : ℝ) (ht : t ∈ J) :
        (∑ i : Fin 3, (2 * (∫ x, ‖F t (Φ t x) i‖) ^ 2 + ∫ x, ‖F t (Φ t x) i‖ ^ 2)) ≤ Cv * cap ^ 2 :=
      (hv (clock t) (physicalTime_mem_Ico hl.ne' hr hs ht) scale hscale M hM hMcut (F t) (hframe t ht).1
        (hframe t ht).2 (center t) (w t) (hWband t ht) (fun y => Ψ (y, t)) (hΨc t ht) (hrep t ht)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hWcap t ht) 2) hCv)
    have hpay := hu.root_payment_of_annularAffineShellVelocity_charge hν hr hrs hs (by positivity : 0 ≤ Cv * cap ^ 2)
      (half_pos hd) scale hscale cell O hO F center corner Φ
      (fun t ht => ⟨(hΦ t (Ioc_subset_Icc_self ht)).1, (hΦ t (Ioc_subset_Icc_self ht)).2.1⟩)
      (fun t ht => hdet t (Ioc_subset_Icc_self ht))
      (fun t ht => (hΦ t (Ioc_subset_Icc_self ht)).2.2.trans (hcell t (Ioc_subset_Icc_self ht)))
      (fun t ht => (hu.velocityFourierCoeff_zero_eq_initial hν (physicalTime_mem_Ico hl.ne' hr hs
        (Ioc_subset_Icc_self ht))).trans hmean)
      (fun t ht => hvelocityEnergy t (Ioc_subset_Icc_self ht))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hvwork.intervalIntegrable_of_Icc hab)) hvCharge
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hl.le)).trans hpay
  · let N := Real.sqrt (360 * (Cp * cap ^ 2))
    let μ := (dissipationMeasure T ν cell u (Ioc r s)).toReal
    have hpos : 0 < 1 + N := by dsimp only [N]; positivity
    have hpCharge : d / 2 ≤ |∫ t in a..b, pwork t| := by linarith only [hsum, lt_of_not_ge hvCharge]
    have hpay : ν * (d / 2) ≤ (l * (1 + N)) * μ :=
      ((mul_le_mul_of_nonneg_left hpCharge hν.le).trans hpwork.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hl.le)
          ENNReal.toReal_nonneg)
    calc
      _ ≤ (ν * (d / 2) / (1 + N)) * l⁻¹ := mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hl.le)
      _ = (ν * (d / 2)) / (l * (1 + N)) := by field_simp [hl.ne', hpos.ne']
      _ ≤ μ := (div_le_iff₀ (mul_pos hl hpos)).mpr (hpay.trans_eq (mul_comm _ _))

#print axioms integral_periodicTerminalAnnularCutoffShellSource_eq_split
#print axioms SolvesOn.annularAffineCutoffShell_charge_pays_dissipation

end NavierStokes
