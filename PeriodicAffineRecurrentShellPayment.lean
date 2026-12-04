import PeriodicAffineShellChargeSplit
import PeriodicAffineShellPressureProfileEnergy
import PeriodicAffineRecurrentShellVelocityProfile
import PeriodicAffineVelocityShellPayment

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- On the recurrent regular window, a charge in the actual cutoff-shell
    work gives one physical dissipation payment. Both shell profile caps
    follow from the forced compact-band packet cap. -/
theorem SolvesOn.exists_periodicAffine_recurrentShell_dissipation_payment
    {K : Set V} (hK : IsCompact K) {T ν Eframe cutCap R K₀ rout : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hE : 0 ≤ Eframe) (hcut : 0 ≤ cutCap) (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀)
    (hrout : 0 ≤ rout) (hball : K ⊆ Metric.closedBall (0 : V) rout)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall (0 : V) R) :
    ∃ Cp ≥ (0 : ℝ), ∃ Cv ≥ (0 : ℝ),
    ∀ {M origin r s d cap : ℝ}, 0 ≤ r → r < s → s < T → 0 < d → 0 ≤ cap →
    ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → 2 * (Eframe * R) < (scale : ℝ) →
    1 ≤ M → M ≤ cutCap * (scale : ℝ) ^ (5 / 9 : ℝ) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
      (z : ℝ → Packet) (Ψ : V × ℝ → C³) (cell : Space),
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let clock := physicalTime scale origin
    let χS := χ ∘ chart.symm
    let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
    SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
      ((scale : ℝ)⁻¹ ^ 2) center F J →
    ContinuousOn (fun t => (F t).toContinuousLinearMap) J → ContinuousOn center J →
    ContinuousOn Ψ (univ ×ˢ J) → (∀ t ∈ J, z t ∈ packetFourierBand K) →
    (∀ t ∈ J, ‖z t‖ ≤ cap) →
    (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ Eframe ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ Eframe) →
    (∀ t ∈ J, velocityFourierCoeff (fun x => u (x, clock t)) 0 = 0) →
    d ≤ |∫ t in a..b, shell t| →
    (min (ν * (d / 2) / (1 + Real.sqrt (360 * (Cp * cap ^ 2))))
      (ν * (d / 2) ^ 2 / ((b - a) * (1 + 3 * (Cv * cap ^ 2))))) * (scale : ℝ)⁻¹ ≤
      (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  obtain ⟨Cp, hCp, hp⟩ := exists_affineCutoffShellPressureProfile_energy_le_packetNorm χ hχ hc
  obtain ⟨Cv, hCv, hv⟩ := hu.exists_periodicAffine_shellVelocity_profile_energy_le_packetNorm hν.le
    hE hcut hR hK₀ hK hrout hball χ hχ hc hχ₁ hχ' hsupp
  refine ⟨Cp, hCp, Cv, hCv, ?_⟩
  intro M origin r s d cap hr hrs hs hd hcap scale hscale hlarge hM hMcut F center z Ψ cell
    a b J clock χS shell hchart hF hcenter hΨ hz hzc hrep hdet hframe hmean hcharge
  let l : ℝ := scale
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  let w (t : ℝ) := L (z t)
  let g (x : Space) : Space := fun i => fderiv ℝ χS x (basis i)
  let ΨS (t : ℝ) (x : Space) := complexPacketRealVelocity (Ψ (chart.symm x, t))
  let Pprofile (t : ℝ) (x : Space) : ℂ := (dotVelocity (ΨS t x) (g x) : ℝ)
  let low (t : ℝ) := parabolicAffineRemainderDrift scale (F t)
    (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
  let Φ (t : ℝ) := affineCutoffShellVelocityDetector (F t) ν χS (low t) (ΨS t)
  let corner (t : ℝ) (i : Fin 3) := center t i - 1 / 2
  have hl : 0 < l := zero_lt_one.trans_le hscale
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs.le
  have hΨc (t : ℝ) (ht : t ∈ J) : Continuous (fun y : V => Ψ (y, t)) := by
    apply continuousOn_univ.mp
    exact hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, ht⟩)
  have hWcap (t : ℝ) (ht : t ∈ J) : ‖w t‖ ≤ cap := by
    exact ((L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z t)).trans_eq (one_mul _)).trans (hzc t ht)
  have hWband (t : ℝ) (ht : t ∈ J) : w t ∈ packetFourierBand K :=
    affinePhysicalLeray_mem_packetFourierBand _ K (hz t ht)
  have hpressureEnergy (t : ℝ) (ht : t ∈ J) :
      2 * (∫ x, ‖Pprofile t x‖) ^ 2 + (∫ x, ‖Pprofile t x‖ ^ 2) ≤ Cp * cap ^ 2 :=
    (hp (w t) (fun y => Ψ (y, t)) (hΨc t ht) (hrep t ht)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hWcap t ht) 2) hCp)
  obtain ⟨hΦdata, hvel, hbranch⟩ := hu.periodicAffine_shellCharge_velocity_or_pressurePayment
    (E := Cp * cap ^ 2) hK hν hM hr hrs.le hs (by positivity) scale hscale hlarge hE hR
    F center χ hχ hc hsupp z Ψ cell hchart hF hcenter hΨ hz hrep hdet
    (fun t ht => (hframe t ht).1) hmean hpressureEnergy hcharge
  rcases hbranch with hvelocity | hpressure
  · have hsup : tsupport χS ⊆ chart.symm ⁻¹' tsupport χ :=
      closure_minimal (fun _ hx => subset_closure hx) ((isClosed_tsupport _).preimage chart.symm.continuous)
    have hcell (t : ℝ) (ht : t ∈ J) : tsupport (Φ t) ⊆
        affinePosition scale (center t) (F t) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)} := by
      apply tsupport_subset_affine_unitCell_of_core hl hlarge (F t) (center t)
      intro x hx
      have hxR : ‖chart.symm x‖ ≤ R := mem_closedBall_zero_iff.mp
        (hsupp (hsup ((hΦdata t ht).2.2 hx)))
      have hnorm : ‖x‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr fun i =>
        (PiLp.norm_apply_le (chart.symm x) i).trans hxR
      exact ((F t).toContinuousLinearMap.le_of_opNorm_le (hframe t ht).1 x).trans
        (mul_le_mul_of_nonneg_left hnorm hE)
    have hvelocityEnergy (t : ℝ) (ht : t ∈ J) :
        (∑ i : Fin 3, (2 * (∫ x, ‖F t (Φ t x) i‖) ^ 2 + ∫ x, ‖F t (Φ t x) i‖ ^ 2)) ≤ Cv * cap ^ 2 := by
      have htreg : clock t ∈ Ico 0 T := physicalTime_mem_Ico hl.ne' hr hs ht
      exact (hv (clock t) htreg scale hscale M hM hMcut (F t) (hframe t ht).1 (hframe t ht).2 (center t)
        (w t) (hWband t ht) (fun y => Ψ (y, t)) (hΨc t ht) (hrep t ht)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hWcap t ht) 2) hCv)
    have hvPay := hu.root_payment_of_affineShellVelocity_charge hν hr hrs hs
      (show 0 ≤ Cv * cap ^ 2 by positivity) (show 0 < d / 2 by positivity) scale hscale cell F center corner Φ
      (fun t ht => ⟨(hΦdata t (Ioc_subset_Icc_self ht)).1, (hΦdata t (Ioc_subset_Icc_self ht)).2.1⟩)
      (fun t ht => hdet t (Ioc_subset_Icc_self ht)) (fun t ht => hcell t (Ioc_subset_Icc_self ht))
      (fun t ht => hmean t (Ioc_subset_Icc_self ht)) (fun t ht => hvelocityEnergy t (Ioc_subset_Icc_self ht))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hvel.intervalIntegrable_of_Icc hab)) hvelocity
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hl.le)).trans hvPay
  · let Bp := 1 + Real.sqrt (360 * (Cp * cap ^ 2))
    let μ := (dissipationMeasure T ν cell u (Ioc r s)).toReal
    have hBp : 0 < Bp := by dsimp only [Bp]; positivity
    have hμ : 0 ≤ μ := ENNReal.toReal_nonneg
    have hpay : ν * (d / 2) ≤ (l * Bp) * μ := hpressure.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hl.le) hμ)
    calc
      _ ≤ (ν * (d / 2) / Bp) * l⁻¹ := mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hl.le)
      _ = (ν * (d / 2)) / (l * Bp) := by field_simp [hl.ne', hBp.ne']
      _ ≤ μ := (div_le_iff₀ (mul_pos hl hBp)).mpr (hpay.trans_eq (mul_comm _ _))

end NavierStokes
