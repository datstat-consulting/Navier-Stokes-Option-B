import PeriodicRecordedAffineAnnularPlateauVelocityBound
import AffineFixedWidthVelocityShellCoefficients
import PeriodicRecordedAffineAnnularFactoredForces
import AffineEuclideanLerayOrthogonal

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- The velocity charge of the plateau shell pays inverse-scale dissipation
    on the same physical interval. The generator's exact drift coefficients
    and the compact state cutoff give constants before the root scale. -/
theorem SolvesOn.exists_cellWidth_annularPlateauVelocityShell_debit
    {T ν lo E W Q : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hLo : 0 < lo)
    (hE : 0 ≤ E) (hW : 0 < W) (hQ : 0 ≤ Q)
    {χ₀ : Space → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₀c : HasCompactSupport χ₀) :
    ∃ C ≥ (0 : ℝ), ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
    ∀ {q b origin M Z d : ℝ}, q < b → 0 ≤ Z → 0 < d →
    let a := (scale : ℝ)
    let J := Icc q b
    let clock := physicalTime scale origin
    let χ := scaledCutoff (a / W) χ₀
    MapsTo clock J (Ico 0 T) →
    ∀ (O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) →
    (∀ k ∈ O, lo * a ≤ frequencyMagnitude k) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space),
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, tsupport χ ⊆ affinePosition a (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    ∀ (ζ : V → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ),
    (∀ x ∈ tsupport χ, ζ (chart.symm x) = 1) →
    (∀ t ∈ J, ∀ i y, |periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M (F t) (center t)
      (fun x => u (x, clock t)) i y| ≤ Q * a) →
    ∀ (z : ℝ → Packet) (Ψ : V × ℝ → C³),
    (∀ t ∈ J, ‖z t‖ ≤ Z) → ContinuousOn Ψ (univ ×ˢ J) →
    (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    let par := parabolicFrame (fun _ => scale) F
    let U := affineOneForm clock center par (periodicTerminalAnnularForward O u)
    let low (t : ℝ) := parabolicAffineRemainderDrift a (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let work (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (fderiv ℝ χ (chart y) (low t (chart y)) • U (chart y, t) -
        ν • affineDiffusionCutoffError (F t) χ U (chart y, t))
    IntegrableOn work (Ioc q b) → d ≤ |∫ t in q..b, work t| →
    (ν * d ^ 2 / ((b - q) * (1 + (C * Z) ^ 2))) * a⁻¹ ≤
      (dissipationMeasure T ν cell u (Ioc (clock q) (clock b))).toReal := by
  obtain ⟨A, hA, B, hB, hCoefficients⟩ :=
    exists_fixedWidth_plateau_shellVelocity_coefficients hχ₀ hχ₀c hW hν.le hE hQ
  let C₀ := 3 * E * (A / lo + 6 * ν * B)
  let C := C₀ * ‖complexPacketRealVelocity‖
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro scale hscale q b origin M Z d hqb hZ hd a J clock χ hTime O hO hFloor F center corner cell
    hFrame hDet hCell ζ hζ hζc hPlateau hCoeff z Ψ hz hΨ hRep par U low work hInt hCharge
  have ha : 0 < a := zero_lt_one.trans_le hscale
  have hRadius : 0 < a / W := div_pos ha hW
  let Lχ : Space →L[ℝ] Space := (a / W)⁻¹ • ContinuousLinearMap.id ℝ Space
  have hχ : ContDiff ℝ ∞ χ := hχ₀.comp Lχ.contDiff
  have hχc : HasCompactSupport χ := hasCompactSupport_scaledCutoff hχ₀c hRadius
  let r := clock q
  let s := clock b
  have hr : 0 ≤ r := (hTime ⟨le_rfl, hqb.le⟩).1
  have hrs : r ≤ s := physicalTime_monotone scale origin hqb.le
  have hs : s < T := (hTime ⟨hqb.le, le_rfl⟩).2
  have hNorm (t : ℝ) : normalizedTime a origin (clock t) = t := by
    change a ^ 2 * (a⁻¹ ^ 2 * t + origin - origin) = t
    field_simp [ha.ne'] <;> ring
  let D := normalizedGradientIntegral a origin cell center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hDI : IntegrableOn D (Ioc q b) := by
    simpa only [D, r, s, hNorm] using
      normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth ha hr hrs hs cell center
  have hDVal : (∫ t in Ioc q b, D t) = a * ((dissipationMeasure T ν cell u (Ioc r s)).toReal / ν) := by
    simpa only [D, r, s, hNorm] using
      normalizedDissipation_integral_eq_refl (origin := origin) hu.velocitySmooth hν ha hr hrs hs cell center
  have hPoint (t : ℝ) (ht : t ∈ J) : ‖work t‖ ^ 2 ≤ (1 + (C * Z) ^ 2) * D t := by
    let v (x : Space) := u (x, clock t)
    have hv : SmoothPeriodicSolenoidal v := hu.smoothPeriodicSolenoidal_slice (hTime ht)
    have hLow (x : Space) (hx : x ∈ tsupport χ) : ‖low t x‖ ≤ Q * a :=
      norm_parabolicAffineRemainderDrift_le_of_cutoffTaylor_plateau ζ hζ hζc a M (F t) (center t) x v
        (mul_nonneg hQ ha.le) (hPlateau x hx) (fun i => hCoeff t ht i (chart.symm x))
    obtain ⟨hA', hB'⟩ := hCoefficients hscale (F t) (hFrame t ht).2 (low t) hLow
    let ψ (x : Space) := complexPacketRealVelocity (Ψ (chart.symm x, t))
    have hΨc : Continuous (fun y : V => Ψ (y, t)) := continuousOn_univ.mp
      (hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _, ht⟩))
    have hψ : Continuous ψ := complexPacketRealVelocity.continuous.comp (hΨc.comp chart.symm.continuous)
    let zP := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t)
    have hzP : ‖zP‖ ≤ Z := ((affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)).le_of_opNorm_le
      norm_affineEuclideanLeray_le_one (z t)).trans (by simpa only [one_mul] using hz t ht)
    have hChart : MeasurePreserving (chart : V → Space) vol volume := PiLp.volume_preserving_ofLp (Fin 3)
    have hψbound : ∀ᵐ y ∂vol, ‖ψ (chart y)‖ ^ 2 ≤ ‖complexPacketRealVelocity‖ ^ 2 * ‖zP y‖ ^ 2 := by
      filter_upwards [hRep t ht] with y hy
      change Ψ (y, t) = zP y at hy
      have hval : ψ (chart y) = complexPacketRealVelocity (zP y) := by
        simp only [ψ, chart.symm_apply_apply, hy]
      rw [hval, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (complexPacketRealVelocity.le_opNorm _) 2
    have hzInt : Integrable (fun y : V => ‖zP y‖ ^ 2) vol :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp zP)
    have hMaj := hzInt.const_mul (‖complexPacketRealVelocity‖ ^ 2)
    have hψChart : Integrable (fun y : V => ‖ψ (chart y)‖ ^ 2) vol := hMaj.mono'
      ((hψ.comp chart.continuous).norm.pow 2).aestronglyMeasurable
      (hψbound.mono fun y hy => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hy)
    have hψ₂ : Integrable (fun x : Space => ‖ψ x‖ ^ 2) :=
      (hChart.integrable_comp (hψ.norm.pow 2).aestronglyMeasurable).mp hψChart
    have hψNorm : Real.sqrt (∫ x : Space, ‖ψ x‖ ^ 2) ≤ ‖complexPacketRealVelocity‖ * Z := by
      rw [← hChart.integral_comp chart.toHomeomorph.measurableEmbedding]
      have hI := integral_mono_ae hψChart hMaj hψbound
      rw [integral_const_mul, integral_sq_norm_lp_eq] at hI
      refine (Real.sqrt_le_sqrt hI).trans ?_
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left hzP (norm_nonneg _)
    have hContLow : Continuous (low t) :=
      (contDiff_parabolicAffineRemainderDrift scale (F t)
        ((smooth_periodicLowFrequencyVelocity M v).of_le (by simp)) (center t)).continuous
    have hU (x : Space) : U (x, t) = a⁻¹ • spatialTranspose (F t).toContinuousLinearMap
        (periodicTerminalAnnularVelocity O v (affinePosition a (center t) (F t) x)) := by
      exact parabolicOneForm_eq (fun _ => scale) F clock center (periodicTerminalAnnularForward O u) (x, t)
    have hWork : work t = ∫ x : Space, dotVelocity (ψ x)
        (fderiv ℝ χ x (low t x) • U (x, t) - ν • affineDiffusionCutoffError (F t) χ U (x, t)) := by
      rw [← hChart.integral_comp chart.toHomeomorph.measurableEmbedding]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simp only [ψ, chart.symm_apply_apply]
    let G := cellIntegral cell (gradientSquared v)
    have hG : 0 ≤ G := integral_nonneg (gradientSquared_nonneg _)
    have hAbs : |work t| ≤ (C * Z / Real.sqrt a) * Real.sqrt G := by
      rw [hWork]
      refine (abs_annularPlateauShellVelocity_work_le_cellGradient ha hLo hν.le hE hA hB
        (F t) (hFrame t ht).1 (hDet t ht) (center t) (corner t) cell hv O hO hFloor hχ hχc (hCell t ht)
        (low t) ψ hContLow hψ hψ₂ hA' hB' U t hU).trans ?_
      calc
        _ ≤ (C₀ / Real.sqrt a) * (‖complexPacketRealVelocity‖ * Z) * Real.sqrt G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψNorm (by positivity)) (Real.sqrt_nonneg _)
        _ = _ := by dsimp only [C]; ring
    have hDPoint : D t = a⁻¹ * G := affineGradientIntegral_refl hv.1 ha (center t) cell
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hG] at hSq
    rw [Real.norm_eq_abs, sq_abs, hDPoint]
    exact hSq.trans (by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
  have hBound : ∀ᵐ t ∂volume.restrict (Ioc q b), ‖work t‖ ^ 2 ≤ (1 + (C * Z) ^ 2) * D t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hPoint t (Ioc_subset_Icc_self ht)
  have hd' : d ≤ ‖∫ t in Ioc q b, work t‖ := by
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_of_le hqb.le]
    exact hCharge
  exact root_payment_of_square_work_charge hν ha hqb (by positivity) hd hInt hDI hBound hd' hDVal

#print axioms SolvesOn.exists_cellWidth_annularPlateauVelocityShell_debit

end NavierStokes
