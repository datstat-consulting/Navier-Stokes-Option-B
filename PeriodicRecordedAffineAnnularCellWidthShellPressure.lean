import PeriodicAffineAnnularPressureCellGradient
import PeriodicRecordedAffineAnnularFieldContinuity
import PeriodicAffineOwnedReceiverCaps

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem dotVelocity_cutoffGradient (χ : Space → ℝ) (x v : Space) :
    dotVelocity v (fun i => fderiv ℝ χ x (basis i)) = fderiv ℝ χ x v := by
  have hBasis : (∑ i : Fin 3, v i • basis i) = v := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hBasis]
  simp only [map_sum, map_smul, smul_eq_mul, dotVelocity]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3900000 in
/-- The full pressure shell on the original hard annulus is paid on the
    same physical interval for a cutoff of fixed physical width. -/
theorem SolvesOn.exists_cellWidth_annularPressureShell_debit
    {T ν lo B W : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hLo : 0 < lo) (hB : 1 ≤ B) (hW : 0 < W)
    {χ₀ : Space → ℝ} (hχ₀ : ContDiff ℝ 1 χ₀) (hχ₀c : HasCompactSupport χ₀) :
    ∃ C ≥ (0 : ℝ), ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
    ∀ {q b origin M Z : ℝ}, q ≤ b → 1 ≤ M → 0 ≤ Z →
    let a := (scale : ℝ)
    let J := Icc q b
    let clock := physicalTime scale origin
    let χ := scaledCutoff (a / W) χ₀
    MapsTo clock J (Ico 0 T) →
    ∀ (O : Finset WaveVector),
    (∀ n ∈ O, lo * a ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ B * a) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space),
    SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
      (a⁻¹ ^ 2) center F J →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, tsupport χ ⊆ affinePosition a (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    ∀ (z : ℝ → Packet) (Ψ : V × ℝ → C³),
    (∀ t ∈ J, ‖z t‖ ≤ Z) → ContinuousOn Ψ (univ ×ˢ J) →
    (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    let par := parabolicFrame (fun _ => scale) F
    let P := affinePressure clock center par (periodicTerminalAnnularForwardPressure O u)
    let g (x : Space) : Space := fun i => fderiv ℝ χ x (basis i)
    let work (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (((a⁻¹ ^ 2) * P (chart y, t)) • g (chart y))
    ContinuousOn work J ∧ ν * |∫ t in q..b, work t| ≤
      C * Z * (dissipationMeasure T ν cell u (Ioc (clock q) (clock b))).toReal := by
  obtain ⟨D, hD, hDeriv⟩ := exists_cutoffProjectedAdjoint_scaled_derivative_cap hχ₀ hχ₀c
  let C₀ := 9 * Real.sqrt ((5 * B) ^ 3) / lo ^ 2
  let C := C₀ * (D * W)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro scale hscale q b origin M Z hqb hM hZ a J clock χ hTime O hO F center corner cell
    hChart hDet hCell z Ψ hz hΨ hRep par P g work
  have ha : 0 < a := zero_lt_one.trans_le hscale
  have hRadius : 0 < a / W := div_pos ha hW
  let L : Space →L[ℝ] Space := (a / W)⁻¹ • ContinuousLinearMap.id ℝ Space
  have hχ : ContDiff ℝ 1 χ := hχ₀.comp L.contDiff
  have hχc : HasCompactSupport χ := hasCompactSupport_scaledCutoff hχ₀c hRadius
  let ψ (t : ℝ) (x : Space) := complexPacketRealVelocity (Ψ (chart.symm x, t))
  let f (t : ℝ) (x : Space) := fderiv ℝ χ x (ψ t x)
  have hFs (t : ℝ) : tsupport (f t) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by simp [f, fderiv_of_notMem_tsupport ℝ hn])
  have hΨc (t : ℝ) (ht : t ∈ J) : Continuous (fun y => Ψ (y, t)) := by
    apply continuousOn_univ.mp
    exact hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _, ht⟩)
  have hf (t : ℝ) (ht : t ∈ J) : Continuous (f t) :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply
      (complexPacketRealVelocity.continuous.comp ((hΨc t ht).comp chart.symm.continuous))
  let w (t : ℝ) (y : V) := (a⁻¹ ^ 2) * P (chart y, t) * f t (chart y)
  have hEq (t : ℝ) : work t = ∫ y : V, w t y := by
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    let σ := (a⁻¹ ^ 2) * P (chart y, t)
    let v := complexPacketRealVelocity (Ψ (y, t))
    have hv : ψ t (chart y) = v := by simp only [ψ, chart.symm_apply_apply, v]
    change dotVelocity v (σ • g (chart y)) = σ * f t (chart y)
    have hDot : dotVelocity v (σ • g (chart y)) = σ * dotVelocity v (g (chart y)) := by
      simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hDot, dotVelocity_cutoffGradient]
    change σ * fderiv ℝ χ (chart y) v = σ * fderiv ℝ χ (chart y) (ψ t (chart y))
    rw [hv]
  have hP : ContinuousOn (fun x : ℝ × V => P (chart x.2, x.1)) (J ×ˢ (univ : Set V)) :=
    (hu.continuousOn_periodicTerminalAnnular_fields hν.le hM hqb scale O F center hTime hChart).2.1
  let Jv := J ×ˢ (univ : Set V)
  have hψ : ContinuousOn (fun x : ℝ × V => complexPacketRealVelocity (Ψ (x.2, x.1))) Jv :=
    complexPacketRealVelocity.continuous.comp_continuousOn
      (hΨ.comp continuous_swap.continuousOn (fun _ h => ⟨mem_univ _, h.1⟩))
  have hGrad : ContinuousOn (fun x : ℝ × V => fderiv ℝ χ (chart x.2)) Jv :=
    ((hχ.continuous_fderiv one_ne_zero).comp (chart.continuous.comp continuous_snd)).continuousOn
  have hfC : ContinuousOn (fun x : ℝ × V => f x.1 (chart x.2)) Jv := by
    simpa only [f, ψ, chart.symm_apply_apply] using hGrad.clm_apply hψ
  have hWork' : ContinuousOn (fun t => ∫ y : V, w t y) J := by
    apply continuousOn_integral_of_compact_support (hχc.image chart.symm.continuous)
      ((hP.const_mul (a⁻¹ ^ 2)).mul hfC)
    intro t y _ hy
    have hx : chart y ∉ tsupport χ := fun h => hy ⟨chart y, h, chart.symm_apply_apply y⟩
    simp [w, f, fderiv_of_notMem_tsupport ℝ hx]
  have hWork : ContinuousOn work J := hWork'.congr fun t _ => hEq t
  refine ⟨hWork, ?_⟩
  let r := clock q
  let s := clock b
  have hr : 0 ≤ r := (hTime ⟨le_rfl, hqb⟩).1
  have hrs : r ≤ s := physicalTime_monotone scale origin hqb
  have hs : s < T := (hTime ⟨hqb, le_rfl⟩).2
  have hNorm (t : ℝ) : normalizedTime a origin (clock t) = t := by
    change a ^ 2 * (a⁻¹ ^ 2 * t + origin - origin) = t
    field_simp [ha.ne'] <;> ring
  let Q (t : ℝ) := dissipationDensity T 1 cell u (clock t)
  have hQPhys : IntervalIntegrable (dissipationDensity T 1 cell u) volume r s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hs cell).mono_set
        (fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hQ : IntegrableOn Q (Ioc q b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hqb).mp (by
    have h := (hQPhys.comp_add_right origin).comp_mul_left (c := a⁻¹ ^ 2)
    have hq' : (r - origin) / a⁻¹ ^ 2 = q := by
      simpa only [r, normalizedTime, inv_pow, div_inv_eq_mul, mul_comm (a ^ 2)] using hNorm q
    have hb' : (s - origin) / a⁻¹ ^ 2 = b := by
      simpa only [s, normalizedTime, inv_pow, div_inv_eq_mul, mul_comm (a ^ 2)] using hNorm b
    rwa [hq', hb'] at h)
  have hQval : ν * (∫ t in Ioc q b, Q t) = a ^ 2 *
      (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
    rw [← intervalIntegral.integral_of_le hqb, dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs]
    change ν * (∫ t in q..b, dissipationDensity T 1 cell u (physicalTime scale origin t)) = _
    have hPull : (∫ t in q..b, dissipationDensity T 1 cell u (physicalTime scale origin t)) =
        a ^ 2 * ∫ x in r..s, dissipationDensity T 1 cell u x := by
      simpa only [r, s, hNorm] using
        intervalIntegral_comp_physicalTime ha.ne' origin r s (dissipationDensity T 1 cell u)
    rw [hPull]
    have hνD : dissipationDensity T ν cell u = fun x => ν * dissipationDensity T 1 cell u x := by
      funext x
      simp [dissipationDensity]
    rw [hνD, intervalIntegral.integral_const_mul]
    ring
  have hPoint (t : ℝ) (ht : t ∈ J) : |work t| ≤ (C * Z / a ^ 2) * Q t := by
    let v (x : Space) := u (x, clock t)
    have hFcomp := hχc.of_isClosed_subset (isClosed_tsupport _) (hFs t)
    have hPel : work t = ∫ x : Space, a⁻¹ ^ 2 *
        periodicTerminalAnnularPressure O (velocityFourierCoeff v) (affinePosition a (center t) (F t) x) * f t x := by
      rw [hEq t, ← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp chart.toHomeomorph.measurableEmbedding]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      have hp : P (chart y, t) =
          periodicTerminalAnnularPressure O (velocityFourierCoeff v) (affinePosition a (center t) (F t) (chart y)) := by
        change periodicTerminalAnnularPressure O (velocityFourierCoeff v) (par t (chart y) + center t) = _
        rw [parabolicFrame_apply] <;> rfl
      change w t y = _
      simp only [w, hp]
      rfl
    rw [hPel]
    have hEst := abs_periodicAffine_annularPressure_pairing_le_cellGradient hscale hLo hB O hO
      (F t) (hDet t ht) (center t) (corner t) cell (hf t ht) hFcomp ((hFs t).trans (hCell t ht))
      (hu.smoothPeriodicSolenoidal_slice (hTime ht))
    have hAmp : Real.sqrt (∫ y, |f t y| ^ 2) ≤ (D * W * Z) / a := by
      calc
        _ ≤ (D / (a / W)) * ‖z t‖ := hDeriv hRadius (z t) _ (hΨc t ht) (hRep t ht)
        _ ≤ (D / (a / W)) * Z := mul_le_mul_of_nonneg_left (hz t ht) (div_nonneg hD hRadius.le)
        _ = _ := by field_simp [ha.ne', hW.ne']
    have hQslice : Q t = cellIntegral cell (gradientSquared v) := by
      unfold Q
      rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) (hTime ht), one_mul]
    rw [hQslice]
    refine hEst.trans ?_
    have hGrad₀ : 0 ≤ cellIntegral cell (gradientSquared v) := integral_nonneg (gradientSquared_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hGrad₀
    calc
      _ ≤ C₀ * ((D * W * Z) / a) / a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAmp hC₀) ha.le
      _ = _ := by dsimp only [C]; field_simp [ha.ne']
  rw [intervalIntegral.integral_of_le hqb]
  have hInt : IntegrableOn work (Ioc q b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hqb).mp (hWork.intervalIntegrable_of_Icc hqb)
  have hAbs : |∫ t in Ioc q b, work t| ≤ ∫ t in Ioc q b, (C * Z / a ^ 2) * Q t := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hInt.abs (hQ.const_mul _) ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := q) (b := b))] with t ht
    exact hPoint t (Ioc_subset_Icc_self ht)
  calc
    _ ≤ ν * ∫ t in Ioc q b, (C * Z / a ^ 2) * Q t := mul_le_mul_of_nonneg_left hAbs hν.le
    _ = (C * Z / a ^ 2) * (ν * ∫ t in Ioc q b, Q t) := by rw [integral_const_mul]; ring
    _ = _ := by rw [hQval]; field_simp [ha.ne'] <;> rfl

#print axioms SolvesOn.exists_cellWidth_annularPressureShell_debit

end NavierStokes
