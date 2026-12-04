import PeriodicIntermediateStrainPointDetector
import RootPointDetectorGuardedReadInputs
import RootPointDetectorProjectedEnergy
import RootPointDetectorRetentionOrPayment

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private noncomputable abbrev phaseVolume := (vol).prod vol
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem spatialTranspose_refl_apply (w : Space) :
    spatialTranspose (ContinuousLinearEquiv.refl ℝ Space).toContinuousLinearMap w = w := by
  funext i
  rw [spatialTranspose_apply]
  simp [basis, Pi.single_apply]

private theorem exists_centered_expandingCutoff_packet
    (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ)) {a : ℝ} (ha : 0 < a)
    (center : Space) (w : Space → Space) (hw : Continuous w) :
    ∃ U : Packet, ∀ᵐ y ∂vol, U y = complexAffineVelocity (((χ ((Real.sqrt a)⁻¹ • y)).re) •
      (a⁻¹ • w (center + a⁻¹ • chart y))) := by
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  let C := ((Units.mk0 r hr.ne')⁻¹ • ContinuousLinearEquiv.refl ℝ V).toHomeomorph
  let cut (y : V) := (χ (r⁻¹ • y)).re
  let f (y : V) := complexAffineVelocityCLM (cut y • (a⁻¹ • w (center + a⁻¹ • chart y)))
  have hc : HasCompactSupport cut := (hχ.comp_homeomorph C).comp_left Complex.zero_re
  have hfc : HasCompactSupport f := by
    apply hc.mono'
    intro y hy
    by_contra hn
    exact hy (by simp only [f, image_eq_zero_of_notMem_tsupport hn, zero_smul, map_zero])
  have hfc' : Continuous f := complexAffineVelocityCLM.continuous.comp
    ((Complex.continuous_re.comp (χ.continuous.comp (continuous_const.smul continuous_id))).smul
      ((hw.comp (continuous_const.add (chart.continuous.const_smul _))).const_smul _))
  have hmem : MemLp f 2 vol := hfc'.memLp_of_hasCompactSupport hfc
  exact ⟨hmem.toLp f, hmem.coeFn_toLp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5600000 in
/-- An actual intermediate strain hit either gives a comparable payment
    on its original prefix, or leaves fixed positive phase mass in the
    whole root velocity. The analyser and the finite phase ball precede the hit. -/
theorem SolvesOn.exists_wholeRootPacketMass_or_guard_payment_of_rootStrain
    {T ν reset κ upper : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hReset : reset ∈ Ico 0 T)
    (hκ : 0 < κ) (hUpper : 0 < upper) (base : Space)
    (χWide : 𝓢(V, ℂ)) (hWide : HasCompactSupport (χWide : V → ℂ))
    (hWideReal : ∀ y, χWide y = (χWide y).re) (hWideAbs : ∀ y, |(χWide y).re| ≤ 1)
    (hWideOne : ∀ y ∈ Metric.closedBall (0 : V) 1, χWide y = 1)
    (g : 𝓢(V, ℂ)) (hg : (∫⁻ y : V, ‖g y‖ₑ ^ (2 : ℕ)) = 1) :
    ∃ c > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ ρ > (0 : ℝ), ∃ R ≥ (4 : ℝ), ∃ δ > (0 : ℝ),
    ∃ p : V → ℝ, ∃ hp : Measurable p, ∃ hb : ∀ ξ, |p ξ| ≤ 1,
    ∃ K : Set V, IsCompact K ∧ (0 : V) ∉ K ∧ (∀ ξ ∉ K, p ξ = 0) ∧
    ∃ n : ℕ, ∃ mass > (0 : ℝ),
      ∀ root ≥ Λ, ∀ high : ℝ, let low := root ^ (5 / 9 : ℝ)
      low < high → high ≤ root → ∀ t ∈ Ico reset T, ∀ x : Space,
      κ * root ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity high (fun y => u (y, t))) x‖ →
      ∃ j : ℤ, 0 ≤ j ∧ low / 2 ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ high ∧
        let a := periodicDyadicScale j
        let S := periodicIntermediateDyadicModes low high j
        let O := guardedAnnularModes ρ R j
        let v (q : ℝ) := periodicTerminalAnnularVelocity S (fun y => u (y, q))
        ∃ q ∈ Ioo reset t, ∃ center ∈ periodicCell base,
          ‖v q center‖ = c * a ∧ (∀ y, ‖v q y‖ ≤ c * a) ∧
          (∀ τ ∈ Ico reset q, ∀ y, ‖v τ y‖ < c * a) ∧
          ((∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T
              (periodicCoreCrossingPayment ν ρ R upper 0 (Real.log 2 / (ν * ρ ^ 2))),
              reset < w.left ∧ w.right ≤ q ∧ w.scale = a ∧
              upper ^ 2 = a * ∑ k ∈ O, velocityModeEnergy (fun y => u (y, w.right)) k ∧
              a ^ 2 * (w.right - w.left) ≤ Real.log 2 / (ν * ρ ^ 2)) ∨
            (∃ b : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
              reset < w.left ∧ w.right ≤ q ∧ (ρ / 4) * a ≤ w.scale ∧ w.scale ≤ R * a ∧
              w.scale = periodicDyadicScale b ∧
              δ ^ 2 = w.scale * ∑ k ∈ periodicDyadicBandModes b, velocityModeEnergy (fun y => u (y, w.right)) k ∧
              w.scale ^ 2 * (w.right - w.left) ≤ Real.log 2 / ν) ∨
            ∃ U : Packet,
              (∀ᵐ y ∂vol, U y = complexAffineVelocity (((χWide ((Real.sqrt a)⁻¹ • y)).re) •
                (a⁻¹ • u (center + a⁻¹ • chart y, q)))) ∧
              mass ≤ ∫ z in Metric.closedBall (0 : V × V) (n + 1 : ℝ),
                ‖rootVelocityPacketAnalysis p hp hb g hg U z‖ ^ 2 ∂phaseVolume) := by
  classical
  let F := ContinuousLinearEquiv.refl ℝ Space
  let C := 1 + ‖spatialTranspose F.toContinuousLinearMap‖
  have hC : 0 < C := by dsimp only [C]; positivity
  have hFrame : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C := le_add_of_nonneg_left zero_le_one
  have hDet : LinearMap.det F.toLinearEquiv.toLinearMap = 1 := by
    change LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space) = 1
    exact LinearMap.det_id
  let E := cellEnergy 0 u₀
  have hE : 0 ≤ E := cellEnergy_nonneg 0 u₀
  obtain ⟨c, hc, ΛPoint, hΛPoint, χ₀, hχ₀, hχ₀c, _, _, _, _, _, φ, d, hd, _, _, _, hφ, hPoint⟩ :=
    hu.exists_intermediatePointDetector_at_firstHit_of_rootStrain hν.le hReset hκ
  obtain ⟨r, hr, R₀, hR₀, ψ, hK, hψ, hOuter⟩ :=
    hu.exists_rootPointDetector_retained_or_guard_payment_uniform hν hmean hReset hC hUpper hd base
      χ₀ hχ₀ hχ₀c φ (fun i => (hφ i).1)
  let K : Set V := {ξ | r ≤ ‖ξ‖} ∩ Metric.closedBall 0 R₀
  let p : V → ℝ := K.indicator (fun _ => 1)
  have hp : Measurable p := measurable_const.indicator hK.isClosed.measurableSet
  have hb (ξ : V) : |p ξ| ≤ 1 := by by_cases h : ξ ∈ K <;> simp [p, h]
  have hpZero (ξ : V) (hξ : ξ ∉ K) : p ξ = 0 := indicator_of_notMem hξ _
  have hpOne (ξ : V) (hξ : ξ ∈ K) : p ξ = 1 := indicator_of_mem hξ _
  have hKzero : (0 : V) ∉ K := fun h => hr.not_ge (by simpa only [mem_setOf_eq, norm_zero] using h.1)
  let M := 1 + ‖(affineEuclideanFrame F).toContinuousLinearMap‖
  let D := 1 + ‖(affineEuclideanFrame F).symm.toContinuousLinearMap‖
  obtain ⟨ρ, hρ, R, hρ₁, hR, hGap⟩ := exists_guardedAnnularModes_frequency_gap hr hR₀
    (show 0 < M by dsimp only [M]; positivity) (show 0 < D by dsimp only [D]; positivity)
  have hlo : 0 < ρ / 4 := div_pos hρ (by norm_num)
  have hhi : ρ / 4 ≤ R / 4 := div_le_div_of_nonneg_right (hρ₁.trans (by linarith)) (by norm_num)
  obtain ⟨δ, hδ, ΛInner, hΛInner, hInner⟩ := hOuter (ρ / 4) (R / 4) hlo hhi
  obtain ⟨ΛWhole, hΛWhole, hWhole⟩ := hu.exists_guard_cap_or_paid_before_point hν hmean hReset hρ
    (by linarith : 0 < R) hUpper base
  let B := 1 + ∑ i, ‖(ψ i).toLp 2 vol‖
  have hB : 0 < B := by dsimp only [B]; positivity
  let ε := d / (8 * B)
  have hε : 0 < ε := div_pos hd (by positivity)
  obtain ⟨ΛRead, _, hRead⟩ := exists_sqrtRootCutoff_guarded_read_inputs (upper := upper)
    χ₀ hχ₀c χWide hWide hWideReal hWideAbs hWideOne hC.le hE (half_pos hr) hε hK p hp hb hpZero g hg
  obtain ⟨ΛCell, _, hCell⟩ := exists_rootSqrtCutoff_fits_centered_cell χWide hWide
    (norm_nonneg F.toContinuousLinearMap)
  let cap := Real.sqrt (2 * (3 * C ^ 2 * upper ^ 2 + ε ^ 2))
  have hCapPos : 0 < cap := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨n, hMass⟩ := exists_rootVelocityPacketMass_ball_of_finiteDetectors_projected_cap (d := d / 4)
    p hp hb g hg hK hpOne (fun i => (ψ i).toLp 2 vol) hψ (div_pos hd (by norm_num)) hCapPos
  let aMin := max (max ΛWhole ΛRead) (max ΛCell (ΛInner / (ρ / 4)))
  obtain ⟨ΛRate, hRate⟩ := eventually_atTop.mp (tendsto_atTop.1
    (tendsto_rpow_atTop (show (0 : ℝ) < 5 / 9 by norm_num)) (2 * aMin))
  let Λ := max ΛPoint ΛRate
  let mass := ((d / 4) / B / 2) ^ 2
  refine ⟨c, hc, Λ, hΛPoint.trans (le_max_left _ _), ρ, hρ, R, hR, δ, hδ, p, hp, hb, K, hK, hKzero,
    hpZero, n, mass, sq_pos_of_pos (half_pos (div_pos (div_pos hd (by norm_num)) hB)), ?_⟩
  intro root hRoot high low hLow hHigh t ht x hStrain
  obtain ⟨j, hj, hjlo, hjhi, q, hq, center, hCenter, hCross, hCap, hEarlier, W, hW, _, i, hWread⟩ :=
    hPoint root ((le_max_left _ _).trans hRoot) high hLow hHigh t ht x hStrain base
  refine ⟨j, hj, hjlo, hjhi, q, hq, center, hCenter, hCross, hCap, hEarlier, ?_⟩
  let a := periodicDyadicScale j
  let S := periodicIntermediateDyadicModes low high j
  let O := guardedAnnularModes ρ R j
  have ha := periodicDyadicScale_pos j
  have hamin : aMin ≤ a := ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((mul_comm aMin 2).le.trans (hRate root ((le_max_right _ _).trans hRoot)))).trans hjlo
  have hWholeScale := ((le_max_left ΛWhole ΛRead).trans (le_max_left _ _)).trans hamin
  have hReadScale := ((le_max_right ΛWhole ΛRead).trans (le_max_left _ _)).trans hamin
  have hCellScale := ((le_max_left ΛCell (ΛInner / (ρ / 4))).trans (le_max_right _ _)).trans hamin
  have hInnerScale : ΛInner ≤ (ρ / 4) * a := by
    have h := (div_le_iff₀ hlo).mp (show ΛInner / (ρ / 4) ≤ a from
      ((le_max_right ΛCell (ΛInner / (ρ / 4))).trans (le_max_right _ _)).trans hamin)
    exact h.trans_eq (mul_comm a (ρ / 4))
  have hqt : q < T := hq.2.trans ht.2
  have hOzero : (0 : WaveVector) ∉ O := fun h => (mem_guardedAnnularModes.mp h).1 rfl
  have hOlo (k : WaveVector) (hk : k ∈ O) : ρ * a ≤ frequencyMagnitude k := (mem_guardedAnnularModes.mp hk).2.1
  have hOhi (k : WaveVector) (hk : k ∈ O) : frequencyMagnitude k ≤ R * a := (mem_guardedAnnularModes.mp hk).2.2
  rcases hWhole hWholeScale hq.1.le hqt O hOzero hOlo hOhi with hUpperO | hPaid
  · have hqreg : q ∈ Ico 0 T := ⟨hReset.1.trans hq.1.le, hqt⟩
    let w (y : Space) := u (y, q)
    have hw := hu.smoothPeriodicSolenoidal_slice hqreg
    let corner (i : Fin 3) := center i - 1 / 2
    have hCellFit := hCell a hCellScale F center le_rfl
    have hCellE : cellEnergy corner w ≤ E := (cellEnergy_le_initial hu hν.le hqreg corner).trans_eq
      ((velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 corner).unique
        (velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 0))
    have hGapLive (ξ : V) (hξ : ξ ∈ K) (k : WaveVector) (hk : k ∉ O) :
        r / 2 ≤ ‖ξ - (periodicAffineEuclideanLinearPart a F).adjoint (euclideanWaveVector k)‖ := by
      have hloξ : r ≤ ‖ξ‖ := hξ.1
      have hhiξ : ‖ξ‖ ≤ R₀ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hξ.2
      have hUnit : periodicDyadicScale j / periodicDyadicScale j = 1 := div_self ha.ne'
      have h := hGap ha F (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one) j ξ
        (by simpa only [hUnit, mul_one] using hloξ)
        (by simpa only [hUnit, mul_one] using hhiξ) k hk
      simpa only [hUnit, mul_one] using h
    obtain ⟨U, hU⟩ := exists_centered_expandingCutoff_packet χWide hWide ha center w hw.1.continuous
    obtain ⟨UO, hUO⟩ := exists_centered_expandingCutoff_packet χWide hWide ha center
      (periodicTerminalAnnularVelocity O w) (smooth_periodicTerminalAnnularVelocity _ _).continuous
    obtain ⟨US, hUS⟩ := exists_centered_expandingCutoff_packet χWide hWide ha center
      (periodicTerminalAnnularVelocity S w) (smooth_periodicTerminalAnnularVelocity _ _).continuous
    have hradius := Real.sqrt_pos.mpr ha
    let η (y : V) := (dilatedSpatialCutoff χWide (Real.sqrt a) hradius.ne' y).re
    have hPos (y : V) : affinePosition a center F (chart y) = center + a⁻¹ • chart y := by
      change a⁻¹ • chart y + center = _
      exact add_comm _ _
    have hField (f : Space → Space) (cut : V → ℝ) (y : V) :
        complexAffineVelocity (cut y • (a⁻¹ • spatialTranspose F.toContinuousLinearMap
          (f (affinePosition a center F (chart y))))) =
          complexAffineVelocity (cut y • (a⁻¹ • f (center + a⁻¹ • chart y))) := by
      rw [hPos, spatialTranspose_refl_apply]
    have hConvert (f : Space → Space) (cut : V → ℝ) (z : Packet)
        (hz : ∀ᵐ y ∂vol, z y = complexAffineVelocity (cut y • (a⁻¹ • f (center + a⁻¹ • chart y)))) :
        ∀ᵐ y ∂vol, z y = complexAffineVelocity (cut y • (a⁻¹ • spatialTranspose F.toContinuousLinearMap
          (f (affinePosition a center F (chart y))))) := hz.mono fun y hy => hy.trans (hField f cut y).symm
    have hu' := hConvert w η U (by simpa only [η, dilatedSpatialCutoff_apply] using hU)
    have hO' := hConvert (periodicTerminalAnnularVelocity O w) η UO
      (by simpa only [η, dilatedSpatialCutoff_apply] using hUO)
    have hS' := hConvert (periodicTerminalAnnularVelocity S w) η US
      (by simpa only [η, dilatedSpatialCutoff_apply] using hUS)
    have hs' := hConvert (periodicTerminalAnnularVelocity S w) χ₀ W hW
    have hSym := neg_mem_guardedAnnularModes ρ R j
    obtain ⟨hPlateau, hCellWide, hExterior, hProjected⟩ :=
      hRead hReadScale hradius center corner F hDet hFrame hCellFit hw hCellE O hSym hUpperO hGapLive U UO hu' hO'
    have hSO : S ⊆ O := by
      intro k hk
      have h := (mem_periodicIntermediateDyadicModes.mp hk).2.2
      have hk₀ : k ≠ 0 := by
        intro he
        have hzero := h.1
        rw [he, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hzero
        exact ha.not_ge hzero
      exact mem_guardedAnnularModes.mpr ⟨hk₀,
        (mul_le_of_le_one_left ha.le hρ₁).trans h.1,
        h.2.le.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)⟩
    have hModes (k : WaveVector) (hk : k ∈ O) :
        4 * ((ρ / 4) * a) ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ 4 * ((R / 4) * a) := by
      simpa only [show 4 * ((ρ / 4) * a) = ρ * a by ring, show 4 * ((R / 4) * a) = R * a by ring]
        using And.intro (hOlo k hk) (hOhi k hk)
    have hAdj := affinePhysicalLeray_adjoint_eq_self_of_euclidean (ContinuousLinearEquiv.refl ℂ C³)
      ((φ i).toLp 2 vol) (mem_annularEuclideanSolenoidalBand.mp (hφ i).2.2).2
    let P := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let f := (φ i).toLp 2 vol
    have hPair : ⟪P W, f⟫_ℝ = (⟪W, f⟫_ℂ).re := by
      calc
        _ = ⟪W, P.adjoint f⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right P W f).symm
        _ = _ := by rw [show P.adjoint f = f from hAdj]; rfl
    have hReadW : d ≤ |(⟪W, f⟫_ℂ).re| := by
      rw [← hPair]
      exact hWread (ContinuousLinearEquiv.refl ℂ C³)
    have hηcont : Continuous η := Complex.continuous_re.comp (dilatedSpatialCutoff χWide _ _).continuous
    have hηabs (y : V) : |η y| ≤ 1 := by simpa only [η, dilatedSpatialCutoff_apply] using hWideAbs ((Real.sqrt a)⁻¹ • y)
    rcases hInner ha hInnerScale hq.1.le hqt hSO (neg_mem_periodicIntermediateDyadicModes low high j)
      hSym hModes center corner F hDet hFrame η hηcont hηabs hPlateau hCellWide p hp hb hpOne
      U UO US W hu' hO' hS' hs' hUpperO hExterior i hReadW with hKeep | hPaidInner
    · exact Or.inr (Or.inr ⟨U, hU, hMass i U hProjected hKeep⟩)
    · right
      left
      obtain ⟨b, v, hL, hR', hLo, hHi, hScale, hHit, hWidth⟩ := hPaidInner
      have hSame : 4 * ((R / 4) * periodicDyadicScale j) = R * periodicDyadicScale j := by ring
      have hScaleUpper : v.scale ≤ R * periodicDyadicScale j := by simpa only [hSame] using hHi
      exact ⟨b, v, hL, hR', hLo, hScaleUpper, hScale, hHit, hWidth⟩
  · exact Or.inl hPaid

#print axioms SolvesOn.exists_wholeRootPacketMass_or_guard_payment_of_rootStrain

end NavierStokes
