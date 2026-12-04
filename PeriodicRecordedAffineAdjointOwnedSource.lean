import PeriodicRecordedAffineAdjointReset
import AnnularOwnedCrossing

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 6500000 in
/-- The registered velocity detector's affine terminal comparison, exact
    adjoint reset, and mild balance give a charged leakage or a strict
    ownership-normalized source crossing in the bounded last-lower window. -/
theorem SolvesOn.exists_recordedVelocity_affineAdjoint_ownedSource
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T ν reset E κ lower upper cap : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : reset ∈ Ico 0 T)
    (hE : 0 ≤ E) (hκ : 0 < κ) (hlower : 0 < lower) (hupper : lower < upper) (hcap : 0 ≤ cap)
    {testBound : ℝ} (htestBound : 0 < testBound)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ Λ ≥ (1 : ℝ), ∃ S > (0 : ℝ),
    let amplitude := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
    let C := Real.sqrt (testBound ^ 2 * (amplitude ^ 2 / (2 * κ)))
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ {origin a b cutoff frontier : ℝ} {P : Finset OwnershipInputPacketIndex}, a ≤ b →
      physicalTime scale origin a = reset →
      HeatInputVelocityParent u reset (physicalTime scale origin b) cutoff frontier P →
      let D := ownershipInputClusterModes P
      ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
        (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
        (∀ t ∈ Ico reset (physicalTime scale origin b),
          ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))‖ <
          (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, physicalTime scale origin b)))).re) ∧
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (U z : ℝ → Packet) (φ : Packet)
        (error : ℝ) (test : ℝ → H),
        let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        let w (t : ℝ) := L (z t)
        let value (t : ℝ) := ⟪U t, w t⟫_ℝ
        (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
          ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ᵐ y ∂(volume : Measure V), U a y = complexAffineVelocity
          (χ y • affineOneForm (physicalTime scale origin) center
            (parabolicFrame (fun _ => scale) F) u (chart y, a))) →
        ContinuousOn U (Icc a b) → ContinuousOn z (Icc a b) →
        (∀ t ∈ Icc a b, ‖U t‖ ≤ cap) → ‖φ‖ ≤ 1 → L φ = φ → z b = φ →
        (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
          Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        |⟪U b, φ⟫_ℝ - Real.sqrt (scale : ℝ) *
          (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, physicalTime scale origin b)))).re| ≤ error →
        upper + error ≤ Real.sqrt (scale : ℝ) * (Real.sqrt frontier / (4 * cutoff)) →
        ContinuousOn test (Icc a b) → (∀ t ∈ Icc a b, ‖test t‖ ≤ testBound * ‖w t‖) →
        ∀ {N : ℕ}, 0 < N → ∀ (source : ℝ → H) (leakage : Fin N → ℝ → ℝ),
          ContinuousOn source (Icc a b) →
          (∀ q ∈ Ioo a b, value b - value q =
            (∫ t in q..b, ⟪source t, test t⟫_ℝ) + ∑ j, leakage j q) →
          ∃ q ∈ Ioo a b, |value q| = lower ∧ (∀ t ∈ Ioc q b, lower < |value t|) ∧ b - q < S ∧
            ((∃ j, (upper - lower) / (2 * (N : ℝ)) ≤ |leakage j q|) ∨
              ∃ t ∈ Ioo q b, ∃ k : ℝ, 1 ≤ k ∧
                let G (x : ℝ) := k • test x
                let μ := (volume : Measure ℝ).restrict (Ioc q t)
                (∃ hG : MemLp G 2 μ, ‖hG.toLp G‖ = C) ∧
                |∫ x in q..t, ⟪source x, G x⟫_ℝ| = k * ((upper - lower) / 4) ∧
                (∀ r ∈ Ico q t, |∫ x in q..r, ⟪source x, G x⟫_ℝ| < k * ((upper - lower) / 4))) := by
  let amp := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
  let C := Real.sqrt (testBound ^ 2 * (amp ^ 2 / (2 * κ)))
  have hamp : 0 < amp := by dsimp only [amp]; positivity
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  let envelope (t : ℝ) := (cap * amp) * Real.exp (-κ * t)
  have htime : Tendsto (fun t : ℝ => κ * t) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [eventually_ge_atTop (x / κ)] with t ht
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp ht
  have hdecay : Tendsto envelope atTop (𝓝 0) := by
    simpa only [envelope, Function.comp_apply, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp htime).const_mul (cap * amp)
  obtain ⟨S, hS, hsource⟩ := exists_uniform_annular_ownedSource_of_decay
    (H := H) hlower hupper hC envelope hdecay
  obtain ⟨Λ, hΛ, _, _, hstage⟩ :=
    hu.exists_recordedVelocity_affineAdjoint_lastLower hr hE hκ hlower hupper hcap χ hχ hc
  refine ⟨Λ, hΛ, S, hS, ?_⟩
  intro amplitude calibration scale hscale origin a b cutoff frontier P hab hreset hparent D
  obtain ⟨v, hv, hsol, hunit, hfirst, hpair⟩ := hstage scale hscale hab hreset hparent
  refine ⟨v, hv, hsol, hunit, hfirst, ?_⟩
  intro center F U z φ error test L w value hF hUa hUc hzc hsize hφ hL hterm hmetric hcompare hthreshold
    hTest hTbound N hN source leakage hSource hBalance
  obtain ⟨hsmall, hvalue, hbound, henergy, _⟩ :=
    hpair center F U z φ error hF hUa hUc hzc hsize hφ hL hterm hmetric hcompare hthreshold
  have hw : ContinuousOn w (Icc a b) := L.continuous.comp_continuousOn hzc
  have htestEnergy : (∫ t in a..b, ‖test t‖ ^ 2) ≤ testBound ^ 2 * (amp ^ 2 / (2 * κ)) := by
    calc
      _ ≤ ∫ t in a..b, testBound ^ 2 * ‖w t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on hab ((hTest.norm.pow 2).intervalIntegrable_of_Icc hab)
          (((hw.norm.pow 2).const_mul (testBound ^ 2)).intervalIntegrable_of_Icc hab)
        intro t ht
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hTbound t ht) 2
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hMem : MemLp test 2 μ :=
    (memLp_two_iff_integrable_sq_norm ((hTest.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      ((hTest.norm.pow 2).intervalIntegrable_of_Icc hab).1
  have hnorm : ((eLpNorm test 2 μ).toReal) ^ 2 = ∫ t in a..b, ‖test t‖ ^ 2 := calc
    _ = ‖hMem.toLp test‖ ^ 2 := by rw [Lp.norm_toLp]
    _ = ∫ t, ‖(hMem.toLp test) t‖ ^ 2 ∂μ := (integral_sq_norm_lp_eq _).symm
    _ = ∫ t in a..b, ‖test t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab]
      apply integral_congr_ae
      filter_upwards [hMem.coeFn_toLp] with t ht
      rw [ht]
  have hCap : (eLpNorm test 2 μ).toReal ≤ C := by
    apply Real.le_sqrt_of_sq_le
    exact hnorm.trans_le htestEnergy
  exact hsource hab hN value (hUc.inner hw) (hsmall.trans (half_lt_self hlower)) hvalue hbound
    source test leakage hSource hTest hMem hCap hBalance

#print axioms SolvesOn.exists_recordedVelocity_affineAdjoint_ownedSource

end NavierStokes
