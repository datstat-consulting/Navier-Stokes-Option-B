import PeriodicRecurrentAnnularPrefixCap
import PeriodicRecurrentAnnularSeedEnvelope
import PeriodicAffineOwnedReceiverEnergyCap
import PeriodicAffineCutoffMovingCoreCell
import PeriodicRecordedAffineAnnularFactoredForces

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

/-- The physical receiver in the low-error pairing uses the cutoff
    and the real readout of the actual projected adjoint. -/
theorem sum_sq_terminalAnnularAdjointReceiver_chart_le
    {a b E κ : ℝ} (hab : a ≤ b) (hE : 0 ≤ E) (hκ : 0 ≤ κ)
    (χ : V → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (F : ℝ → Space ≃L[ℝ] Space) (z : ℝ → Packet) (φ : Packet) (hφ : ‖φ‖ ≤ 1)
    (hFrames : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E)
    (hDecay : ∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
      Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b))
    (hRep : ∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) :
    let θ (t : ℝ) (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Ψ (chart.symm y, t))
    let Q := Real.sqrt 3 * (E * ‖complexPacketRealVelocity‖) *
      (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2)
    ∀ t ∈ Icc a b, (∑ i : Fin 3, ∫ y, |F t (θ t y) i| ^ 2) ≤ Q ^ 2 := by
  intro θ Q t ht
  have h := (sqrt_sum_sq_cutoffProjectedAdjoint_chart_le_of_dualMetricDecay hab hκ
    (hχ.comp chart.symm.continuous) (hχc.comp_homeomorph chart.symm.toHomeomorph)
    (A := 1) zero_le_one (fun y => hχ₁ (chart.symm y)) hE F z φ hφ hFrames hDecay Ψ hΨ hRep).2 t ht
  have hSqrt : Real.sqrt (∑ i : Fin 3, ∫ y, |F t (θ t y) i| ^ 2) ≤ Q := by
    simpa only [θ, Q, mul_one] using h
  have hNonneg : 0 ≤ ∑ i : Fin 3, ∫ y, |F t (θ t y) i| ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _
  calc
    _ = (Real.sqrt (∑ i : Fin 3, ∫ y, |F t (θ t y) i| ^ 2)) ^ 2 := (Real.sq_sqrt hNonneg).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5100000 in
/-- The exact low commutator in the annular cutoff momentum is below
    the assigned tolerance on a bounded strip of the seeded retest. The
    cutoff may depend on scale when its support fits in the physical cell. -/
theorem SolvesOn.exists_abs_terminalAnnularCutoffLowError_work_lt_of_seededPrefix_of_oneCell
    {T ν R lo hi ratio R₀ E κ width δ terminal : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hlo : 0 < lo) (hhi : hi < 768 * R) (hRatio : 0 < ratio) (hR₀ : 0 ≤ R₀)
    (hE : 0 ≤ E) (hκ : 0 ≤ κ) (hδ : 0 < δ) (hTerminal : 0 ≤ terminal) :
    let Q := Real.sqrt 3 * (E * ‖complexPacketRealVelocity‖) *
      (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2)
    let C := 6 * (R₀ + 1) * Real.sqrt ((5 : ℝ) ^ 3 * cellEnergy 0 u₀) * Q *
      Real.sqrt (ratio * (3 * terminal / 4))
    ∃ Λroot ≥ (1 : ℝ), ∃ Λscale ≥ (1 : ℝ),
      ∀ {r s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
        {seeds : Finset WaveVector}
        {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
        {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
        {ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent},
        ret.SeedEnergyBound terminal → active ⊆ ret.events → r ∈ Ico 0 T → s < T →
        recurrentAnnularSeedEnvelope R root ⊆ seeds → Λroot ≤ root →
        ∀ {q : ℝ}, q ∈ Ioo r s →
          (∀ t ∈ Icc r q,
            root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) →
        ∀ (scale : ℝˣ), Λscale ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root → R₀ * (scale : ℝ) ≤ hi * root →
        ∀ {a b origin ρ : ℝ}, a ≤ b → b - a ≤ width → lo * root ≤ ρ →
        ∀ (O : Finset WaveVector), (∀ n, -n ∈ O ↔ n ∈ O) →
          (∀ n ∈ O, ρ ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ R₀ * (scale : ℝ)) →
        ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
          MapsTo (physicalTime scale origin) (Icc a b) (Icc r q) →
          (∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
          (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        ∀ (χ : V → ℝ), Continuous χ → HasCompactSupport χ → (∀ y, |χ y| ≤ 1) →
        let χS (y : Space) := χ (chart.symm y)
        (∀ t ∈ Icc a b, tsupport χS ⊆ affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
        ∀ (z : ℝ → Packet) (φ : Packet), ‖φ‖ ≤ 1 →
          (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
            Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        ∀ (Ψ : V × ℝ → C³), ContinuousOn Ψ (univ ×ˢ Icc a b) →
          (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[(volume : Measure V)]
            (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
        let M := (scale : ℝ) ^ (5 / 9 : ℝ)
        let work := ∫ t in a..b, ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
          (periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))
        O ⊆ seeds ∧ |work| ≤ C * (scale : ℝ) ^ (-(1 / 6) : ℝ) * (b - a) ∧ |work| < δ := by
  intro Q C
  have hC : 0 ≤ C := by dsimp only [C, Q]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨Λroot, hΛroot, hEnvelope⟩ := exists_recurrentAnnularSeedEnvelope_contains_annulus_and_collar
    (γ := (5 / 9 : ℝ)) hlo hhi hRatio (by norm_num) (by norm_num)
  have hLimit : Tendsto (fun x : ℝ => (C * width) * x ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul (C * width)
  obtain ⟨Λwork, hΛwork⟩ := eventually_atTop.mp ((tendsto_order.mp hLimit).2 δ hδ)
  let Λscale := max 1 Λwork
  refine ⟨Λroot, hΛroot, Λscale, le_max_left _ _, ?_⟩
  intro r s root B floor charge detector testConstant aboveTestConstant ledger payment seeds original regs basePoint
    ret active hSeed hActive hr hs hBorn hRoot q hq hPrefix scale hLarge hCompare hUpper a b origin ρ hab hShort
    hρ O hO hBand F center corner hTime hdet hFrames χ hχ hχc hχ₁ χS hCell z φ hφ hDecay Ψ hΨ hRep M work
  have hScale : 1 ≤ (scale : ℝ) := (le_max_left _ _).trans hLarge
  have hScalePos := zero_lt_one.trans_le hScale
  obtain ⟨hAnnulus, hCollar⟩ := hEnvelope root hRoot
  have hSeedO : O ⊆ seeds :=
    (hAnnulus O (fun n hn => ⟨hρ.trans (hBand n hn).1, (hBand n hn).2.trans hUpper⟩)).trans hBorn
  obtain ⟨hM, hD⟩ := hCollar hScalePos.le hCompare hρ hUpper
  let θ (t : ℝ) (y : Space) := χS y • complexPacketRealVelocity (Ψ (chart.symm y, t))
  have hReceiver := sum_sq_terminalAnnularAdjointReceiver_chart_le hab hE hκ χ hχ hχc hχ₁
    F z φ hφ hFrames hDecay Ψ hΨ hRep
  have hθ (t : ℝ) (ht : t ∈ Icc a b) : Continuous (θ t) := by
    have hSlice : Continuous (fun y : V => Ψ (y, t)) :=
      continuousOn_univ.mp (hΨ.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨mem_univ _, ht⟩))
    exact (hχ.comp chart.symm.continuous).smul
      (complexPacketRealVelocity.continuous.comp (hSlice.comp chart.symm.continuous))
  have hθsupport (t : ℝ) : tsupport (θ t) ⊆ tsupport χS := by
    apply closure_minimal _ (isClosed_tsupport χS)
    intro y hy
    by_contra hOut
    exact hy (by simp only [θ, image_eq_zero_of_notMem_tsupport hOut, zero_smul])
  have hθc (t : ℝ) (_ : t ∈ Icc a b) : HasCompactSupport (θ t) :=
    (hχc.comp_homeomorph chart.symm.toHomeomorph).of_isClosed_subset (isClosed_tsupport _) (hθsupport t)
  have hEstimate := RecurrentBlockBandExit.RegeneratedRetest.abs_annularLowCommutator_work_le_of_maskPrefix
    hSeed hActive hν hr hs hTerminal hq hPrefix hab hScale hCompare hM hR₀ hQ O hO hBand F center corner θ
    hTime hdet hθ hθc (fun t ht => (hθsupport t).trans (hCell t ht)) hReceiver (hD.trans hBorn)
  let pull (t : ℝ) := (scale : ℝ)⁻¹ • (F t).toContinuousLinearMap
  let w (t : ℝ) (x : Space) := u (x, physicalTime scale origin t)
  let low (t : ℝ) := periodicTerminalAnnularLowCommutator O (periodicLowFrequencyVelocity M (w t)) (w t)
  let force (t : ℝ) (y : Space) :=
    spatialTranspose (pull t) ((scale : ℝ)⁻¹ ^ 2 • low t (pull t y + center t))
  have hEq : work = ∫ t in a..b, ∫ y : Space, dotVelocity (θ t y) (force t y) := by
    apply intervalIntegral.integral_congr
    intro t _
    change (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))) =
        ∫ y : Space, dotVelocity (θ t y) (force t y)
    rw [← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp chart.toHomeomorph.measurableEmbedding
      (fun y : Space => dotVelocity (θ t y) (force t y))]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have hForce (x : Space) :
        periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (x, t) = χS x • force t x := by
      simp only [periodicTerminalAnnularCutoffLowError, parabolicFrame_toCLM, parabolicFrame_apply,
        force, pull, low, w, ContinuousLinearMap.smul_apply]
      rfl
    change dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t)) =
        dotVelocity (θ t (chart y)) (force t (chart y))
    rw [hForce]
    simp only [θ, χS, chart.symm_apply_apply, dotVelocity, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hWork : |work| ≤ C * (scale : ℝ) ^ (-(1 / 6) : ℝ) * (b - a) := by
    rw [hEq]
    exact hEstimate
  refine ⟨hSeedO, hWork, hWork.trans_lt ?_⟩
  calc
    _ ≤ C * (scale : ℝ) ^ (-(1 / 6) : ℝ) * width :=
      mul_le_mul_of_nonneg_left hShort (mul_nonneg hC (Real.rpow_nonneg hScalePos.le _))
    _ = (C * width) * (scale : ℝ) ^ (-(1 / 6) : ℝ) := by ring
    _ < δ := hΛwork scale ((le_max_right _ _).trans hLarge)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5100000 in
/-- The exact low commutator in the annular cutoff momentum is below
    the assigned tolerance on a bounded terminal strip of the original
    retest. The retained envelope supplies the enlarged annulus. -/
theorem SolvesOn.exists_abs_terminalAnnularCutoffLowError_work_lt_of_seededPrefix
    {T ν R lo hi ratio R₀ E κ width δ terminal : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hlo : 0 < lo) (hhi : hi < 768 * R) (hRatio : 0 < ratio) (hR₀ : 0 ≤ R₀)
    (hE : 0 ≤ E) (hκ : 0 ≤ κ) (hδ : 0 < δ) (hTerminal : 0 ≤ terminal)
    (χ : V → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ₁ : ∀ y, |χ y| ≤ 1) :
    let χS (y : Space) := χ (chart.symm y)
    let Q := Real.sqrt 3 * (E * ‖complexPacketRealVelocity‖) *
      (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2)
    let C := 6 * (R₀ + 1) * Real.sqrt ((5 : ℝ) ^ 3 * cellEnergy 0 u₀) * Q *
      Real.sqrt (ratio * (3 * terminal / 4))
    ∃ Λroot ≥ (1 : ℝ), ∃ Λscale ≥ (1 : ℝ),
      ∀ {r s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
        {seeds : Finset WaveVector}
        {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
        {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
        {ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent},
        ret.SeedEnergyBound terminal → active ⊆ ret.events → r ∈ Ico 0 T → s < T →
        recurrentAnnularSeedEnvelope R root ⊆ seeds → Λroot ≤ root →
        ∀ {q : ℝ}, q ∈ Ioo r s →
          (∀ t ∈ Icc r q,
            root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) →
        ∀ (scale : ℝˣ), Λscale ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root → R₀ * (scale : ℝ) ≤ hi * root →
        ∀ {a b origin ρ : ℝ}, a ≤ b → b - a ≤ width → lo * root ≤ ρ →
        ∀ (O : Finset WaveVector), (∀ n, -n ∈ O ↔ n ∈ O) →
          (∀ n ∈ O, ρ ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ R₀ * (scale : ℝ)) →
        ∀ (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space),
          MapsTo (physicalTime scale origin) (Icc a b) (Icc r q) →
          (∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
          (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        ∀ (z : ℝ → Packet) (φ : Packet), ‖φ‖ ≤ 1 →
          (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
            Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        ∀ (Ψ : V × ℝ → C³), ContinuousOn Ψ (univ ×ˢ Icc a b) →
          (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[(volume : Measure V)]
            (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
        let M := (scale : ℝ) ^ (5 / 9 : ℝ)
        let work := ∫ t in a..b, ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
          (periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))
        O ⊆ seeds ∧ |work| ≤ C * (scale : ℝ) ^ (-(1 / 6) : ℝ) * (b - a) ∧ |work| < δ := by
  intro χS Q C
  obtain ⟨Λroot, hΛroot, Λwork, hΛwork, hWork⟩ :=
    hu.exists_abs_terminalAnnularCutoffLowError_work_lt_of_seededPrefix_of_oneCell (width := width)
      hν hlo hhi hRatio hR₀ hE hκ hδ hTerminal
  obtain ⟨Rχ, hRχ⟩ := hχc.exists_bound_of_continuousOn continuous_id.continuousOn
  let radius := max 0 Rχ
  have hRadius : 0 ≤ radius := le_max_left _ _
  have hSupport : tsupport χ ⊆ Metric.closedBall (0 : V) radius := by
    intro y hy
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using (hRχ y hy).trans (le_max_right 0 Rχ))
  let Λscale := max Λwork (1 + 2 * (E * ‖chart.toContinuousLinearMap‖ * radius))
  refine ⟨Λroot, hΛroot, Λscale, hΛwork.trans (le_max_left _ _), ?_⟩
  intro r s root B floor charge detector testConstant aboveTestConstant ledger payment seeds original regs basePoint
    ret active hSeed hActive hr hs hBorn hRoot q hq hPrefix scale hLarge hCompare hUpper a b origin ρ hab hShort
    hρ O hO hBand F center hTime hdet hFrames z φ hφ hDecay Ψ hΨ hRep M work
  have hLarge' : Λwork ≤ (scale : ℝ) := (le_max_left _ _).trans hLarge
  have hScalePos := zero_lt_one.trans_le (hΛwork.trans hLarge')
  have hFit : 2 * (E * ‖chart.toContinuousLinearMap‖ * radius) < (scale : ℝ) :=
    (lt_one_add _).trans_le ((le_max_right _ _).trans hLarge)
  let corner (t : ℝ) (i : Fin 3) := center t i - 1 / 2
  have hCell := cutoff_support_fits_moving_centered_cells hScalePos hE hRadius hFit F center
    (fun t (ht : t ∈ Icc a b) => (hFrames t ht).1) χ hSupport
  exact hWork (ret := ret) (active := active) hSeed hActive hr hs hBorn hRoot hq hPrefix scale hLarge'
    hCompare hUpper hab hShort hρ O hO hBand F center corner hTime hdet hFrames χ hχ hχc hχ₁
    hCell z φ hφ hDecay Ψ hΨ hRep

#print axioms sum_sq_terminalAnnularAdjointReceiver_chart_le
#print axioms SolvesOn.exists_abs_terminalAnnularCutoffLowError_work_lt_of_seededPrefix_of_oneCell
#print axioms SolvesOn.exists_abs_terminalAnnularCutoffLowError_work_lt_of_seededPrefix

end NavierStokes
