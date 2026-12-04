import PeriodicCollarParentRegisteredOneCellTerminal
import PeriodicRecurrentAnnularOneCellCrossing
import PeriodicGuardedAnnularFrequencyGap
import FourierUnionChargedPacket

open Filter MeasureTheory Set
open scoped InnerProductSpace SchwartzMap

namespace NavierStokes
namespace RecurrentBlockBandExit.RegeneratedRetest

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet := (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5600000 in
/-- The same registered terminal packet and physical output section give
    the last-lower crossing on a Euclidean adjoint band that has a fixed
    buffer around every affine image of a retained physical Fourier mode.
    The band, reset threshold and window cap precede the registry. -/
theorem exists_registered_bufferedOneCell_lastLower_of_maskPrefix_uniform
    {T ν r terminal : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    (hν : 0 ≤ ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hr : r ∈ Ico 0 T) (hTerminal : 0 ≤ terminal)
    {lo hi L E frontier β Olo Ohi ratio : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hfrontier : 0 < frontier) (hβ : 0 < β) (hOlo : 0 < Olo) (hOhi : 0 ≤ Ohi) :
    ∃ K : Set V, IsCompact K ∧ ∃ radius > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∃ d > (0 : ℝ),
    (∀ ξ ∈ K, radius ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R) ∧
    ∃ upper > (0 : ℝ), ∀ κ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ S > (0 : ℝ),
      ∀ {s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
      {seeds : Finset WaveVector}
      {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
      {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
      {ret : RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent},
      ret.SeedEnergyBound terminal → active ⊆ ret.events → s < T →
      ∀ {q hit : ℝ}, q ∈ Ioo r s → hit < T →
        (∀ t ∈ Icc r q,
          root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) →
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root →
      ∀ (origin : ℝ) (O : Finset WaveVector), O ⊆ seeds → (∀ n, -n ∈ O ↔ n ∈ O) →
        (∀ n ∈ O, Olo * (scale : ℝ) ≤ frequencyMagnitude n ∧
          frequencyMagnitude n ≤ Ohi * (scale : ℝ)) →
      ∀ (χ : V → ℝ), Continuous χ → (∀ y, |χ y| ≤ 1) → (∀ y, |1 - χ y| ≤ 1) → HasCompactSupport χ →
        (∀ y : Space, ‖y‖ < β * (scale : ℝ) → χ (chart.symm y) = 1) →
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
        let a := normalizedTime scale origin r
        let b := normalizedTime scale origin q
        let J := Icc a b
        let W := annularEuclideanSolenoidalBand K
        let corner (τ : ℝ) : Space := fun i => center τ i - 1 / 2
        let clock := physicalTime scale origin
        let state (t : ℝ) (y : V) := complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
          spatialTranspose (F t).toContinuousLinearMap
            (periodicTerminalAnnularVelocity O (fun x => u (x, clock t))
              (affinePosition (scale : ℝ) (center t) (F t) (chart y)))))
        ContinuousOn center J → ContinuousOn (fun t => (F t).toContinuousLinearMap) J →
        (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
        (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ J, tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
        ∀ (H : Finset GridPhase),
          (∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
          (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint (center b)‖ ≤ L) →
          ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H) ⊆ O →
          AffineStrictParentAtLevel hu r hit ((scale : ℝ) * frontier) (periodicConvectionGridOwnershipInputs H, q) →
        ∀ (Aop : ℝ → Packet →L[ℝ] Packet),
          (∀ φ ∈ W, ∃ z : ℝ → Packet, z b = φ ∧
            (∀ t ∈ J, HasDerivWithinAt z ((Aop t).adjoint (z t)) J t) ∧
            (∀ t ∈ J, z t ∈ W) ∧
            (∀ t ∈ J, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
              Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖)) →
          a < b ∧ clock a = r ∧ clock b = q ∧ MapsTo clock J (Icc r q) ∧
          ∃ (φ : Packet) (z U : ℝ → Packet), φ ∈ W ∧ ‖φ‖ ≤ 1 ∧ z b = φ ∧
            (∀ t ∈ J, HasDerivWithinAt z ((Aop t).adjoint (z t)) J t) ∧ (∀ t ∈ J, z t ∈ W) ∧
            (∀ t ∈ J, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
              Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) ∧
            ContinuousOn U J ∧ (∀ t ∈ J, ∀ᵐ y ∂(volume : Measure V), U t y = state t y) ∧
            (∀ t ∈ J, ‖U t‖ ≤ Real.sqrt 3 * (‖spatialTranspose‖ * E) * Real.sqrt (ratio * (3 * terminal / 4))) ∧
            (∀ t ∈ J, ∀ k ∈ O, ∀ ξ ∉ K, d ≤ ‖ξ -
              (periodicAffineEuclideanLinearPart (scale : ℝ) (F t)).adjoint (euclideanWaveVector k)‖) ∧
            upper ≤ |⟪U b, φ⟫_ℝ| ∧
            ∃ t ∈ Ioo a b, clock t ∈ Ioo r q ∧ |⟪U t, z t⟫_ℝ| = upper / 2 ∧
              (∀ v ∈ Ioc t b, upper / 2 < |⟪U v, z v⟫_ℝ|) ∧ b - t < S ∧
              q - clock t < (scale : ℝ)⁻¹ ^ 2 * S := by
  obtain ⟨r₀, hr₀, K₀, hK₀, hK₀rad, A, hA, Λ₀, hΛ₀, hRegistered⟩ :=
    hu.exists_collared_registry_terminalPacket_oneCell hν hu₀ hr.1 hlo hhi hL hE hfrontier hβ
  obtain ⟨K, hK, hKsub, radius, hRadius, R, hR, d, hd, hKrad, hGuard⟩ :=
    exists_bufferedAnnularBand_of_periodic_section hK₀ hr₀ hK₀rad hOlo hOhi hE
  let upper := Real.sqrt frontier / (16 * hi * A)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hUpper : 0 < upper := by dsimp only [upper]; positivity
  refine ⟨K, hK, radius, hRadius, R, hR, d, hd, hKrad, upper, hUpper, ?_⟩
  intro κ hκ
  let W := annularEuclideanSolenoidalBand K
  letI : CompleteSpace W := (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  obtain ⟨Λ₁, hΛ₁, S, hS, hCross⟩ := exists_annularAffineAdjoint_lastLower_of_oneCell_maskPrefix_uniform
    (ratio := ratio) hν hr hTerminal W hOlo hE hκ (half_pos hUpper) (half_lt_self hUpper)
  let Λ := max Λ₀ Λ₁
  refine ⟨Λ, hΛ₀.trans (le_max_left _ _), S, hS, ?_⟩
  intro s root B floor charge detector testConstant aboveTestConstant ledger payment seeds original regs basePoint ret active
    hSeed hActive hs q hit hq hhit hPrefix scale hLarge hCompare origin O hSeedO hO hFloor χ hχ hχ₁ hχ₂ hχC hPlateau
    center F a b J W' corner clock state hcenter hF hdet hFrame hCell H hH hCenter hDO hEvent Aop hAdjoint
  have hScale := zero_lt_one.trans_le (hΛ₀.trans ((le_max_left _ _).trans hLarge))
  have ha : clock a = r := physicalTime_normalizedTime hScale.ne' origin r
  have hb : clock b = q := physicalTime_normalizedTime hScale.ne' origin q
  have hab : a < b := by
    dsimp only [a, b, normalizedTime]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hq.1 _) (sq_pos_of_pos hScale)
  have hClockT : MapsTo clock J (Ico 0 T) := fun t ht =>
    ⟨hr.1.trans (ha.symm.trans_le (physicalTime_monotone scale origin ht.1)),
      ((physicalTime_monotone scale origin ht.2).trans_eq hb).trans_lt (hq.2.trans hs)⟩
  obtain ⟨_, U₀, _, hU₀⟩ :=
    hu.exists_periodicTerminalAnnular_cutoff_L2 hab.le scale O χ hχ hχC center F hClockT hcenter hF
  have hbJ : b ∈ J := ⟨hab.le, le_rfl⟩
  have hTop : ∀ᵐ y ∂(volume : Measure V), U₀ b y = state b y := hU₀ b hbJ
  obtain ⟨Q, hBand₀, hφ, hRead⟩ := hRegistered scale ((le_max_left _ _).trans hLarge) (F b) (hdet b hbJ)
    (hFrame b hbJ).1 (hFrame b hbJ).2 H hH (center b) hCenter hhit hEvent
  let φ : Packet := A⁻¹ • (terminalChartSchwartzVelocity Q).toLp 2 volume
  have hBand : φ ∈ W := by
    have h := mem_annularEuclideanSolenoidalBand.mp hBand₀
    exact mem_annularEuclideanSolenoidalBand.mpr ⟨packetFourierBand_mono hKsub h.1, h.2⟩
  have hRead' : upper ≤ |⟪U₀ b, φ⟫_ℝ| := hRead O hO hDO χ hχ hχ₂ hPlateau (hCell b hbJ) (U₀ b)
    (by simpa only [state, hb] using hTop)
  obtain ⟨z, hzb, hz, hzW, hDecay⟩ := hAdjoint φ hBand
  have hFix (t : ℝ) (ht : t ∈ J) : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) = z t :=
    (mem_annularEuclideanSolenoidalBand.mp (hzW t ht)).2
  obtain ⟨hAB, hA, hB, hClock, U, hUc, hState, hUtop, hCap, hReset, hTopRead, hEnvelope, hEnergy,
      t, ht, hPhys, hAt, hAfter, hLength, hPhysicalLength⟩ := hCross hSeed hActive hs hq hPrefix scale ((le_max_right _ _).trans hLarge)
    hCompare origin O hSeedO hO (fun k hk => (hFloor k hk).1) χ hχ hχ₁ hχC center corner F hcenter hF hdet hFrame hCell (U₀ b) φ z
    hTop hRead' (fun t ht => (hz t ht).continuousWithinAt)
    (fun t ht => (hFix t ht).symm ▸ hzW t ht) hφ (mem_annularEuclideanSolenoidalBand.mp hBand).2 hzb hDecay
  have hTopRead' : upper ≤ |⟪U b, φ⟫_ℝ| := by rwa [hUtop]
  have hGap (τ : ℝ) (hτ : τ ∈ J) (k : WaveVector) (hk : k ∈ O) (ξ : V) (hξ : ξ ∉ K) :
      d ≤ ‖ξ - (periodicAffineEuclideanLinearPart (scale : ℝ) (F τ)).adjoint (euclideanWaveVector k)‖ :=
    hGuard hScale (F τ) (hFrame τ hτ).1 (hFrame τ hτ).2 k (hFloor k hk).1 (hFloor k hk).2 ξ hξ
  refine ⟨hAB, hA, hB, hClock, φ, z, U, hBand, hφ, hzb, hz, hzW, hDecay, hUc, hState,
    (fun τ hτ => (hCap τ hτ).1), hGap, hTopRead',
    t, ht, hPhys, ?_, ?_, hLength, hPhysicalLength⟩
  · simpa only [hFix t (Ioo_subset_Icc_self ht)] using hAt
  · intro v hv
    have hvJ : v ∈ J := ⟨ht.1.le.trans hv.1.le, hv.2⟩
    simpa only [hFix v hvJ] using hAfter v hv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5600000 in
/-- The fixed-registry form of the buffered one-cell crossing. -/
theorem exists_registered_bufferedOneCell_lastLower_of_maskPrefix
    {T ν r s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
    {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
    {ret : RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent} {terminal : ℝ}
    (hSeed : ret.SeedEnergyBound terminal) (hActive : active ⊆ ret.events) (hν : 0 ≤ ν)
    (hu₀ : SmoothPeriodicSolenoidal u₀) (hr : r ∈ Ico 0 T) (hs : s < T) (hTerminal : 0 ≤ terminal)
    {lo hi L E frontier β Olo Ohi ratio : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hfrontier : 0 < frontier) (hβ : 0 < β) (hOlo : 0 < Olo) (hOhi : 0 ≤ Ohi) :
    ∃ K : Set V, IsCompact K ∧ ∃ radius > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∃ d > (0 : ℝ),
    (∀ ξ ∈ K, radius ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R) ∧
    ∃ upper > (0 : ℝ), ∀ κ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ S > (0 : ℝ),
      ∀ {q hit : ℝ}, q ∈ Ioo r s → hit < T →
        (∀ t ∈ Icc r q,
          root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) →
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root →
      ∀ (origin : ℝ) (O : Finset WaveVector), O ⊆ seeds → (∀ n, -n ∈ O ↔ n ∈ O) →
        (∀ n ∈ O, Olo * (scale : ℝ) ≤ frequencyMagnitude n ∧
          frequencyMagnitude n ≤ Ohi * (scale : ℝ)) →
      ∀ (χ : V → ℝ), Continuous χ → (∀ y, |χ y| ≤ 1) → (∀ y, |1 - χ y| ≤ 1) → HasCompactSupport χ →
        (∀ y : Space, ‖y‖ < β * (scale : ℝ) → χ (chart.symm y) = 1) →
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
        let a := normalizedTime scale origin r
        let b := normalizedTime scale origin q
        let J := Icc a b
        let W := annularEuclideanSolenoidalBand K
        let corner (τ : ℝ) : Space := fun i => center τ i - 1 / 2
        let clock := physicalTime scale origin
        let state (t : ℝ) (y : V) := complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
          spatialTranspose (F t).toContinuousLinearMap
            (periodicTerminalAnnularVelocity O (fun x => u (x, clock t))
              (affinePosition (scale : ℝ) (center t) (F t) (chart y)))))
        ContinuousOn center J → ContinuousOn (fun t => (F t).toContinuousLinearMap) J →
        (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
        (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ J, tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
        ∀ (H : Finset GridPhase),
          (∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
          (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint (center b)‖ ≤ L) →
          ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H) ⊆ O →
          AffineStrictParentAtLevel hu r hit ((scale : ℝ) * frontier) (periodicConvectionGridOwnershipInputs H, q) →
        ∀ (Aop : ℝ → Packet →L[ℝ] Packet),
          (∀ φ ∈ W, ∃ z : ℝ → Packet, z b = φ ∧
            (∀ t ∈ J, HasDerivWithinAt z ((Aop t).adjoint (z t)) J t) ∧
            (∀ t ∈ J, z t ∈ W) ∧
            (∀ t ∈ J, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
              Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖)) →
          a < b ∧ clock a = r ∧ clock b = q ∧ MapsTo clock J (Icc r q) ∧
          ∃ (φ : Packet) (z U : ℝ → Packet), φ ∈ W ∧ ‖φ‖ ≤ 1 ∧ z b = φ ∧
            (∀ t ∈ J, HasDerivWithinAt z ((Aop t).adjoint (z t)) J t) ∧ (∀ t ∈ J, z t ∈ W) ∧
            (∀ t ∈ J, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
              Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) ∧
            ContinuousOn U J ∧ (∀ t ∈ J, ∀ᵐ y ∂(volume : Measure V), U t y = state t y) ∧
            (∀ t ∈ J, ‖U t‖ ≤ Real.sqrt 3 * (‖spatialTranspose‖ * E) * Real.sqrt (ratio * (3 * terminal / 4))) ∧
            (∀ t ∈ J, ∀ k ∈ O, ∀ ξ ∉ K, d ≤ ‖ξ -
              (periodicAffineEuclideanLinearPart (scale : ℝ) (F t)).adjoint (euclideanWaveVector k)‖) ∧
            upper ≤ |⟪U b, φ⟫_ℝ| ∧
            ∃ t ∈ Ioo a b, clock t ∈ Ioo r q ∧ |⟪U t, z t⟫_ℝ| = upper / 2 ∧
              (∀ v ∈ Ioc t b, upper / 2 < |⟪U v, z v⟫_ℝ|) ∧ b - t < S ∧
              q - clock t < (scale : ℝ)⁻¹ ^ 2 * S := by
  obtain ⟨K, hK, radius, hRadius, R, hR, d, hd, hKrad, upper, hUpper, hUniform⟩ :=
    exists_registered_bufferedOneCell_lastLower_of_maskPrefix_uniform (ratio := ratio) hν hu₀ hr hTerminal hlo hhi hL hE hfrontier hβ hOlo hOhi
  refine ⟨K, hK, radius, hRadius, R, hR, d, hd, hKrad, upper, hUpper, ?_⟩
  intro κ hκ
  obtain ⟨Λ, hΛ, S, hS, hCross⟩ := hUniform κ hκ
  exact ⟨Λ, hΛ, S, hS, hCross hSeed hActive hs⟩

#print axioms exists_registered_bufferedOneCell_lastLower_of_maskPrefix_uniform
#print axioms exists_registered_bufferedOneCell_lastLower_of_maskPrefix

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes

