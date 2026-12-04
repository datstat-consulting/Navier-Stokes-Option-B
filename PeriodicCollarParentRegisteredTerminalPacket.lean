import PeriodicCollarParentChartPacketGeometry
import PeriodicCollarParentRegisteredTerminalSplit
import PeriodicRecordedAffineTerminalChartBridge

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6400000 in
/-- The exact annular detector of the earlier sampled collar, with a
    unit norm cap on the chart packet used in the interior branch. The
    exterior branch keeps its original physical normalization. -/
theorem SolvesOn.exists_collared_registry_terminalPacket_cutoff_or_exterior_with_decay
    {T ν reset lo hi L E frontier : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hreset : 0 ≤ reset) (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E) (hfrontier : 0 < frontier) :
    ∃ C ≥ (0 : ℝ), ∃ radius > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ (∀ ξ ∈ K, radius ≤ ‖ξ‖) ∧
    ∃ A ≥ (1 : ℝ), ∃ Λ ≥ (1 : ℝ),
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ (F : Space ≃L[ℝ] Space),
      LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
      ∀ (center : Space), (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ L) →
      ∀ {q hit : ℝ}, hit < T →
        AffineStrictParentAtLevel hu reset hit ((scale : ℝ) * frontier) (periodicConvectionGridOwnershipInputs H, q) →
        let J := periodicConvectionGridOwnershipInputs H
        let D := ownershipInputClusterModes J
        let corner : Space := fun i => center i - 1 / 2
        let w (x : Space) := u (x, q)
        ∃ Q : 𝓢(Space, Space),
          (∀ y, ‖Q y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) ∧
          let φ := A⁻¹ • (terminalChartSchwartzVelocity Q).toLp 2 (volume : Measure V)
          φ ∈ annularEuclideanSolenoidalBand K ∧ ‖φ‖ ≤ 1 ∧
          ∀ O : Finset WaveVector, (∀ k, -k ∈ O ↔ k ∈ O) → D ⊆ O →
          ∀ (χ : V → ℝ), Continuous χ →
          tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (scale : ℝ) center F ⁻¹'
            {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
          ∀ U : Packet,
          let wO := periodicTerminalAnnularVelocity O w
          (∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
            spatialTranspose F.toContinuousLinearMap (wO (affinePosition (scale : ℝ) center F (chart y)))))) →
          let pull (x : Space) := chart.symm ((scale : ℝ) • F.symm (x - center))
          let lift (x : Space) := ((scale : ℝ) * Real.sqrt (scale : ℝ)) • F (Q ((scale : ℝ) • F.symm (x - center)))
          Real.sqrt frontier / (16 * hi * A) ≤ |⟪U, φ⟫_ℝ| ∨
            Real.sqrt frontier / (16 * hi) ≤ |Real.sqrt (scale : ℝ) * cellIntegral corner
              (fun x => dotVelocity ((1 - χ (pull x)) • lift x) (wO x))| := by
  let M := (4 * hi)⁻¹
  let d := Real.sqrt frontier / (4 * hi)
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨C, hC, hLift⟩ := exists_uniform_centered_affine_lift_ownershipClusterVelocityTest_grid_with_profile
    (M := M) hlo hhi hL hE (inv_nonneg.mpr (by positivity))
  obtain ⟨A₀, hA₀, hCapLp⟩ := exists_norm_terminalChartSchwartzVelocity_toLp_le_of_decay hC
  let A := max 1 A₀
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨radius, hradius, K, hK, hKrad, hGeometry⟩ := exists_terminalCenteredRealSchwartzLift_annular_geometry hlo hhi hE
  obtain ⟨Λ, hΛ, hSplit⟩ := exists_uniform_centered_terminal_cutoff_or_exterior_of_decay (E := E)
    (kinetic := cellEnergy 0 u₀) hC (half_pos hd)
  refine ⟨C, hC, radius, hradius, K, hK, hKrad, A, hA, Λ, hΛ, ?_⟩
  intro scale hLarge F hdet hF hFs H hH center hCenter q hit hHit hEvent J D corner w
  let R := 4 * (hi * (scale : ℝ))
  let s : ℂ := (↑(R * Real.sqrt ((scale : ℝ) * frontier))⁻¹ : ℂ)
  let a := hu.physicalInputPacketCoefficient q
  let v (n : WaveVector) := s • ownershipClusterVelocityTest J a n
  have hscale := zero_lt_one.trans_le (hΛ.trans hLarge)
  obtain ⟨hCap, hFront⟩ := hu.collared_registry_terminal_coefficient_cap_and_frontier hreset hHit
    hscale hhi hfrontier H (fun z hz => (hH z hz).2.2) hEvent
  obtain ⟨ψ, hProfile, hDecay, hRep⟩ := hLift scale hscale F hdet hF hFs H hH center hCenter a s hCap.le
  let Q := terminalCenteredRealSchwartzLift scale F center ψ
  let Φ := terminalChartSchwartzVelocity Q
  let φ₀ : Packet := Φ.toLp 2 volume
  have hφ₀ := hCapLp Q hDecay
  obtain ⟨hBand, hLeray⟩ := hGeometry scale hscale F hF hFs H (fun z hz => (hH z hz).2)
    center (fun p => s * a p) ψ hProfile
  have hφ₀Band : φ₀ ∈ annularEuclideanSolenoidalBand K := mem_annularEuclideanSolenoidalBand.mpr ⟨hBand, hLeray⟩
  have hφNorm : ‖A⁻¹ • φ₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hApos.le), ← div_eq_inv_mul]
    apply (div_le_iff₀ hApos).mpr
    simpa only [one_mul] using hφ₀.trans (le_max_right 1 A₀)
  refine ⟨Q, hDecay, (annularEuclideanSolenoidalBand K).smul_mem _ hφ₀Band, hφNorm, ?_⟩
  intro O hO hDO χ hχ hCell U wO hU pull lift
  have hq : q ∈ Ico 0 T := ⟨hreset.trans hEvent.2.1.1.le, hEvent.2.1.2.trans hHit⟩
  have hEnergy : cellEnergy corner w ≤ cellEnergy 0 u₀ := by
    refine (cellEnergy_le_initial hu hν hq corner).trans_eq ?_
    exact (velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 corner).unique
      (velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 0)
  have hReach : d ≤ |Real.sqrt (scale : ℝ) * (periodicBandPairing D v (velocityFourierCoeff w)).re| :=
    hFront.ge.trans (le_abs_self _)
  have hχpull : Continuous (fun x => χ (pull x)) := hχ.comp (chart.symm.continuous.comp
    (continuous_const.smul (F.symm.continuous.comp (continuous_id.sub continuous_const))))
  have hAlt := hSplit scale hLarge F hF center D v Q hDecay hRep (hu.smoothPeriodicSolenoidal_slice hq)
    hEnergy O hO hDO (fun x => χ (pull x)) hχpull hReach
  have hThreshold : (d - d / 2) / 2 = Real.sqrt frontier / (16 * hi) := by dsimp only [d]; ring
  rw [hThreshold] at hAlt
  refine hAlt.imp_left fun hCut => ?_
  have hPair := recordedAnnular_cutoffChartPairing_eq_terminalInterior (scale : ℝ) hscale center corner F hdet w O χ hχ hCell
    U φ₀ Φ Φ.continuous (Φ.memLp 2 (volume : Measure V)).coeFn_toLp hU
  have hReal (y : V) : complexPacketRealVelocity (Φ y) = Q (chart y) := by
    rw [terminalChartSchwartzVelocity_apply]
    exact funext fun j => Complex.ofReal_re (Q (chart y) j)
  have hLiftEq : periodicTerminalChartLift (scale : ℝ) center F
      (fun y : Space => complexPacketRealVelocity (Φ (chart.symm y))) = lift := by
    funext x
    simp only [periodicTerminalChartLift, hReal, ContinuousLinearEquiv.apply_symm_apply, lift]
  rw [hLiftEq] at hPair
  have hPair' : ⟪U, φ₀⟫_ℝ = Real.sqrt (scale : ℝ) * cellIntegral corner
      (fun x => dotVelocity (χ (pull x) • lift x) (wO x)) := hPair
  change Real.sqrt frontier / (16 * hi) ≤ |Real.sqrt (scale : ℝ) * cellIntegral corner
    (fun x => dotVelocity (χ (pull x) • lift x) (wO x))| at hCut
  rw [← hPair'] at hCut
  change Real.sqrt frontier / (16 * hi * A) ≤ |⟪U, A⁻¹ • φ₀⟫_ℝ|
  have hScaled : ⟪U, A⁻¹ • φ₀⟫_ℝ = A⁻¹ * ⟪U, φ₀⟫_ℝ := real_inner_smul_right U φ₀ A⁻¹
  rw [hScaled, abs_mul, abs_of_pos (inv_pos.mpr hApos)]
  calc
    _ = A⁻¹ * (Real.sqrt frontier / (16 * hi)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCut (inv_nonneg.mpr hApos.le)

#print axioms SolvesOn.exists_collared_registry_terminalPacket_cutoff_or_exterior_with_decay

/-- The original interior or exterior alternative follows from the same
    registered terminal packet with its uniform profile bound. -/
theorem SolvesOn.exists_collared_registry_terminalPacket_cutoff_or_exterior
    {T ν reset lo hi L E frontier : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hreset : 0 ≤ reset) (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E) (hfrontier : 0 < frontier) :
    ∃ radius > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ (∀ ξ ∈ K, radius ≤ ‖ξ‖) ∧
    ∃ A ≥ (1 : ℝ), ∃ Λ ≥ (1 : ℝ),
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ (F : Space ≃L[ℝ] Space),
      LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
      ∀ (center : Space), (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ L) →
      ∀ {q hit : ℝ}, hit < T →
        AffineStrictParentAtLevel hu reset hit ((scale : ℝ) * frontier) (periodicConvectionGridOwnershipInputs H, q) →
        let J := periodicConvectionGridOwnershipInputs H
        let D := ownershipInputClusterModes J
        let corner : Space := fun i => center i - 1 / 2
        let w (x : Space) := u (x, q)
        ∃ Q : 𝓢(Space, Space),
          let φ := A⁻¹ • (terminalChartSchwartzVelocity Q).toLp 2 (volume : Measure V)
          φ ∈ annularEuclideanSolenoidalBand K ∧ ‖φ‖ ≤ 1 ∧
          ∀ O : Finset WaveVector, (∀ k, -k ∈ O ↔ k ∈ O) → D ⊆ O →
          ∀ (χ : V → ℝ), Continuous χ →
          tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (scale : ℝ) center F ⁻¹'
            {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
          ∀ U : Packet,
          let wO := periodicTerminalAnnularVelocity O w
          (∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
            spatialTranspose F.toContinuousLinearMap (wO (affinePosition (scale : ℝ) center F (chart y)))))) →
          let pull (x : Space) := chart.symm ((scale : ℝ) • F.symm (x - center))
          let lift (x : Space) := ((scale : ℝ) * Real.sqrt (scale : ℝ)) • F (Q ((scale : ℝ) • F.symm (x - center)))
          Real.sqrt frontier / (16 * hi * A) ≤ |⟪U, φ⟫_ℝ| ∨
            Real.sqrt frontier / (16 * hi) ≤ |Real.sqrt (scale : ℝ) * cellIntegral corner
              (fun x => dotVelocity ((1 - χ (pull x)) • lift x) (wO x))| := by
  obtain ⟨_, _, radius, hradius, K, hK, hKrad, A, hA, Λ, hΛ, hProduce⟩ :=
    hu.exists_collared_registry_terminalPacket_cutoff_or_exterior_with_decay hν hu₀ hreset hlo hhi hL hE hfrontier
  refine ⟨radius, hradius, K, hK, hKrad, A, hA, Λ, hΛ, ?_⟩
  intro scale hLarge F hdet hF hFs H hH center hCenter q hit hHit hEvent J D corner w
  obtain ⟨Q, _, hQ⟩ := hProduce scale hLarge F hdet hF hFs H hH center hCenter hHit hEvent
  exact ⟨Q, hQ⟩

#print axioms SolvesOn.exists_collared_registry_terminalPacket_cutoff_or_exterior

end NavierStokes
