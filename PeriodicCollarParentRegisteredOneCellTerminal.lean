import PeriodicCollarParentRegisteredTerminalPacket
import PeriodicRecordedAffineTerminalImagePayment
import AffineCutoff

open Filter MeasureTheory Set
open scoped InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet := (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The exact scaled cutoff of the physical-width pressure estimate has the
    proportional plateau used by the registered terminal detector. -/
theorem scaledCutoff_cellWidth_plateau {scale C ρ : ℝ} (hscale : 0 < scale) (hC : 0 < C)
    {χ : Space → ℝ} (hPlateau : ∀ y, ‖y‖ < ρ → χ y = 1) :
    ∀ y : Space, ‖y‖ < (ρ / C) * scale → scaledCutoff (scale / C) χ y = 1 := by
  intro y hy
  have hR : 0 < scale / C := div_pos hscale hC
  apply hPlateau
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have h := mul_lt_mul_of_pos_left hy (inv_pos.mpr hR)
  rw [show (scale / C)⁻¹ * (ρ / C * scale) = ρ by field_simp [hscale.ne', hC.ne']] at h
  exact h

#print axioms scaledCutoff_cellWidth_plateau

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
/-- A one-cell cutoff of fixed physical width retains the terminal reading of
    the same registered Schwartz detector on the same hard annulus. -/
theorem SolvesOn.exists_collared_registry_terminalPacket_oneCell
    {T ν reset lo hi L E frontier β : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hreset : 0 ≤ reset) (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hfrontier : 0 < frontier) (hβ : 0 < β) :
    ∃ radius > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ (∀ ξ ∈ K, radius ≤ ‖ξ‖) ∧
    ∃ A ≥ (1 : ℝ), ∃ Λ ≥ (1 : ℝ),
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ (F : Space ≃L[ℝ] Space),
      LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
      ∀ (center : Space), (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ L) →
      ∀ {q hit : ℝ}, hit < T →
        AffineStrictParentAtLevel hu reset hit ((scale : ℝ) * frontier) (periodicConvectionGridOwnershipInputs H, q) →
        let D := ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H)
        let corner : Space := fun i => center i - 1 / 2
        let w (x : Space) := u (x, q)
        ∃ Q : 𝓢(Space, Space),
          let φ := A⁻¹ • (terminalChartSchwartzVelocity Q).toLp 2 (volume : Measure V)
          φ ∈ annularEuclideanSolenoidalBand K ∧ ‖φ‖ ≤ 1 ∧
          ∀ O : Finset WaveVector, (∀ k, -k ∈ O ↔ k ∈ O) → D ⊆ O →
          ∀ (χ : V → ℝ), Continuous χ → (∀ y, |1 - χ y| ≤ 1) →
          (∀ y : Space, ‖y‖ < β * (scale : ℝ) → χ (chart.symm y) = 1) →
          tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (scale : ℝ) center F ⁻¹'
            {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
          ∀ U : Packet,
          let wO := periodicTerminalAnnularVelocity O w
          (∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
            spatialTranspose F.toContinuousLinearMap (wO (affinePosition (scale : ℝ) center F (chart y)))))) →
          Real.sqrt frontier / (16 * hi * A) ≤ |⟪U, φ⟫_ℝ| := by
  obtain ⟨C, hC, radius, hRadius, K, hK, hKrad, A, hA, Λ₀, hΛ₀, hProduce⟩ :=
    hu.exists_collared_registry_terminalPacket_cutoff_or_exterior_with_decay hν hu₀ hreset hlo hhi hL hE hfrontier
  let B := (Real.sqrt 3 * E * C / β ^ 6) * Real.sqrt (cellEnergy 0 u₀)
  let δ := Real.sqrt frontier / (16 * hi)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let Λ := max Λ₀ (1 + B / δ)
  refine ⟨radius, hRadius, K, hK, hKrad, A, hA, Λ, hΛ₀.trans (le_max_left _ _), ?_⟩
  intro scale hΛ F hdet hF hFs H hH center hCenter q hit hHit hEvent D corner w
  have hScale₁ : 1 ≤ (scale : ℝ) := hΛ₀.trans ((le_max_left _ _).trans hΛ)
  have hScale : 0 < (scale : ℝ) := zero_lt_one.trans_le hScale₁
  obtain ⟨Q, hDecay, hBand, hNorm, hAlt⟩ := hProduce scale ((le_max_left _ _).trans hΛ) F hdet hF hFs
    H hH center hCenter hHit hEvent
  refine ⟨Q, hBand, hNorm, ?_⟩
  intro O hO hDO χ hχ hχ₁ hPlateau hCell U wO hU
  rcases hAlt O hO hDO χ hχ hCell U hU with hInside | hOutside
  · exact hInside
  exfalso
  let pull (x : Space) := chart.symm ((scale : ℝ) • F.symm (x - center))
  have hPull : Continuous pull := chart.symm.continuous.comp
    (continuous_const.smul (F.symm.continuous.comp (continuous_id.sub continuous_const)))
  have hExt := abs_recordedAnnular_terminal_exterior_le_of_plateau hScale hE hC hβ F hF center corner O w Q Q.continuous
    hDecay (fun x => χ (pull x)) (hχ.comp hPull) (fun x => hχ₁ (pull x)) (fun x _ hx => hPlateau _ hx)
  have hq : q ∈ Ico 0 T := ⟨hreset.trans hEvent.2.1.1.le, hEvent.2.1.2.trans hHit⟩
  have hEnergy : cellEnergy corner wO ≤ cellEnergy 0 u₀ :=
    (cellEnergy_periodicTerminalAnnularVelocity_le (hu.smoothPeriodicSolenoidal_slice hq) corner O hO).trans
      ((cellEnergy_le_initial hu hν hq corner).trans_eq
        ((velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 corner).unique
          (velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 0)))
  have hUpper := hExt.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEnergy) (by positivity))
  have hBound : B / (scale : ℝ) ^ 4 < δ := by
    have hLt : B / δ < (scale : ℝ) := (lt_one_add _).trans_le ((le_max_right _ _).trans hΛ)
    have hPow : (scale : ℝ) ≤ (scale : ℝ) ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hScale₁ (show (1 : ℕ) ≤ 4 by decide)
    exact (div_lt_iff₀ (pow_pos hScale _)).mpr
      (((div_lt_iff₀ hδ).mp hLt).trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hPow hδ.le))
  have hB : ((Real.sqrt 3 * E * C) / (β ^ 6 * (scale : ℝ) ^ 4)) * Real.sqrt (cellEnergy 0 u₀) =
      B / (scale : ℝ) ^ 4 := by dsimp only [B]; ring
  rw [hB] at hUpper
  exact (not_lt_of_ge hOutside) (hUpper.trans_lt hBound)

#print axioms SolvesOn.exists_collared_registry_terminalPacket_oneCell

end NavierStokes
