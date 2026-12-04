import PeriodicRecordedAffineTerminalExteriorNorm
import PeriodicRecordedAffineTerminalExteriorCrossing

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The interior term in the terminal alternative is the exact Euclidean
    pairing of the cutoff annular velocity and the same lifted detector. -/
theorem recordedAnnular_cutoffChartPairing_eq_terminalInterior
    (scale : ℝ) (hscale : 0 < scale) (center corner : Space) (F : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (w : Space → Space) (O : Finset WaveVector)
    (χ : V → ℝ) (hχ : Continuous χ)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition scale center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (U φ : Packet) (Ψ : V → C³) (hΨ : Continuous Ψ) (hrep : ∀ᵐ y ∂(volume : Measure V), φ y = Ψ y) :
    let wO := periodicTerminalAnnularVelocity O w
    (∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity
      (χ y • (scale⁻¹ • spatialTranspose F.toContinuousLinearMap (wO (affinePosition scale center F (chart y)))))) →
    let pull (x : Space) := chart.symm (scale • F.symm (x - center))
    let lift := periodicTerminalChartLift scale center F (fun y : Space => complexPacketRealVelocity (Ψ (chart.symm y)))
    ⟪U, φ⟫_ℝ = Real.sqrt scale * cellIntegral corner (fun x => dotVelocity (χ (pull x) • lift x) (wO x)) := by
  intro wO hU pull lift
  let amp := scale * Real.sqrt scale
  let push (x : Space) := F (χ (pull x) • complexPacketRealVelocity (Ψ (pull x)))
  have hpair : ⟪U, φ⟫_ℝ = scale ^ 2 * cellIntegral corner (fun x => dotVelocity (push x) (wO x)) :=
    recordedAffine_cutoffSlicePairing_eq_cellIntegral scale hscale center F hdet corner wO
      (smooth_periodicTerminalAnnularVelocity O w).continuous χ hχ hCell U φ Ψ hΨ hrep hU
  have hpush (x : Space) : χ (pull x) • lift x = amp • push x := by
    simp only [lift, periodicTerminalChartLift, push, F.map_smul, smul_smul, amp, pull]
    rw [mul_comm (χ _) (scale * Real.sqrt scale)]
  have hDot (x : Space) : dotVelocity (χ (pull x) • lift x) (wO x) =
      amp * dotVelocity (push x) (wO x) := by
    rw [hpush]
    simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hScale : Real.sqrt scale * amp = scale ^ 2 := by
    calc
      _ = scale * Real.sqrt scale ^ 2 := by dsimp only [amp]; ring
      _ = _ := by rw [Real.sq_sqrt hscale.le]; ring
  rw [hpair, funext hDot, cellIntegral_mul_const, ← mul_assoc, hScale]

/-- A recorded periodic terminal detector either retains its margin in the
    cutoff Euclidean annular channel or selects the exact exterior member
    of the admitted family and its first crossing after the reset. -/
theorem SolvesOn.exists_recorded_annular_cutoffChart_or_exterior_crossing
    {T ν r ρ d C : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T)
    (hρ : 0 < ρ) (hd : 0 < d) (hC : 0 < C) :
    ∃ M ≥ (1 : ℝ), ∀ {s scale frontier error : ℝ}, r ≤ s → s < T → 0 < scale → M ≤ ρ * scale →
    ∀ (center corner : Space) (F : Space ≃L[ℝ] Space), LinearMap.det F.toLinearEquiv.toLinearMap = 1 →
    ∀ (D O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) → D ⊆ O →
    (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) →
    ∀ (v : WaveVector → ComplexVelocity) (χ : V → ℝ), Continuous χ →
    tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition scale center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
    ∀ (U φ : Packet) (Ψ : V → C³), Continuous Ψ → (∀ᵐ y ∂(volume : Measure V), φ y = Ψ y) →
    ∀ {Label : Type} (J : Finset Label) (family : Label → PeriodicCoreEnergySpace O),
    (∀ j ∈ J, ‖family j‖ ≤ C) →
    let w (x : Space) := u (x, s)
    let wO := periodicTerminalAnnularVelocity O w
    let pull (x : Space) := chart.symm (scale • F.symm (x - center))
    let lift := periodicTerminalChartLift scale center F (fun y : Space => complexPacketRealVelocity (Ψ (chart.symm y)))
    let detector := realFourierPacket D (fun k => conjugateVelocity (v k))
    let exterior := periodicTerminalCellDetector corner O (fun x => (1 - χ (pull x)) • lift x)
    let y := periodicTerminalAnnularState u O scale
    (∀ᵐ x ∂(volume : Measure V), U x = complexAffineVelocity
      (χ x • (scale⁻¹ • spatialTranspose F.toContinuousLinearMap (wO (affinePosition scale center F (chart x)))))) →
    (∃ j ∈ J, family j = exterior) → 2 * d + error ≤ frontier →
    frontier ≤ |Real.sqrt scale * (periodicBandPairing D v (velocityFourierCoeff w)).re| →
    |Real.sqrt scale * cellIntegral corner (fun x => dotVelocity ((detector - lift) x) (wO x))| ≤ error →
    d ≤ |⟪U, φ⟫_ℝ| ∨
      ∃ j ∈ J, family j = exterior ∧ ∃ q ∈ Ioc r s,
        |⟪family j, y q⟫_ℝ| = d ∧ ∀ t ∈ Ico r q, |⟪family j, y t⟫_ℝ| < d := by
  obtain ⟨M, hM, hCross⟩ := hu.exists_annular_terminal_cutoff_or_registered_exterior_crossing hr hρ hd hC
  refine ⟨M, hM, ?_⟩
  intro s scale frontier error hrs hs hscale hlarge center corner F hdet D O hO hDO hlo v χ hχ hCell
    U φ Ψ hΨ hrep Label J family hFamily w wO pull lift detector exterior y hU hAdmit hmargin hhit herror
  have hPull : Continuous pull := chart.symm.continuous.comp (continuous_const.smul
    (F.symm.continuous.comp (continuous_id.sub continuous_const)))
  have hLift : Continuous lift := continuous_periodicTerminalChartLift scale center F
    (complexPacketRealVelocity.continuous.comp (hΨ.comp chart.symm.continuous))
  have hcase := hCross hrs hs hscale hlarge corner D O hO hDO hlo v lift hLift (χ ∘ pull) (hχ.comp hPull)
    J family hFamily hAdmit hmargin hhit herror
  refine hcase.imp_left ?_
  intro hcut
  rw [recordedAnnular_cutoffChartPairing_eq_terminalInterior scale hscale center corner F hdet w O
    χ hχ hCell U φ Ψ hΨ hrep hU]
  exact hcut

end NavierStokes
