import PeriodicRecordedAffineTerminalExteriorModes
import PeriodicCoreStopping

open Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The preprojected section in the normalized Fourier energy coordinates. -/
noncomputable def periodicTerminalAnnularState (u : Velocity) (O : Finset WaveVector) (scale t : ℝ) :
    PeriodicCoreEnergySpace O :=
  periodicCoreEnergyTransport O scale (fun k => velocityFourierCoeff (fun x => u (x, t)) k)

/-- Parseval gives the normalized physical energy of the same annular state. -/
theorem norm_sq_periodicTerminalAnnularState {scale : ℝ} (hscale : 0 ≤ scale)
    (u : Velocity) (O : Finset WaveVector) (t : ℝ) :
    ‖periodicTerminalAnnularState u O scale t‖ ^ 2 =
      scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k := by
  classical
  rw [periodicTerminalAnnularState, norm_sq_periodicCoreEnergyTransport hscale]
  congr 1
  rw [show (Finset.univ : Finset {k // k ∈ O}) = O.attach by ext k; simp]
  exact Finset.sum_attach O (velocityModeEnergy (fun x => u (x, t)))

/-- At a regular reset, every bounded detector on a proportional annulus
    has pairing below the fixed frontier once the root scale is large enough. -/
theorem SolvesOn.exists_small_annular_terminalDetector_reset
    {T ν r ρ d C : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T)
    (hρ : 0 < ρ) (hd : 0 < d) (hC : 0 < C) :
    ∃ M ≥ (1 : ℝ), ∀ (scale : ℝ) (O : Finset WaveVector), 0 < scale → M ≤ ρ * scale →
      (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) →
      ∀ φ : PeriodicCoreEnergySpace O, ‖φ‖ ≤ C →
        |⟪φ, periodicTerminalAnnularState u O scale r⟫_ℝ| < d := by
  let δ := d / C
  have hδ : 0 < δ := div_pos hd hC
  let ε := (4 * ρ) * δ ^ 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨M, hM, hreset⟩ := hu.exists_small_band_reset hr hε
  refine ⟨M, hM, fun scale O hscale hlarge hlo φ hφ => ?_⟩
  have hhigh := (hreset (ρ * scale) O hlarge hlo).trans_le (div_le_self hε.le (hM.trans hlarge))
  have hsq : ‖periodicTerminalAnnularState u O scale r‖ ^ 2 < δ ^ 2 := by
    rw [norm_sq_periodicTerminalAnnularState hscale.le]
    refine lt_of_mul_lt_mul_left (a := 4 * ρ) ?_ (by positivity)
    simpa only [ε, mul_assoc] using hhigh
  have hsmall : ‖periodicTerminalAnnularState u O scale r‖ < δ := by
    by_contra! h
    exact hsq.not_ge (pow_le_pow_left₀ hδ.le h 2)
  calc
    _ ≤ ‖φ‖ * ‖periodicTerminalAnnularState u O scale r‖ := abs_real_inner_le_norm _ _
    _ ≤ C * ‖periodicTerminalAnnularState u O scale r‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
    _ < C * δ := mul_lt_mul_of_pos_left hsmall hC
    _ = d := by dsimp only [δ]; field_simp

/-- A terminal detector survives the cutoff or the exact admitted exterior
    detector crosses after the regular reset on that same annulus. -/
theorem SolvesOn.exists_annular_terminal_cutoff_or_registered_exterior_crossing
    {T ν r ρ d C : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T)
    (hρ : 0 < ρ) (hd : 0 < d) (hC : 0 < C) :
    ∃ M ≥ (1 : ℝ), ∀ {s scale frontier error : ℝ}, r ≤ s → s < T → 0 < scale → M ≤ ρ * scale →
    ∀ (corner : Space) (D O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) → D ⊆ O →
    (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) →
    ∀ (v : WaveVector → ComplexVelocity) (lift : Space → Space), Continuous lift →
    ∀ (χ : Space → ℝ), Continuous χ →
    ∀ {Label : Type} (J : Finset Label) (family : Label → PeriodicCoreEnergySpace O),
    (∀ j ∈ J, ‖family j‖ ≤ C) →
    let w (x : Space) := u (x, s)
    let wO := periodicTerminalAnnularVelocity O w
    let detector := realFourierPacket D (fun k => conjugateVelocity (v k))
    let read (g : Space → Space) := Real.sqrt scale * cellIntegral corner (fun x => dotVelocity (g x) (wO x))
    let exterior := periodicTerminalCellDetector corner O (fun x => (1 - χ x) • lift x)
    let y := periodicTerminalAnnularState u O scale
    (∃ j ∈ J, family j = exterior) → 2 * d + error ≤ frontier →
    frontier ≤ |Real.sqrt scale * (periodicBandPairing D v (velocityFourierCoeff w)).re| →
    |read (detector - lift)| ≤ error →
    d ≤ |read (fun x => χ x • lift x)| ∨
      ∃ j ∈ J, family j = exterior ∧ ∃ q ∈ Ioc r s,
        |⟪family j, y q⟫_ℝ| = d ∧ ∀ t ∈ Ico r q, |⟪family j, y t⟫_ℝ| < d := by
  obtain ⟨M, hM, hreset⟩ := hu.exists_small_annular_terminalDetector_reset hr hρ hd hC
  refine ⟨M, hM, ?_⟩
  intro s scale frontier error hrs hs hscale hlarge corner D O hO hDO hlo v lift hLift χ hχ
    Label J family hFamily w wO detector read exterior y hAdmit hmargin hhit herror
  have hcase := recordedAnnular_terminal_cutoff_or_exterior_of_error
    (hu.smoothPeriodicSolenoidal_slice (show s ∈ Ico 0 T from ⟨hr.1.trans hrs, hs⟩))
    corner D O hO hDO v scale lift hLift χ hχ hhit herror
  have hgap : d ≤ (frontier - error) / 2 := by linarith only [hmargin]
  rcases hcase with hcut | hout
  · exact Or.inl (hgap.trans hcut)
  right
  obtain ⟨j, hj, hmatch⟩ := hAdmit
  have hExt : Continuous (fun x : Space => (1 - χ x) • lift x) :=
    ((continuous_const : Continuous (fun _ : Space => (1 : ℝ))).sub hχ).smul hLift
  have hread := real_inner_periodicTerminalCellDetector_eq_read corner O scale w
    (fun x => (1 - χ x) • lift x) hExt
  change ⟪exterior, y s⟫_ℝ = read (fun x => (1 - χ x) • lift x) at hread
  have hY : ContinuousOn y (Icc r s) := (periodicCoreEnergyTransport O scale).continuous.comp_continuousOn
    (continuousOn_pi.mpr fun k => (hu.continuousOn_velocityFourierCoeff hs k.1).mono (Icc_subset_Icc_left hr.1))
  have hFirst := exists_first_crossing hrs (continuousOn_const.inner hY).abs
    (hreset scale O hscale hlarge hlo (family j) (hFamily j hj)) (by rw [hmatch, hread]; exact hgap.trans hout)
  exact ⟨j, hj, hmatch, hFirst⟩

end NavierStokes
