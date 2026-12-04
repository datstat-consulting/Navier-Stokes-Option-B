import PeriodicRecordedAffineAdjointReset
import PeriodicRecordedAffineTerminalExterior

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem norm_periodicTerminalAnnularVelocity_le_tsum
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector) (x : Space) :
    ‖periodicTerminalAnnularVelocity O w x‖ ≤ ∑' k, ‖velocityFourierCoeff w k‖ := by
  have hs : Summable (fun k : WaveVector => ‖velocityFourierCoeff w k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  apply (pi_norm_le_iff_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold scalarPolynomial
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => by
    rw [norm_mul, norm_modeCharacter, mul_one]
    exact norm_le_pi_norm (velocityFourierCoeff w k) i).trans
    (hs.sum_le_tsum O (fun _ _ => norm_nonneg _)))

set_option maxHeartbeats 4400000 in
/-- All finite annular sections of the fixed regular reset share the same
    affine cutoff norm bound. Fourier absolute summability supplies the
    common physical sup norm, uniformly over the selected section. -/
theorem SolvesOn.exists_periodicTerminalAnnular_affine_cutoff_reset_inverseScale
    {T ν reset E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : reset ∈ Ico 0 T) (hE : 0 ≤ E)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ B ≥ (0 : ℝ), ∀ (scale : ℝˣ), 0 < (scale : ℝ) → ∀ (O : Finset WaveVector)
      (center : Space) (F : Space ≃L[ℝ] Space), ‖F.toContinuousLinearMap‖ ≤ E →
      ∀ U : Packet,
        (∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
          spatialTranspose F.toContinuousLinearMap (periodicTerminalAnnularVelocity O (fun x => u (x, reset))
            (affinePosition (scale : ℝ) center F (chart y)))))) → ‖U‖ ≤ B / (scale : ℝ) := by
  let w (x : Space) := u (x, reset)
  let A := ∑' k : WaveVector, ‖velocityFourierCoeff w k‖
  have hA : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  obtain ⟨B, hB, hBound⟩ := exists_cutoff_parabolicAffineSlice_inverseScale_of_uniform_bound hE hA χ hχ hc
  refine ⟨B, hB, ?_⟩
  intro scale hscale O center F hF U hU
  exact hBound scale hscale center F hF (periodicTerminalAnnularVelocity O w)
    (norm_periodicTerminalAnnularVelocity_le_tsum (hu.smoothPeriodicSolenoidal_slice hr) O) U hU

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 5500000 in
/-- The original preprojected cutoff state produces the actual lower
    reset for the affine adjoint, even when its terminal detector comes
    from a sampled real collar rather than a separate periodic comparison. -/
theorem SolvesOn.exists_periodicTerminalAnnular_affineAdjoint_lastLower
    {T ν reset E κ lower upper cap : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    (hu : SolvesOn (before T) ν u₀ u p) (hr : reset ∈ Ico 0 T)
    (hE : 0 ≤ E) (hκ : 0 < κ) (hlower : 0 < lower) (hupper : lower < upper) (hcap : 0 ≤ cap)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ Λ ≥ (1 : ℝ), ∃ S > (0 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      ∀ (O : Finset WaveVector) {a b : ℝ}, a ≤ b →
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (U z : ℝ → Packet) (φ : Packet),
        let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        let value (t : ℝ) := ⟪U t, L (z t)⟫_ℝ
        (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ᵐ y ∂(volume : Measure V), U a y = complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
          spatialTranspose (F a).toContinuousLinearMap (periodicTerminalAnnularVelocity O (fun x => u (x, reset))
            (affinePosition (scale : ℝ) (center a) (F a) (chart y)))))) →
        ContinuousOn U (Icc a b) → ContinuousOn z (Icc a b) →
        (∀ t ∈ Icc a b, L (z t) ∈ W) →
        (∀ t ∈ Icc a b, ‖W.starProjection (U t)‖ ≤ cap) → ‖φ‖ ≤ 1 → L φ = φ → z b = φ →
        (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
          Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        upper ≤ |⟪U b, φ⟫_ℝ| →
        |value a| < lower / 2 ∧ upper ≤ |value b| ∧
        (∀ t ∈ Icc a b, |value t| ≤ (cap * (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2)) *
          Real.exp (-κ * (b - t))) ∧
        (∫ t in a..b, ‖L (z t)‖ ^ 2) ≤ (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2) ^ 2 / (2 * κ) ∧
        ∃ t ∈ Ioo a b, |value t| = lower ∧ (∀ s ∈ Ioc t b, lower < |value s|) ∧ b - t < S := by
  let amp := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
  have hamp : 0 ≤ amp := by dsimp only [amp]; positivity
  obtain ⟨B, hB, hNorm⟩ := hu.exists_periodicTerminalAnnular_affine_cutoff_reset_inverseScale hr hE χ hχ hc
  let Λ := 1 + B * amp / (lower / 2)
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (div_nonneg (mul_nonneg hB hamp) (half_pos hlower).le)
  obtain ⟨S, hS, hCross⟩ := exists_affineAdjoint_lastLower_of_projectedCap_of_endpoints W hE hκ hlower hupper hcap
  refine ⟨Λ, hΛ, S, hS, ?_⟩
  intro scale hLarge O a b hab center F U z φ L value hF hUa hUc hzc hBand hCap hφ hL hz hDecay hTerminal
  have hScale : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hLarge)
  have hNormA := hNorm scale hScale O (center a) (F a) (hF a ⟨le_rfl, hab⟩).1 (U a) hUa
  have hSmall (ψ : Packet) (hψ : ‖ψ‖ ≤ amp) : |⟪U a, ψ⟫_ℝ| < lower / 2 := by
    have hlt : B * amp / (lower / 2) < (scale : ℝ) := by
      apply lt_of_lt_of_le _ hLarge
      dsimp only [Λ]
      linarith
    calc
      _ ≤ (B / (scale : ℝ)) * amp := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hNormA hψ (norm_nonneg _) (div_nonneg hB hScale.le))
      _ < _ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hScale, mul_comm (lower / 2)]
        exact (div_lt_iff₀ (half_pos hlower)).mp hlt
  exact hCross hab F U z φ hF hSmall hUc hzc hBand hCap hφ hL hz hDecay hTerminal

#print axioms SolvesOn.exists_periodicTerminalAnnular_affine_cutoff_reset_inverseScale
#print axioms SolvesOn.exists_periodicTerminalAnnular_affineAdjoint_lastLower

end NavierStokes
