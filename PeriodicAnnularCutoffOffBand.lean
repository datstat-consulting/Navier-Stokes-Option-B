import PeriodicAffineFiniteCutoffFourier
import PeriodicAffineCutoffGuardDecay
import AffineCutoffGradientProduct

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

private theorem annular_velocity_finite_fourier_series {v : Space → Space}
    (hv : SmoothPeriodicSolenoidal v) (O : Finset WaveVector)
    (hO : ∀ n, -n ∈ O ↔ n ∈ O) (x : Space) :
    let w := periodicTerminalAnnularVelocity O v
    ∑ k ∈ O, modeCharacter k x • (WithLp.toLp 2 (velocityFourierCoeff v k) : C³) =
      complexAffineVelocity (w x) := by
  intro w
  apply PiLp.ext
  intro i
  let P := (EuclideanSpace.proj i : C³ →L[ℂ] ℂ)
  change P (∑ k ∈ O, modeCharacter k x • (WithLp.toLp 2 (velocityFourierCoeff v k) : C³)) = (w x i : ℂ)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change (∑ k ∈ O, modeCharacter k x * velocityFourierCoeff v k i) = _
  have h := congrFun (velocityFourierSeries_initial (smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hv O) x) i
  change (∑' k, velocityFourierCoeff w k i * modeCharacter k x) = (w x i : ℂ) at h
  rw [tsum_eq_sum (s := O) (fun k hk => by
    rw [show velocityFourierCoeff w k = _ from velocityFourierCoeff_periodicTerminalAnnularVelocity hv O hO k,
      if_neg hk]; simp)] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show velocityFourierCoeff w k = _ from velocityFourierCoeff_periodicTerminalAnnularVelocity hv O hO k,
    if_pos hk, mul_comm]

set_option maxHeartbeats 2600000 in
/-- The exact affine one-form of the physical annular section has one
    shifted cutoff transform for each retained periodic mode. -/
theorem ae_fourier_periodicTerminalAnnular_affine_cutoff
    {v : Space → Space} (hv : SmoothPeriodicSolenoidal v) (O : Finset WaveVector)
    (hO : ∀ n, -n ∈ O ↔ n ∈ O) (a : ℝ) (F : Space ≃L[ℝ] Space) (center : Space)
    (χ : V → ℝ) (φ : 𝓢(V, ℂ)) (hφ : ∀ y, φ y = (χ y : ℂ)) (U : Packet)
    (hU : ∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • (a⁻¹ •
      spatialTranspose F.toContinuousLinearMap
        (periodicTerminalAnnularVelocity O v (affinePosition a center F (chart y)))))) :
    let L := periodicAffineEuclideanLinearPart a F
    let f (k : WaveVector) : C³ := ((a⁻¹ : ℝ) : ℂ) • complexAffineOperator (spatialTranspose F.toContinuousLinearMap)
      (WithLp.toLp 2 (velocityFourierCoeff v k))
    ∀ᵐ ξ ∂(volume : Measure V), (𝓕 U : Packet) ξ =
      ∑ k ∈ O, (𝓕 φ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k)) • (modeCharacter k center • f k) := by
  intro L f
  apply ae_fourier_affine_finite_cutoff_modes φ L center O f U
  filter_upwards [hU] with y hy
  let x := center + chart (L y)
  let A : C³ →L[ℂ] C³ := complexAffineOperator (spatialTranspose F.toContinuousLinearMap)
  let c (k : WaveVector) : C³ := WithLp.toLp 2 (velocityFourierCoeff v k)
  have hPos : affinePosition a center F (chart y) = x := by
    unfold affinePosition
    change a⁻¹ • F (chart y) + center = center + chart (chart.symm (a⁻¹ • F (chart y)))
    rw [chart.apply_symm_apply, add_comm]
  rw [hy, hPos]
  change complexAffineVelocityCLM (χ y • (a⁻¹ • spatialTranspose F.toContinuousLinearMap
      (periodicTerminalAnnularVelocity O v x))) = ∑ k ∈ O, (φ y * modeCharacter k x) • f k
  rw [map_smul, map_smul]
  have hA : complexAffineVelocityCLM (spatialTranspose F.toContinuousLinearMap
      (periodicTerminalAnnularVelocity O v x)) = A (complexAffineVelocity (periodicTerminalAnnularVelocity O v x)) :=
    (complexAffineOperator_apply_real _ _).symm
  rw [hA, ← annular_velocity_finite_fourier_series hv O hO x, map_sum]
  simp only [map_smul]
  change (χ y : ℂ) • (((a⁻¹ : ℝ) : ℂ) • (∑ k ∈ O, modeCharacter k x • A (c k))) = _
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (χ y : ℂ) • (((a⁻¹ : ℝ) : ℂ) • (modeCharacter k x • A (c k))) =
    (φ y * modeCharacter k x) • (((a⁻¹ : ℝ) : ℂ) • A (c k))
  rw [hφ]
  simp only [smul_smul]
  congr 1
  ring

private theorem affine_annular_modal_mass_le
    {a E B D : ℝ} (ha : 1 ≤ a) (hB : 1 ≤ B) (hD : 0 ≤ D) {v : Space → Space}
    (O : Finset WaveVector) (hzero : (0 : WaveVector) ∉ O)
    (hModes : ∀ k ∈ O, frequencyMagnitude k ≤ B * a)
    (hEnergy : a * ∑ k ∈ O, velocityModeEnergy v k ≤ D ^ 2)
    (F : Space ≃L[ℝ] Space) (hFrame : ‖F.toContinuousLinearMap‖ ≤ E) (center : Space) :
    let H := ‖complexAffineOperator‖ * (‖spatialTranspose‖ * E)
    (∑ k ∈ O, ‖modeCharacter k center • (((a⁻¹ : ℝ) : ℂ) • complexAffineOperator (spatialTranspose F.toContinuousLinearMap)
      (WithLp.toLp 2 (velocityFourierCoeff v k) : C³))‖) ≤ H * (Real.sqrt ((5 * B) ^ 3) * D) := by
  intro H
  let f (k : WaveVector) : C³ := WithLp.toLp 2 (velocityFourierCoeff v k)
  let A : C³ →L[ℂ] C³ := complexAffineOperator (spatialTranspose F.toContinuousLinearMap)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hA : ‖A‖ ≤ H := (complexAffineOperator.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((spatialTranspose.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hFrame (norm_nonneg _))) (norm_nonneg _))
  have hCard : (O.card : ℝ) ≤ ((5 * B) ^ 3) * a ^ 3 := by
    have hSub : O ⊆ annularCutoffModes (B * a) := fun k hk =>
      mem_annularCutoffModes.mpr ⟨fun hz => hzero (hz ▸ hk), hModes k hk⟩
    calc
      _ ≤ ((annularCutoffModes (B * a)).card : ℝ) := by exact_mod_cast Finset.card_le_card hSub
      _ ≤ (5 * (B * a)) ^ 3 := annularCutoffModes_card_le (one_le_mul_of_one_le_of_one_le hB ha)
      _ = _ := by ring
  have hf (k : WaveVector) : ‖f k‖ ^ 2 = velocityModeEnergy v k := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hMass : (∑ k ∈ O, ‖f k‖) ≤ (Real.sqrt ((5 * B) ^ 3) * D) * a := by
    have hN : 0 ≤ (5 * B) ^ 3 := by positivity
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq O (fun _ => (1 : ℝ)) (fun k => ‖f k‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hf] at hCS
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (O.card : ℝ) * ∑ k ∈ O, velocityModeEnergy v k := hCS
      _ ≤ ((5 * B) ^ 3 * a ^ 3) * ∑ k ∈ O, velocityModeEnergy v k :=
        mul_le_mul_of_nonneg_right hCard (Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg v k)
      _ = ((5 * B) ^ 3 * a ^ 2) * (a * ∑ k ∈ O, velocityModeEnergy v k) := by ring
      _ ≤ ((5 * B) ^ 3 * a ^ 2) * D ^ 2 := mul_le_mul_of_nonneg_left hEnergy (by positivity)
      _ = _ := by
        rw [mul_pow (Real.sqrt ((5 * B) ^ 3) * D) a, mul_pow (Real.sqrt ((5 * B) ^ 3)) D, Real.sq_sqrt hN]
        ring
  have hPoint (k : WaveVector) (hk : k ∈ O) :
      ‖modeCharacter k center • (((a⁻¹ : ℝ) : ℂ) • A (f k))‖ ≤ (a⁻¹ * H) * ‖f k‖ := by
    rw [norm_smul, norm_modeCharacter, one_mul, norm_smul]
    change ‖((a⁻¹ : ℝ) : ℂ)‖ * ‖A (f k)‖ ≤ (a⁻¹ * H) * ‖f k‖
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha₀.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (inv_nonneg.mpr ha₀.le)
  calc
    _ ≤ ∑ k ∈ O, (a⁻¹ * H) * ‖f k‖ := Finset.sum_le_sum hPoint
    _ = (a⁻¹ * H) * ∑ k ∈ O, ‖f k‖ := by rw [Finset.mul_sum]
    _ ≤ (a⁻¹ * H) * ((Real.sqrt ((5 * B) ^ 3) * D) * a) :=
      mul_le_mul_of_nonneg_left hMass (mul_nonneg (inv_nonneg.mpr ha₀.le) ((norm_nonneg _).trans hA))
    _ = _ := by field_simp [ha₀.ne']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- A physical-width cutoff of the exact retained periodic annulus has
    an inverse-three-halves off-band bound on the buffered Euclidean band.
    The constant is selected before the scale and uses normalized seed
    energy on the original periodic annulus. -/
theorem exists_norm_periodicTerminalAnnular_cutoff_offBand_le
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {W B E D d : ℝ} (hW : 0 < W) (hB : 1 ≤ B) (hE : 0 ≤ E) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ C ≥ (0 : ℝ), ∀ {a : ℝ}, 1 ≤ a → ∀ {v : Space → Space}, SmoothPeriodicSolenoidal v →
    ∀ (O : Finset WaveVector), (0 : WaveVector) ∉ O → (∀ k, -k ∈ O ↔ k ∈ O) →
    (∀ k ∈ O, frequencyMagnitude k ≤ B * a) → a * ∑ k ∈ O, velocityModeEnergy v k ≤ D ^ 2 →
    ∀ (F : Space ≃L[ℝ] Space), ‖F.toContinuousLinearMap‖ ≤ E → ∀ center : Space,
    ∀ {K : Set V} (hK : IsCompact K),
    (∀ k ∈ O, ∀ ξ ∉ K, d ≤ ‖ξ - (periodicAffineEuclideanLinearPart a F).adjoint (euclideanWaveVector k)‖) →
    ∀ (U : Packet),
    (∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (scaledCutoff (a / W) χ (chart y) • (a⁻¹ •
      spatialTranspose F.toContinuousLinearMap
        (periodicTerminalAnnularVelocity O v (affinePosition a center F (chart y)))))) →
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    ‖U - (packetFourierBand K).starProjection U‖ ≤ C * a ^ (-(3 / 2 : ℝ)) := by
  let g : V → ℝ := χ ∘ chart
  have hgc : HasCompactSupport g := hc.comp_homeomorph chart.toHomeomorph
  have hgs : ContDiff ℝ ∞ g := hχ.comp chart.toContinuousLinearMap.contDiff
  let φ : 𝓢(V, ℂ) := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hgs)
  let H := ‖complexAffineOperator‖ * (‖spatialTranspose‖ * E)
  let A := H * (Real.sqrt ((5 * B) ^ 3) * D)
  let M := ∫ z : V, ‖z‖ ^ 6 * ‖(𝓕 φ : 𝓢(V, ℂ)) z‖ ^ 2
  let N := (W ^ 3 / d ^ 6) * M
  have hM : 0 ≤ M := integral_nonneg fun z => by positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hA : 0 ≤ A := by dsimp only [A, H]; positivity
  refine ⟨A * Real.sqrt N, by positivity, ?_⟩
  intro a ha v hv O hzero hO hModes hEnergy F hFrame center K hK hGap U hU
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hR : 0 < a / W := div_pos ha₀ hW
  let ψ := dilatedSpatialCutoff φ (a / W) hR.ne'
  have hψ (y : V) : ψ y = (scaledCutoff (a / W) χ (chart y) : ℂ) := by
    rw [show ψ y = φ ((a / W)⁻¹ • y) from dilatedSpatialCutoff_apply φ (a / W) hR.ne' y]
    change (χ (chart ((a / W)⁻¹ • y)) : ℂ) = (χ ((a / W)⁻¹ • chart y) : ℂ)
    rw [map_smul]
  let f (k : WaveVector) : C³ := modeCharacter k center • (((a⁻¹ : ℝ) : ℂ) •
    complexAffineOperator (spatialTranspose F.toContinuousLinearMap) (WithLp.toLp 2 (velocityFourierCoeff v k)))
  let η (k : WaveVector) := (periodicAffineEuclideanLinearPart a F).adjoint (euclideanWaveVector k)
  have hFourier : ∀ᵐ ξ ∂(volume : Measure V), (𝓕 U : Packet) ξ =
      ∑ k ∈ O, (𝓕 ψ : 𝓢(V, ℂ)) (ξ - η k) • f k :=
    ae_fourier_periodicTerminalAnnular_affine_cutoff hv O hO a F center
      (fun y => scaledCutoff (a / W) χ (chart y)) ψ hψ U hU
  have hMass : (∑ k ∈ O, ‖f k‖) ≤ A :=
    affine_annular_modal_mass_le ha hB hD O hzero hModes hEnergy F hFrame center
  have hTail : ((a / W) ^ 3 / ((a / W) * d) ^ (2 * (3 : ℕ))) *
      (∫ z : V, ‖z‖ ^ (2 * (3 : ℕ)) * ‖(𝓕 φ : 𝓢(V, ℂ)) z‖ ^ 2) = N / a ^ 3 := by
    change ((a / W) ^ 3 / ((a / W) * d) ^ 6) * M = _
    dsimp only [N]
    field_simp [ha₀.ne', hW.ne', hd.ne']
  have hSq := norm_sq_packetFourierBand_defect_le_of_finite_cutoff_modes O f η φ hR hd 3
    hK.isClosed.measurableSet hGap U hFourier
  rw [hTail] at hSq
  change ‖U - P U‖ ≤ (A * Real.sqrt N) * a ^ (-(3 / 2 : ℝ))
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (∑ k ∈ O, ‖f k‖) ^ 2 * (N / a ^ 3) := hSq
    _ ≤ A ^ 2 * (N / a ^ 3) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => norm_nonneg _) hMass _) (by positivity)
    _ = _ := by
      have hPow : (a ^ (-(3 / 2 : ℝ))) ^ (2 : ℕ) = (a ^ (3 : ℕ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha₀.le,
          show (-(3 / 2 : ℝ)) * (↑(2 : ℕ) : ℝ) = -(3 : ℝ) by norm_num,
          Real.rpow_neg ha₀.le]
        simpa only [Nat.cast_ofNat] using congrArg Inv.inv (Real.rpow_natCast a 3)
      rw [mul_pow (A * Real.sqrt N), mul_pow A, Real.sq_sqrt hN, hPow, div_eq_mul_inv]
      ring

#print axioms ae_fourier_periodicTerminalAnnular_affine_cutoff
#print axioms exists_norm_periodicTerminalAnnular_cutoff_offBand_le

end NavierStokes
