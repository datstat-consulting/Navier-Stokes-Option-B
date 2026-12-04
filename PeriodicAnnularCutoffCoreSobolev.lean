import PeriodicAnnularCutoffCoreFrequencyDecay
import PeriodicCollarParentRealFourierRead
import AffineCutoffStress

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Field" => 𝓢(V, C³)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

private theorem annularSobolevWeight_nat_le_one_add_norm_pow (m : ℕ) (ξ : V) :
    annularSobolevWeight (m : ℝ) ξ ≤ (1 + ‖ξ‖) ^ m := by
  unfold annularSobolevWeight
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)
    (show 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 by nlinarith only [norm_nonneg ξ])
    (show 0 ≤ (m : ℝ) / 2 by positivity)
  refine h.trans_eq ?_
  rw [← Real.rpow_natCast (1 + ‖ξ‖) 2, ← Real.rpow_mul (by positivity),
    show (↑(2 : ℕ) : ℝ) * ((m : ℝ) / 2) = m by push_cast; ring, Real.rpow_natCast]

set_option maxHeartbeats 1400000 in
private theorem exists_schwartzSobolevCoordinate_le_of_fourier_decay
    (f : Field) (k : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hDecay : ∀ ξ : V, ‖(𝓕 f : Field) ξ‖ ≤ D / (1 + ‖ξ‖) ^ (k + 2)) :
    ∃ z : Packet, RepresentsFourierSobolev (k : ℝ) (f.toLp 2 vol) z ∧
      ‖z‖ ≤ D * inverseBesselWeightTwoNorm := by
  let g (ξ : V) := (annularSobolevWeight (k : ℝ) ξ : ℂ) • (𝓕 f : Field) ξ
  let major := D • annularSobolevWeight (-2)
  have hm : MemLp major 2 vol := memLp_inverseBesselWeight_two.const_smul D
  have hgMeas : AEStronglyMeasurable g vol :=
    ((Complex.continuous_ofReal.comp (continuous_annularSobolevWeight (k : ℝ))).smul
      (𝓕 f : Field).continuous).aestronglyMeasurable
  have hPoint (ξ : V) : ‖g ξ‖ ≤ ‖major ξ‖ := by
    have hW₀ := (annularSobolevWeight_pos (-2) ξ).le
    have hF : annularSobolevWeight (↑(k + 2) : ℝ) ξ * ‖(𝓕 f : Field) ξ‖ ≤ D := by
      calc
        _ ≤ (1 + ‖ξ‖) ^ (k + 2) * ‖(𝓕 f : Field) ξ‖ :=
          mul_le_mul_of_nonneg_right (annularSobolevWeight_nat_le_one_add_norm_pow (k + 2) ξ) (norm_nonneg _)
        _ ≤ D := by
          rw [mul_comm]
          exact (le_div_iff₀ (by positivity)).mp (hDecay ξ)
    have hW : annularSobolevWeight (k : ℝ) ξ =
        annularSobolevWeight (-2) ξ * annularSobolevWeight (↑(k + 2) : ℝ) ξ := by
      rw [← annularSobolevWeight_add]
      congr 1
      push_cast
      ring
    rw [show g ξ = _ from rfl, norm_smul, Complex.norm_of_nonneg (annularSobolevWeight_pos _ _).le,
      show major ξ = D * annularSobolevWeight (-2) ξ from rfl, Real.norm_of_nonneg (mul_nonneg hD hW₀),
      hW, mul_assoc, mul_comm D]
    exact mul_le_mul_of_nonneg_left hF hW₀
  have hg : MemLp g 2 vol := hm.of_le hgMeas (Eventually.of_forall hPoint)
  refine ⟨hg.toLp g, ?_, ?_⟩
  · have hF : ((𝓕 (f.toLp 2 vol) : Packet) : V → C³) =ᵐ[vol] (𝓕 f : Field) := by
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 f : Field).coeFn_toLp 2 vol
    filter_upwards [hg.coeFn_toLp, hF] with ξ hξ hFourier
    change hg.toLp g ξ = annularSobolevWeight (k : ℝ) ξ • (𝓕 (f.toLp 2 vol) : Packet) ξ
    have hScalar : (annularSobolevWeight (k : ℝ) ξ : ℂ) • (𝓕 f : Field) ξ =
        annularSobolevWeight (k : ℝ) ξ • (𝓕 f : Field) ξ :=
      PiLp.ext fun _ => Complex.real_smul.symm
    exact hξ.trans (hScalar.trans (congrArg (annularSobolevWeight (k : ℝ) ξ • ·) hFourier.symm))
  · rw [Lp.norm_toLp]
    calc
      _ ≤ (eLpNorm major 2 vol).toReal := ENNReal.toReal_mono hm.eLpNorm_lt_top.ne
        (eLpNorm_mono_ae (Eventually.of_forall hPoint))
      _ = D * inverseBesselWeightTwoNorm := by
        dsimp only [major, inverseBesselWeightTwoNorm]
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hD, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- The fixed-cutoff annular piece in a bounded affine chart has a
    uniform Sobolev coordinate of every fixed integer order. The
    constant uses the Fourier energy of the original uncut section. -/
theorem exists_periodicTerminalAnnular_cutoff_sobolevCoordinate
    (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ)) (k : ℕ) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ C ≥ (0 : ℝ), ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
      ∀ S : Finset WaveVector, (0 : WaveVector) ∉ S → (∀ m, -m ∈ S ↔ m ∈ S) →
      ∀ {a A : ℝ}, 1 ≤ a → 0 ≤ A → (∀ m ∈ S, frequencyMagnitude m ≤ 4 * a) →
      a * ∑ m ∈ S, velocityModeEnergy w m ≤ A ^ 2 →
      ∀ (center : Space) (L : V →L[ℝ] V), ‖L‖ ≤ a⁻¹ * B →
      ∀ (G : Space →L[ℝ] Space), ‖G‖ ≤ E →
        ∃ (f : Field) (z : Packet),
          (∀ y, f y = χ y • complexAffineVelocity (a⁻¹ •
            G (periodicTerminalAnnularVelocity S w (center + chart (L y))))) ∧
          RepresentsFourierSobolev (k : ℝ) (f.toLp 2 vol) z ∧ ‖z‖ ≤ C * A := by
  obtain ⟨D, hD, hDecay⟩ := exists_periodicTerminalAnnular_cutoff_fourier_decay χ (k + 2) hB
  let C₀ := (‖complexAffineOperator‖ * E) * (3 * D)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hM : 0 ≤ inverseBesselWeightTwoNorm := ENNReal.toReal_nonneg
  refine ⟨C₀ * inverseBesselWeightTwoNorm, mul_nonneg hC₀ hM, ?_⟩
  intro w hw S hZero hSym a A ha hA hModes hEnergy center L hL G hG
  let v (y : V) := periodicTerminalAnnularVelocity S w (center + chart (L y))
  have hv : ContDiff ℝ ∞ v :=
    (smooth_periodicTerminalAnnularVelocity S w).comp (contDiff_const.add (chart.contDiff.comp L.contDiff))
  let h (i : Fin 3) (y : V) := χ y * ((a⁻¹ : ℝ) : ℂ) * (v y i : ℂ)
  have hSmooth (i : Fin 3) : ContDiff ℝ ∞ (h i) :=
    ((χ.smooth ⊤).mul contDiff_const).mul
      (Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).contDiff.comp hv))
  have hCompact (i : Fin 3) : HasCompactSupport (h i) := (hχ.mul_right).mul_right
  let ψ (i : Fin 3) : 𝓢(V, ℂ) := (hCompact i).toSchwartzMap (hSmooth i)
  let f₀ := terminalComplexChartSchwartzVelocity ψ
  let f := SchwartzMap.postcompCLM (complexAffineOperator G) f₀
  have hFourier (ξ : V) : ‖(𝓕 f : Field) ξ‖ ≤ C₀ * A / (1 + ‖ξ‖) ^ (k + 2) := by
    let K := D * A / (1 + ‖ξ‖) ^ (k + 2)
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hψ (i : Fin 3) : ‖(𝓕 (ψ i) : 𝓢(V, ℂ)) ξ‖ ≤ K := by
      rw [SchwartzMap.fourier_coe]
      exact hDecay hw S hZero hSym ha hA hModes hEnergy center L hL i ξ
    let U : C³ := WithLp.toLp 2 (fun i : Fin 3 => (𝓕 (ψ i) : 𝓢(V, ℂ)) ξ)
    have hU : ‖U‖ ≤ 3 * K := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [EuclideanSpace.norm_sq_eq]
      calc
        _ ≤ ∑ _ : Fin 3, K ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hψ i) 2
        _ ≤ (3 * K) ^ 2 := by simp; nlinarith only [sq_nonneg K]
    have hOp : ‖complexAffineOperator G‖ ≤ ‖complexAffineOperator‖ * E :=
      (complexAffineOperator.le_opNorm G).trans (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
    change ‖(𝓕 (SchwartzMap.postcompCLM (complexAffineOperator G) f₀) : Field) ξ‖ ≤ _
    rw [fourier_terminalComplexChartSchwartzVelocity_postcomp G ψ ξ]
    calc
      _ ≤ (‖complexAffineOperator‖ * E) * ‖U‖ := (complexAffineOperator G).le_of_opNorm_le hOp U
      _ ≤ (‖complexAffineOperator‖ * E) * (3 * K) :=
        mul_le_mul_of_nonneg_left hU (mul_nonneg (norm_nonneg complexAffineOperator) hE)
      _ = _ := by dsimp only [C₀, K]; ring
  obtain ⟨z, hz, hNorm⟩ := exists_schwartzSobolevCoordinate_le_of_fourier_decay f k
    (mul_nonneg hC₀ hA) hFourier
  refine ⟨f, z, ?_, hz, hNorm.trans_eq (by ring)⟩
  intro y
  have hBase : f₀ y = χ y • complexAffineVelocity (a⁻¹ • v y) := by
    apply PiLp.ext
    intro i
    rw [terminalComplexChartSchwartzVelocity_apply]
    change χ y * ((a⁻¹ : ℝ) : ℂ) * (v y i : ℂ) = χ y * ((a⁻¹ * v y i : ℝ) : ℂ)
    rw [Complex.ofReal_mul, mul_assoc]
  change complexAffineOperator G (f₀ y) = _
  rw [hBase, map_smul, complexAffineOperator_apply_real, map_smul]

#print axioms exists_periodicTerminalAnnular_cutoff_sobolevCoordinate

end NavierStokes
