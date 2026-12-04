import PeriodicCollarParentUniformCenteredLift
import AffineCutoffGradientProduct

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The real chart lift encoded as a complex Euclidean Schwartz velocity. -/
noncomputable def terminalChartSchwartzVelocity (Q : 𝓢(Space, Space)) : 𝓢(V, C³) :=
  SchwartzMap.postcompCLM complexAffineVelocityCLM
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ chart Q)

theorem terminalChartSchwartzVelocity_apply (Q : 𝓢(Space, Space)) (y : V) :
    terminalChartSchwartzVelocity Q y = complexAffineVelocity (Q (chart y)) := rfl

private theorem norm_sq_complexAffineVelocity_le_terminal (w : Space) :
    ‖complexAffineVelocity w‖ ^ 2 ≤ 3 * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      change ‖(w i : ℂ)‖ ^ 2 ≤ ‖w‖ ^ 2
      rw [Complex.norm_real]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w i) _
    _ = _ := by simp [nsmul_eq_mul]

private theorem norm_le_three_mul_norm_chart (y : V) : ‖y‖ ≤ 3 * ‖chart y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, ‖chart y‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (chart y) i) _
    _ ≤ _ := by simp [nsmul_eq_mul]; nlinarith only [sq_nonneg ‖chart y‖]

set_option maxHeartbeats 2800000 in
/-- Uniform sixth-order pointwise decay gives a Hilbert norm cap for the
    exact lift without any assertion about the energy of the uncut flow. -/
theorem exists_norm_terminalChartSchwartzVelocity_toLp_le_of_decay {C : ℝ} (hC : 0 ≤ C) :
    ∃ A ≥ (0 : ℝ), ∀ Q : 𝓢(Space, Space),
      (∀ y, ‖Q y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) →
      ‖(terminalChartSchwartzVelocity Q).toLp 2 (volume : Measure V)‖ ≤ A := by
  let B := (3 : ℝ) ^ (6 : ℕ) * C
  let f (y : V) := (1 + ‖y‖)⁻¹ ^ (12 : ℕ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hDim : (Module.finrank ℝ V : ℝ) < 12 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hf : Integrable f volume := by
    have hEq (y : V) : (1 + ‖y‖) ^ (-(12 : ℝ)) = f y := by
      change (1 + ‖y‖) ^ (-(12 : ℝ)) = (1 + ‖y‖)⁻¹ ^ (12 : ℕ)
      rw [Real.rpow_neg (by positivity), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_pow]
    simpa only [hEq] using (integrable_one_add_norm (μ := (volume : Measure V)) (r := 12) hDim)
  let a := 3 * B ^ 2 * ∫ y, f y
  have ha : 0 ≤ a := mul_nonneg (by positivity) (integral_nonneg (by intro y; dsimp only [f]; positivity))
  refine ⟨Real.sqrt a, Real.sqrt_nonneg a, ?_⟩
  intro Q hQ
  let U := terminalChartSchwartzVelocity Q
  let u : Packet := U.toLp 2 volume
  have hu : ∀ᵐ y ∂(volume : Measure V), u y = U y := (U.memLp 2 volume).coeFn_toLp
  have hPoint (y : V) : ‖U y‖ ^ 2 ≤ (3 * B ^ 2) * f y := by
    have hDen : 0 < 1 + ‖y‖ := by positivity
    have hChart : 1 + ‖y‖ ≤ 3 * (1 + ‖chart y‖) := by
      linarith only [norm_le_three_mul_norm_chart y]
    have hQy : ‖Q (chart y)‖ ≤ B / (1 + ‖y‖) ^ (6 : ℕ) := by
      refine (hQ (chart y)).trans ?_
      apply (div_le_div_iff₀ (pow_pos (by positivity : 0 < 1 + ‖chart y‖) _) (pow_pos hDen _)).mpr
      rw [show B * (1 + ‖chart y‖) ^ (6 : ℕ) = C * (3 * (1 + ‖chart y‖)) ^ (6 : ℕ) by
        dsimp only [B]; rw [mul_pow]; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDen.le hChart _) hC
    calc
      ‖U y‖ ^ 2 ≤ 3 * ‖Q (chart y)‖ ^ 2 := norm_sq_complexAffineVelocity_le_terminal _
      _ ≤ 3 * (B / (1 + ‖y‖) ^ (6 : ℕ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQy _) (by norm_num)
      _ = _ := by dsimp only [f]; rw [div_pow, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_eq_mul_inv]; ring
  have hi : Integrable (fun y => ‖u y‖ ^ 2) (volume : Measure V) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hInt := integral_mono_ae hi (hf.const_mul (3 * B ^ 2)) (hu.mono fun y hy => by
    change ‖u y‖ ^ 2 ≤ (3 * B ^ 2) * f y
    rw [hy]
    exact hPoint y)
  rw [integral_sq_norm_lp_eq, integral_const_mul] at hInt
  change ‖u‖ ≤ Real.sqrt a
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ((Real.sq_sqrt ha).symm ▸ hInt)

#print axioms exists_norm_terminalChartSchwartzVelocity_toLp_le_of_decay

end NavierStokes
