import PeriodicAffineSobolevUniformBudget

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The fourth power of an L⁴ norm is the integral of the fourth power. -/
theorem MemLp.integral_norm_pow_four_eq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {z : X → F} (hz : MemLp z 4 μ) :
    (∫ t, ‖z t‖ ^ 4 ∂μ) = (eLpNorm z 4 μ).toReal ^ 4 := by
  have hi := MemLp.integrable_norm_pow_four hz
  have hp (p : ℕ) (hp : p ≠ 0) :
      eLpNorm z (p : ℝ≥0∞) μ ^ p = ∫⁻ t, ‖z t‖ₑ ^ p ∂μ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := z) (μ := μ) (p := (p : ℝ≥0)) (by exact_mod_cast hp)
    simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using h
  have he : eLpNorm z 4 μ ^ (4 : ℕ) = ∫⁻ t, ENNReal.ofReal (‖z t‖ ^ 4) ∂μ := by
    calc
      _ = ∫⁻ t, ‖z t‖ₑ ^ (4 : ℕ) ∂μ := hp 4 (by norm_num)
      _ = _ := by
        apply lintegral_congr
        intro t
        rw [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)] at he
  have hr := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _)] using hr.symm

/-- Unit L⁴ Fourier–Sobolev tests share a single affine residual energy
    budget chosen before their frames or profiles. -/
theorem exists_uniform_affineSobolev_unitTestEnergy_budget
    {duration E R s : ℝ} (hduration : 0 ≤ duration) (hE : 1 ≤ E)
    (hR : 0 ≤ R) (hs : 1 ≤ s) :
    ∃ budget ≥ (0 : ℝ), ∀ (L : ℝ) (e : ℝ → Space ≃L[ℝ] Space)
      (Ψ : ℝ → Space → Space) (z : ℝ → AffinePacketVectorL2),
      MovingAffineTestGeometry duration R L e Ψ →
      (∀ t ∈ Icc 0 duration, ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 duration)), ∃ u : AffinePacketVectorL2,
        (∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ t (chart x))) ∧ RepresentsFourierSobolev s u (z t)) →
      MemLp z 4 ((volume : Measure ℝ).restrict (Ioc 0 duration)) →
      eLpNorm z 4 ((volume : Measure ℝ).restrict (Ioc 0 duration)) ≤ 1 →
      MovingAffineIntegratedEnergy duration E R budget Ψ := by
  obtain ⟨budget, hb, htest⟩ := exists_uniform_affineSobolevTestEnergy_budget
    (B := 1) hduration hE hR hs
  refine ⟨budget, hb, ?_⟩
  intro L e Ψ z geom hframe hrep hz hnorm
  apply htest L e Ψ z geom hframe hrep hz
  rw [intervalIntegral.integral_of_le hduration, MemLp.integral_norm_pow_four_eq hz]
  have hnorm' : (eLpNorm z 4 ((volume : Measure ℝ).restrict (Ioc 0 duration))).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hnorm
  simpa only [one_pow] using pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm' 4

end NavierStokes
