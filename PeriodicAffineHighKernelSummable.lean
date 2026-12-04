import PeriodicAffineHighDerivativeKernel
import FourierRecovery

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Smooth periodic velocity makes every affine high-kernel pairing
    absolutely summable over both input lattices. -/
theorem summable_norm_affineHighKernel_source_terms
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space)
    (S : Set WaveVector) (j i : Fin 3) :
    Summable (fun z : PeriodicSourceIndex =>
      ‖velocityFourierCoeff u z.1.1 z.1.2 * velocityFourierCoeff u z.2.1 z.2.2 *
        affineHighDerivativeKernel scale e center Ψ S j i z‖) := by
  classical
  let c := velocityFourierCoeff u
  let F := affineHighDerivativeProfile scale e Ψ j i
  let L := ∫ y, ‖F y‖
  let H := affineHighDerivativeKernel scale e center Ψ S j i
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  let M (p : WaveVector × Fin 3) := ‖c p.1‖
  have hM : Summable M := by
    refine (summable_prod_of_nonneg (fun p => norm_nonneg (c p.1))).mpr
      ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    simpa only [M, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hc.mul_left 3
  have hpair : Summable (fun z : PeriodicSourceIndex => M z.1 * M z.2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨fun p => hM.mul_left (M p), ?_⟩
    change Summable (fun p : WaveVector × Fin 3 => ∑' q : WaveVector × Fin 3, M p * M q)
    simpa only [hM.tsum_mul_left] using hM.mul_right (∑' p, M p)
  have hsample (k : WaveVector) :
      ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ≤ L := by
    unfold affineScalarFourierTest
    calc
      _ ≤ ∫ y, ‖F y * modeCharacter k ((scale⁻¹ • e.toContinuousLinearMap) y + center)‖ :=
        norm_integral_le_integral_norm _
      _ = _ := by simp only [norm_mul, norm_modeCharacter, mul_one, L]
  have hH (z : PeriodicSourceIndex) : ‖H z‖ ≤ L := by
    by_cases hz : z.1.1 ∈ S ∧ z.1.2 = j ∧ z.2.2 = i
    · simpa [H, affineHighDerivativeKernel, hz] using hsample (z.1.1 + z.2.1)
    · simpa [H, affineHighDerivativeKernel, hz] using hL
  apply (hpair.mul_right L).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  simp only [norm_mul]
  calc
    _ ≤ (‖c z.1.1‖ * ‖c z.2.1‖) * ‖H z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul (norm_le_pi_norm (c z.1.1) z.1.2)
        (norm_le_pi_norm (c z.2.1) z.2.2) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hH z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end NavierStokes
