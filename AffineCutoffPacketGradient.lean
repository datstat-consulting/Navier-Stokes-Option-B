import AffineCutoffDerivativeBound
import AffineBandContinuousRepresentative

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

/-- A cutoff and fixed real coordinate maps preserve a pointwise gradient
    bound in terms of the compact-band packet energy. -/
theorem norm_fderiv_cutoff_compactBand_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set V} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r)
    (hball : K ⊆ Metric.closedBall (0 : V) r) {u : Packet}
    (hu : u ∈ packetFourierBand K) {F : V → C³} (hF : Continuous F)
    (hrep : F =ᵐ[vol] (u : V → C³))
    (L : X →L[ℝ] V) (R : C³ →L[ℝ] Y) {a : X → ℝ} {x : X}
    (ha : DifferentiableAt ℝ a x) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha0 : ‖a x‖ ≤ A) (ha1 : ‖fderiv ℝ a x‖ ≤ B) :
    ‖fderiv ℝ (fun y => a y • R (F (L y))) x‖ ≤
      (A * ‖R‖ * ((2 * Real.pi) * r *
        Real.sqrt (vol (Metric.closedBall 0 r)).toReal) * ‖L‖ +
        B * ‖R‖ * Real.sqrt (vol K).toReal) * ‖u‖ := by
  let C₀ := Real.sqrt (vol K).toReal
  let C₁ := (2 * Real.pi) * r * Real.sqrt (vol (Metric.closedBall 0 r)).toReal
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hFsmooth := continuous_representative_of_compact_packetBand_smooth hK hu hF hrep
  have hFd := hFsmooth.differentiable (by simp) (L x)
  have hF0 : ‖F (L x)‖ ≤ C₀ * ‖u‖ := norm_continuous_packetRepresentative_le hK hu hF hrep _
  have hF1 : ‖fderiv ℝ F (L x)‖ ≤ C₁ * ‖u‖ :=
    norm_fderiv_continuous_packetRepresentative_le hr hball hu hF hrep _
  let f (y : X) := R (F (L y))
  have hfd : HasFDerivAt f (R.comp ((fderiv ℝ F (L x)).comp L)) x :=
    R.hasFDerivAt.comp x (hFd.hasFDerivAt.comp x L.hasFDerivAt)
  have hf0 : ‖f x‖ ≤ ‖R‖ * (C₀ * ‖u‖) :=
    (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hF0 (norm_nonneg _))
  have hf1 : ‖fderiv ℝ f x‖ ≤ ‖R‖ * ((C₁ * ‖u‖) * ‖L‖) := by
    rw [hfd.fderiv]
    calc
      _ ≤ ‖R‖ * ‖(fderiv ℝ F (L x)).comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖R‖ * (‖fderiv ℝ F (L x)‖ * ‖L‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ _ := by gcongr
  calc
    _ ≤ ‖a x‖ * ‖fderiv ℝ f x‖ + ‖fderiv ℝ a x‖ * ‖f x‖ :=
      norm_fderiv_real_smul_le ha hfd.differentiableAt
    _ ≤ A * (‖R‖ * ((C₁ * ‖u‖) * ‖L‖)) + B * (‖R‖ * (C₀ * ‖u‖)) := by
      gcongr
    _ = _ := by dsimp only [C₀, C₁]; ring

end NavierStokes
