import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The force pullback from the child to the root at relative scale q. -/
def rootForceSpatialScale (q : ℝ) (f : V → F) (x : V) : F :=
  ((q ^ 3 : ℝ) : ℂ) • f (q • x)

/-- Fourier scaling of a force includes exact cancellation of its cubic
    amplitude against the three-dimensional Jacobian. -/
theorem fourier_rootForceSpatialScale {q : ℝ} (hq : 0 < q) (f : V → F) (ξ : V) :
    𝓕 (rootForceSpatialScale q f) ξ = 𝓕 f (q⁻¹ • ξ) := by
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  letI : IsScalarTower ℝ ℂ F := IsScalarTower.restrictScalars ℝ ℂ F
  rw [Real.fourier_eq, Real.fourier_eq]
  let J (x : V) := 𝐞 (-⟪x, q⁻¹ • ξ⟫_ℝ) • f x
  have hpoint (x : V) :
      𝐞 (-⟪x, ξ⟫_ℝ) • rootForceSpatialScale q f x = ((q ^ 3 : ℝ) : ℂ) • J (q • x) := by
    have hinner : ⟪q • x, q⁻¹ • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    dsimp only [J]
    rw [hinner]
    simp only [rootForceSpatialScale, Circle.smul_def, smul_smul, mul_comm]
  simp only [hpoint, integral_smul]
  have hscale := (volume : Measure V).integral_comp_smul_of_nonneg J q (hR := hq.le)
  rw [show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace]] at hscale
  calc
    _ = ((q ^ 3 : ℝ) : ℂ) • ((q ^ 3)⁻¹ • ∫ v : V, J v) :=
      congrArg (fun a : F => ((q ^ 3 : ℝ) : ℂ) • a) hscale
    _ = _ := by
      change (q ^ 3 : ℝ) • ((q ^ 3 : ℝ)⁻¹ • (∫ v : V, J v)) = ∫ v : V, J v
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'), one_smul]

/-- Fourier density for the squared homogeneous order-s spatial norm.
    Finiteness is recorded by integrability of this density. -/
noncomputable def rootForceSobolevDensity (s : ℝ) (f : V → F) (ξ : V) : ℝ :=
  ‖ξ‖ ^ (2 * s) * ‖𝓕 f ξ‖ ^ 2

omit [CompleteSpace F] in
private theorem rootForceSobolevDensity_nonneg (s : ℝ) (f : V → F) (ξ : V) :
    0 ≤ rootForceSobolevDensity s f ξ := by
  unfold rootForceSobolevDensity
  positivity

private theorem rootForceSobolevDensity_scale {q : ℝ} (hq : 0 < q)
    (s : ℝ) (f : V → F) (ξ : V) :
    rootForceSobolevDensity s (rootForceSpatialScale q f) ξ =
      q ^ (2 * s) * rootForceSobolevDensity s f (q⁻¹ • ξ) := by
  have hnorm : ‖ξ‖ = q * ‖q⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← mul_assoc,
      mul_inv_cancel₀ hq.ne', one_mul]
  unfold rootForceSobolevDensity
  rw [fourier_rootForceSpatialScale hq]
  conv_lhs => rw [hnorm, Real.mul_rpow hq.le (norm_nonneg _), mul_assoc]

/-- The homogeneous order-s spatial size of a force. When its Fourier
    density is integrable, this is the homogeneous Sobolev norm. -/
noncomputable def rootForceHomogeneousSize (s : ℝ) (f : V → F) : ℝ :=
  (∫ ξ : V, rootForceSobolevDensity s f ξ) ^ (1 / 2 : ℝ)

/-- Spatial scaling of the finite homogeneous Sobolev norm. -/
theorem rootForceHomogeneousSize_scale {q : ℝ} (hq : 0 < q) (s : ℝ) (f : V → F)
    (hf : Integrable (rootForceSobolevDensity s f) vol) :
    Integrable (rootForceSobolevDensity s (rootForceSpatialScale q f)) vol ∧
      rootForceHomogeneousSize s (rootForceSpatialScale q f) =
        q ^ (3 / 2 + s) * rootForceHomogeneousSize s f := by
  let J := rootForceSobolevDensity s f
  have hJ : Integrable J vol := hf
  have hJ₀ : 0 ≤ ∫ ξ : V, J ξ := integral_nonneg (rootForceSobolevDensity_nonneg s f)
  have hscale : rootForceSobolevDensity s (rootForceSpatialScale q f) =
      fun ξ => q ^ (2 * s) * J (q⁻¹ • ξ) :=
    funext (rootForceSobolevDensity_scale hq s f)
  constructor
  · rw [hscale]
    exact (hJ.comp_smul (inv_ne_zero hq.ne')).const_mul _
  · unfold rootForceHomogeneousSize
    rw [hscale, integral_const_mul, (volume : Measure V).integral_comp_smul_of_nonneg J q⁻¹
      (hR := inv_nonneg.mpr hq.le), show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace]]
    rw [inv_pow, inv_inv, smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hq, Real.mul_rpow (Real.rpow_nonneg hq.le _) hJ₀, ← Real.rpow_mul hq.le]
    congr 2; ring

/-- The exact time and space pullback of a force under parabolic dilation. -/
def rootForceParabolicScale (q : ℝ) (f : ℝ → V → F) (t : ℝ) : V → F :=
  rootForceSpatialScale q (f (q ^ 2 * t))

/-- The time density giving the L^{4/3} homogeneous Sobolev norm. -/
noncomputable def rootForceTimeDensity (s : ℝ) (f : ℝ → V → F) (t : ℝ) : ℝ :=
  rootForceHomogeneousSize s (f t) ^ (4 / 3 : ℝ)

/-- The homogeneous mixed size L^{4/3}_t dot H^s_x, with integrability
    of the spectral and time densities as the finiteness conditions. -/
noncomputable def rootForceMixedSize (s : ℝ) (f : ℝ → V → F) : ℝ :=
  (∫ t : ℝ, rootForceTimeDensity s f t) ^ (3 / 4 : ℝ)

set_option maxHeartbeats 1400000 in
/-- The mixed homogeneous force norm scales by q^s. In particular the
    exponent of the root residual at s = -1 - η is -1 - η. -/
theorem rootForceMixedSize_scale {q : ℝ} (hq : 0 < q) (s : ℝ) (f : ℝ → V → F)
    (hf : ∀ t, Integrable (rootForceSobolevDensity s (f t)) vol)
    (ht : Integrable (rootForceTimeDensity s f) volume) :
    (∀ t, Integrable (rootForceSobolevDensity s (rootForceParabolicScale q f t)) vol) ∧
      Integrable (rootForceTimeDensity s (rootForceParabolicScale q f)) volume ∧
      rootForceMixedSize s (rootForceParabolicScale q f) = q ^ s * rootForceMixedSize s f := by
  let J := rootForceTimeDensity s f
  let c := (3 / 2 + s) * (4 / 3)
  have hJ : Integrable J volume := ht
  have hJ₀ : 0 ≤ ∫ t : ℝ, J t := integral_nonneg fun t => by
    dsimp only [J, rootForceTimeDensity]
    exact Real.rpow_nonneg (Real.rpow_nonneg
      (integral_nonneg (rootForceSobolevDensity_nonneg s (f t))) _) _
  have hf₀ (t : ℝ) : 0 ≤ rootForceHomogeneousSize s (f t) :=
    Real.rpow_nonneg (integral_nonneg (rootForceSobolevDensity_nonneg s (f t))) _
  have hspace (t : ℝ) := rootForceHomogeneousSize_scale hq s (f (q ^ 2 * t)) (hf _)
  have htime : rootForceTimeDensity s (rootForceParabolicScale q f) =
      fun t => q ^ c * J (q ^ 2 • t) := by
    funext t
    simp only [rootForceTimeDensity, rootForceParabolicScale, smul_eq_mul]
    rw [(hspace t).2, Real.mul_rpow (Real.rpow_nonneg hq.le _) (hf₀ _), ← Real.rpow_mul hq.le]
    rfl
  refine ⟨fun t => (hspace t).1, ?_, ?_⟩
  · rw [htime]
    exact (hJ.comp_smul (sq_pos_of_pos hq).ne').const_mul _
  · unfold rootForceMixedSize
    rw [htime, integral_const_mul, (volume : Measure ℝ).integral_comp_smul_of_nonneg J (q ^ 2)
      (hR := sq_nonneg q), Module.finrank_self, pow_one, smul_eq_mul]
    rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_neg hq.le, ← Real.rpow_add hq,
      Real.mul_rpow (Real.rpow_nonneg hq.le _) hJ₀, ← Real.rpow_mul hq.le]
    congr 2
    dsimp only [c]
    ring

end NavierStokes
