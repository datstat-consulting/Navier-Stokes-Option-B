import RootForceHomogeneousScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

/-- Fourier density of the squared inhomogeneous Sobolev norm. -/
noncomputable def rootForceBesselDensity (s : ℝ) (f : V → F) (ξ : V) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2

/-- The time density for L^{4/3} of the inhomogeneous Sobolev norm. -/
noncomputable def rootForceBesselTimeDensity (s : ℝ) (f : ℝ → V → F) (t : ℝ) : ℝ :=
  ((∫ ξ : V, rootForceBesselDensity s (f t) ξ) ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ)

/-- The inhomogeneous mixed norm for the finite child-normalized forces. -/
noncomputable def rootForceBesselMixedSize (s : ℝ) (f : ℝ → V → F) : ℝ :=
  (∫ t : ℝ, rootForceBesselTimeDensity s f t) ^ (3 / 4 : ℝ)

private theorem homogeneousWeight_le_of_frequencyFloor
    {s r : ℝ} (hs : s ≤ 0) (hr : 0 < r) {ξ : V} (hξ : r ≤ ‖ξ‖) :
    ‖ξ‖ ^ (2 * s) ≤ (1 + (r ^ 2)⁻¹) ^ (-s) * (1 + ‖ξ‖ ^ 2) ^ s := by
  let A := 1 + (r ^ 2)⁻¹
  let B := ‖ξ‖ ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := sq_pos_of_pos (hr.trans_le hξ)
  have hB₂ : r ^ 2 ≤ B := pow_le_pow_left₀ hr.le hξ 2
  have hterm : 1 ≤ (r ^ 2)⁻¹ * B := by
    calc
      1 = (r ^ 2)⁻¹ * r ^ 2 := (inv_mul_cancel₀ (pow_ne_zero _ hr.ne')).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hB₂ (inv_nonneg.mpr (sq_nonneg r))
  have hAB : 1 + B ≤ A * B := by
    dsimp only [A]
    rw [add_mul, one_mul]
    linarith
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + B) hAB (neg_nonneg.mpr hs)
  have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos (mul_pos hA hB) (-s))
    (Real.rpow_pos_of_pos (by positivity : 0 < 1 + B) (-s))).2 hpow
  rw [← Real.rpow_neg (mul_nonneg hA.le hB.le), ← Real.rpow_neg (by positivity : 0 ≤ 1 + B),
    neg_neg, Real.mul_rpow hA.le hB.le] at hinv
  have hout := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hA.le (-s))
  rw [← mul_assoc, ← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero, one_mul] at hout
  have hconvert : B ^ s = ‖ξ‖ ^ (2 * s) := by
    dsimp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]
    rfl
  rw [hconvert] at hout
  exact hout

private theorem rootForceSobolevDensity_le_bessel_of_frequencyFloor
    {s r : ℝ} (hs : s ≤ 0) (hr : 0 < r) (f : V → F)
    (hband : ∀ᵐ ξ ∂vol, ‖ξ‖ < r → 𝓕 f ξ = 0) :
    ∀ᵐ ξ ∂vol,
      rootForceSobolevDensity s f ξ ≤ (1 + (r ^ 2)⁻¹) ^ (-s) * rootForceBesselDensity s f ξ := by
  filter_upwards [hband] with ξ hξ
  by_cases h : ‖ξ‖ < r
  · simp [rootForceSobolevDensity, rootForceBesselDensity, hξ h]
  · unfold rootForceSobolevDensity rootForceBesselDensity
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (homogeneousWeight_le_of_frequencyFloor hs hr (le_of_not_gt h))
      (sq_nonneg _)

/-- A fixed positive lower Fourier radius makes the inhomogeneous
    Sobolev tolerance control the homogeneous norm needed for dilation. -/
theorem rootForceHomogeneousSize_le_bessel_of_frequencyFloor
    {s r : ℝ} (hs : s ≤ 0) (hr : 0 < r) (f : V → F)
    (hband : ∀ᵐ ξ ∂vol, ‖ξ‖ < r → 𝓕 f ξ = 0)
    (hmeas : AEStronglyMeasurable (rootForceSobolevDensity s f) vol)
    (hint : Integrable (rootForceBesselDensity s f) vol) :
    Integrable (rootForceSobolevDensity s f) vol ∧
      rootForceHomogeneousSize s f ≤
        (1 + (r ^ 2)⁻¹) ^ (-s / 2) * ((∫ ξ : V, rootForceBesselDensity s f ξ) ^ (1 / 2 : ℝ)) := by
  let C := (1 + (r ^ 2)⁻¹) ^ (-s)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hpoint := rootForceSobolevDensity_le_bessel_of_frequencyFloor hs hr f hband
  have hn (ξ : V) : 0 ≤ rootForceSobolevDensity s f ξ := by
    unfold rootForceSobolevDensity
    positivity
  have hB (ξ : V) : 0 ≤ rootForceBesselDensity s f ξ := by
    unfold rootForceBesselDensity
    positivity
  have hI : Integrable (rootForceSobolevDensity s f) vol := by
    apply (hint.const_mul C).mono' hmeas
    filter_upwards [hpoint] with ξ hξ
    rwa [Real.norm_of_nonneg (hn ξ)]
  refine ⟨hI, ?_⟩
  have horder := integral_mono_ae hI (hint.const_mul C) hpoint
  rw [integral_const_mul] at horder
  unfold rootForceHomogeneousSize
  refine (Real.rpow_le_rpow (integral_nonneg hn) horder (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [Real.mul_rpow hC (integral_nonneg hB)]
  congr 1
  dsimp only [C]
  rw [← Real.rpow_mul (by positivity)]
  ring_nf

/-- The thirteen child-normalized residual sectors projected to a fixed
    annulus may use inhomogeneous tolerances before being pulled to the
    root. The lower Fourier bound is the assumption connecting these norms. -/
theorem rootForceMixedSize_scale_le_bessel_of_frequencyFloor
    {q s r : ℝ} (hq : 0 < q) (hs : s ≤ 0) (hr : 0 < r) (f : ℝ → V → F)
    (hband : ∀ t, ∀ᵐ ξ ∂vol, ‖ξ‖ < r → 𝓕 (f t) ξ = 0)
    (hsm : ∀ t, AEStronglyMeasurable (rootForceSobolevDensity s (f t)) vol)
    (hsi : ∀ t, Integrable (rootForceBesselDensity s (f t)) vol)
    (htm : AEStronglyMeasurable (rootForceTimeDensity s f) volume)
    (hti : Integrable (rootForceBesselTimeDensity s f) volume) :
    (∀ t, Integrable (rootForceSobolevDensity s (rootForceParabolicScale q f t)) vol) ∧
    Integrable (rootForceTimeDensity s (rootForceParabolicScale q f)) volume ∧
    rootForceMixedSize s (rootForceParabolicScale q f) ≤
      q ^ s * ((1 + (r ^ 2)⁻¹) ^ (-s / 2) * rootForceBesselMixedSize s f) := by
  let C := (1 + (r ^ 2)⁻¹) ^ (-s / 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hslice (t : ℝ) :=
    rootForceHomogeneousSize_le_bessel_of_frequencyFloor hs hr (f t) (hband t) (hsm t) (hsi t)
  have hH₀ (t : ℝ) : 0 ≤ rootForceHomogeneousSize s (f t) := by
    unfold rootForceHomogeneousSize
    exact Real.rpow_nonneg (integral_nonneg fun ξ => by unfold rootForceSobolevDensity; positivity) _
  have hB₀ (t : ℝ) : 0 ≤ ∫ ξ : V, rootForceBesselDensity s (f t) ξ :=
    integral_nonneg fun ξ => by unfold rootForceBesselDensity; positivity
  have hpoint (t : ℝ) : rootForceTimeDensity s f t ≤ C ^ (4 / 3 : ℝ) * rootForceBesselTimeDensity s f t := by
    unfold rootForceTimeDensity rootForceBesselTimeDensity
    exact (Real.rpow_le_rpow (hH₀ t) (hslice t).2 (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans_eq
      (Real.mul_rpow hC (Real.rpow_nonneg (hB₀ t) _))
  have hT₀ (t : ℝ) : 0 ≤ rootForceTimeDensity s f t := Real.rpow_nonneg (hH₀ t) _
  have hBT₀ (t : ℝ) : 0 ≤ rootForceBesselTimeDensity s f t :=
    Real.rpow_nonneg (Real.rpow_nonneg (hB₀ t) _) _
  have hT : Integrable (rootForceTimeDensity s f) volume := by
    apply (hti.const_mul (C ^ (4 / 3 : ℝ))).mono' htm
    exact Eventually.of_forall fun t => (Real.norm_of_nonneg (hT₀ t)).trans_le (hpoint t)
  obtain ⟨hF, htime, hscale⟩ := rootForceMixedSize_scale hq s f (fun t => (hslice t).1) hT
  refine ⟨hF, htime, ?_⟩
  rw [hscale]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq.le _)
  have hbound := integral_mono hT (hti.const_mul (C ^ (4 / 3 : ℝ))) hpoint
  rw [integral_const_mul] at hbound
  unfold rootForceMixedSize rootForceBesselMixedSize
  refine (Real.rpow_le_rpow (integral_nonneg hT₀) hbound (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) (integral_nonneg hBT₀), ← Real.rpow_mul hC,
    show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one]

end NavierStokes
