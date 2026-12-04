import RootPeriodicAffineCutoffGuardL2
import RootFourierMaskTransport
import AnnularCutoffTail

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
local notation "axis" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem periodicAffineEuclideanLinearPart_div
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (e : Space ≃L[ℝ] Space) :
    periodicAffineEuclideanLinearPart (a / R) e = R • periodicAffineEuclideanLinearPart a e := by
  apply ContinuousLinearMap.ext
  intro x
  change chart.symm ((a / R)⁻¹ • e (chart x)) = R • chart.symm (a⁻¹ • e (chart x))
  rw [map_smul, map_smul, smul_smul]
  congr 1
  field_simp

private theorem adjoint_periodicAffineEuclideanLinearPart_div
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (e : Space ≃L[ℝ] Space) (ξ : V) :
    (periodicAffineEuclideanLinearPart (a / R) e).adjoint ξ =
      R • (periodicAffineEuclideanLinearPart a e).adjoint ξ := by
  rw [periodicAffineEuclideanLinearPart_div ha hR]
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]

private theorem isCompact_preimage_inv_smul {R : ℝ} (hR : 0 < R) {K : Set V} (hK : IsCompact K) :
    IsCompact ((fun x : V => R⁻¹ • x) ⁻¹' K) := by
  have hEq : (fun x : V => R⁻¹ • x) ⁻¹' K = (fun x : V => R • x) '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨R⁻¹ • x, hx, by
        change R • (R⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, smul_smul, inv_mul_cancel₀ hR.ne', one_smul] using hy
  rw [hEq]
  exact hK.image (continuous_const.smul continuous_id)

private theorem volume_real_preimage_inv_smul
    {R : ℝ} (hR : 0 < R) {K : Set V} (hK : IsCompact K) :
    ((volume : Measure V) ((fun x : V => R⁻¹ • x) ⁻¹' K)).toReal =
      R ^ 3 * ((volume : Measure V) K).toReal := by
  let K' : Set V := (fun x : V => R⁻¹ • x) ⁻¹' K
  have hK' := isCompact_preimage_inv_smul hR hK
  let I := K.indicator (fun _ : V => (1 : ℝ))
  calc
    _ = ∫ x in K', (1 : ℝ) := by simp [K', Measure.real]
    _ = ∫ x, I (R⁻¹ • x) := by
      rw [← integral_indicator hK'.measurableSet]
      apply integral_congr_ae
      exact .of_forall fun x => by by_cases hx : R⁻¹ • x ∈ K <;> simp [I, hx]
    _ = _ := by
      rw [(volume : Measure V).integral_comp_smul_of_nonneg I R⁻¹ (hR := inv_nonneg.mpr hR.le)]
      rw [show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace]]
      simp [I, integral_indicator hK.measurableSet, Measure.real, inv_pow]

set_option maxHeartbeats 7800000 in
/-- Expanding the physical root cutoff by `R` gives the same spectral
    leakage estimate in coordinates at scale `a / R`. The estimate
    includes the physical root amplitude `a⁻¹` and retains the exact
    fixed root multiplier. -/
theorem norm_sq_rootFourierBand_expandingCutoff_affine_annularExterior_le_of_guard
    {a R d : ℝ} (ha : 0 < a) (hR : 0 < R) (hd : 0 < d) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space) (χ : 𝓢(V, ℂ))
    (hχc : HasCompactSupport (χ : V → ℂ))
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (a / R) center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    (O : Finset WaveVector) (hsym : ∀ k, -k ∈ O ↔ k ∈ O) (i : Fin 3) (N : ℕ)
    {K : Set V} (hK : IsCompact K) (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hSupport : ∀ ξ ∉ K, p ξ = 0) (f : Signal) :
    let L := periodicAffineEuclideanLinearPart a e
    (∀ ξ ∈ K, ∀ k ∉ O, d ≤ ‖ξ - L.adjoint (euclideanWaveVector k)‖) →
    let wO := periodicTerminalAnnularVelocity O w
    (f : V → ℂ) =ᵐ[volume] (fun y : V => ((a⁻¹ : ℝ) : ℂ) *
      (dilatedSpatialCutoff χ R hR.ne' y * ((w (center + chart (L y)) i : ℂ) -
        (wO (center + chart (L y)) i : ℂ)))) →
    let C := ((2 * Real.pi) * (R * d / 3)) ^ N
    ‖rootFourierBand p hp hb f‖ ^ 2 ≤
      ((volume : Measure V) K).toReal *
        (cellEnergy corner w * ((a * R ^ 3 * ∑ j : Fin 3,
          ∫ y : V, ‖((LineDeriv.lineDerivOp (axis j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ) y‖ ^ 2) / C ^ 2)) := by
  intro L hGap wO hRep C
  let L' := periodicAffineEuclideanLinearPart (a / R) e
  let K' : Set V := (fun x : V => R⁻¹ • x) ⁻¹' K
  let p' := rootDilationFrequencySymbol R p
  have hp' : Measurable p' := hp.comp (continuous_const.smul continuous_id).measurable
  have hb' (ξ : V) : |p' ξ| ≤ 1 := hb (R⁻¹ • ξ)
  have hSupport' (ξ : V) (hξ : ξ ∉ K') : p' ξ = 0 := hSupport _ hξ
  have hK' : IsCompact K' := isCompact_preimage_inv_smul hR hK
  have hGap' (ξ : V) (hξ : ξ ∈ K') (k : WaveVector) (hk : k ∉ O) :
      R * d ≤ ‖ξ - L'.adjoint (euclideanWaveVector k)‖ := by
    change R⁻¹ • ξ ∈ K at hξ
    have hL : L'.adjoint (euclideanWaveVector k) = R • L.adjoint (euclideanWaveVector k) :=
      adjoint_periodicAffineEuclideanLinearPart_div ha hR e _
    have hξEq : R • (R⁻¹ • ξ) = ξ := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    calc
      _ ≤ R * ‖R⁻¹ • ξ - L.adjoint (euclideanWaveVector k)‖ :=
        mul_le_mul_of_nonneg_left (hGap _ hξ _ hk) hR.le
      _ = ‖R • (R⁻¹ • ξ - L.adjoint (euclideanWaveVector k))‖ := by
        rw [norm_smul, Real.norm_of_nonneg hR.le]
      _ = _ := by rw [smul_sub, hξEq, hL]
  let S := Real.sqrt (R ^ 3)
  have hS : 0 < S := Real.sqrt_pos.2 (pow_pos hR _)
  let g : Signal := ((a / S : ℝ) : ℂ) • rootScalarDilationL2 R hR f
  have hg : (g : V → ℂ) =ᵐ[volume] (fun y : V => χ y * ((w (center + chart (L' y)) i : ℂ) -
      (wO (center + chart (L' y)) i : ℂ))) := by
    filter_upwards [Lp.coeFn_smul ((a / S : ℝ) : ℂ) (rootScalarDilationL2 R hR f),
      coeFn_rootScalarDilationL2 R hR f,
      hRep.comp_tendsto (quasiMeasurePreserving_rootScalarDilation R hR).tendsto_ae] with y h₁ h₂ h₃
    change g y = _ at h₁
    change rootScalarDilationL2 R hR f y = (S : ℂ) • f (R • y) at h₂
    simp only [Function.comp_apply] at h₃
    have hLinear : L (R • y) = L' y := by
      change periodicAffineEuclideanLinearPart a e (R • y) = periodicAffineEuclideanLinearPart (a / R) e y
      rw [periodicAffineEuclideanLinearPart_div ha hR, map_smul, ContinuousLinearMap.smul_apply]
    have hDilation : R⁻¹ • (R • y) = y := by rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [h₁, Pi.smul_apply, h₂, h₃, dilatedSpatialCutoff_apply, hDilation, hLinear]
    have hScal : ((a / S : ℝ) : ℂ) * (S : ℂ) * ((a⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hS.ne', mul_inv_cancel₀ ha.ne',
        Complex.ofReal_one]
    simp only [smul_eq_mul, ← mul_assoc, hScal, one_mul]
  have hCov : rootFourierBand p' hp' hb' (rootScalarDilationL2 R hR f) =
      rootScalarDilationL2 R hR (rootFourierBand p hp hb f) :=
    rootFourierBand_rootScalarDilation R hR p hp hb f
  have hNorm : ‖rootFourierBand p' hp' hb' g‖ ^ 2 =
      (a ^ 2 / R ^ 3) * ‖rootFourierBand p hp hb f‖ ^ 2 := by
    change ‖rootFourierBand p' hp' hb' (((a / S : ℝ) : ℂ) • rootScalarDilationL2 R hR f)‖ ^ 2 = _
    rw [map_smul, hCov, norm_smul, LinearIsometry.norm_map, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ha.le hS.le), mul_pow, div_pow]
    rw [show S ^ 2 = R ^ 3 from Real.sq_sqrt (pow_nonneg hR.le _)]
  have hBound := norm_sq_rootFourierBand_cutoff_affine_annularExterior_le_of_guard
    (div_pos ha hR) (mul_pos hR hd) e hdet center corner χ hχc hCell hw O hsym i N
      hK' p' hp' hb' hSupport' g hGap' hg
  rw [hNorm, show ((volume : Measure V) K').toReal = R ^ 3 * ((volume : Measure V) K).toReal from
    volume_real_preimage_inv_smul hR hK] at hBound
  have hFactor : 0 < a ^ 2 / R ^ 3 := div_pos (sq_pos_of_pos ha) (pow_pos hR 3)
  apply (le_of_mul_le_mul_left · hFactor)
  refine hBound.trans_eq ?_
  let X := ((volume : Measure V) K).toReal
  let Y := cellEnergy corner w
  let D := ∑ j : Fin 3, ∫ y : V, ‖((LineDeriv.lineDerivOp (axis j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ) y‖ ^ 2
  change R ^ 3 * X * (Y * (((a / R) ^ 3 * D) / C ^ 2)) =
    (a ^ 2 / R ^ 3) * (X * (Y * ((a * R ^ 3 * D) / C ^ 2)))
  have hScale : R ^ 3 * (a / R) ^ 3 = a ^ 3 := by field_simp [hR.ne']
  have hScale' : (a ^ 2 / R ^ 3) * (a * R ^ 3) = a ^ 3 := by field_simp [hR.ne']
  calc
    _ = (R ^ 3 * (a / R) ^ 3) * (X * (Y * (D / C ^ 2))) := by ring
    _ = ((a ^ 2 / R ^ 3) * (a * R ^ 3)) * (X * (Y * (D / C ^ 2))) := by rw [hScale, hScale']
    _ = _ := by ring

#print axioms norm_sq_rootFourierBand_cutoff_affine_annularExterior_le_of_guard
#print axioms norm_sq_rootFourierBand_expandingCutoff_affine_annularExterior_le_of_guard

end NavierStokes
