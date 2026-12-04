import PeriodicAffineCutoffGuardDecay
import RootChannelEnergy

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
local notation "axis" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 4800000 in
/-- Apply the fixed root band to the actual cut-off exterior component.
    Integrating the physical leakage bound only costs the finite volume
    of the root band's support. -/
theorem norm_sq_rootFourierBand_cutoff_affine_annularExterior_le_of_guard
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space) (χ : 𝓢(V, ℂ))
    (hχc : HasCompactSupport (χ : V → ℂ))
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition a center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    (O : Finset WaveVector) (hsym : ∀ k, -k ∈ O ↔ k ∈ O) (i : Fin 3) (N : ℕ)
    {K : Set V} (hK : IsCompact K) (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hSupport : ∀ ξ ∉ K, p ξ = 0) (f : Signal) :
    let L := periodicAffineEuclideanLinearPart a e
    (∀ ξ ∈ K, ∀ k ∉ O, d ≤ ‖ξ - L.adjoint (euclideanWaveVector k)‖) →
    let wO := periodicTerminalAnnularVelocity O w
    (f : V → ℂ) =ᵐ[volume] (fun y : V => χ y * ((w (center + chart (L y)) i : ℂ) -
      (wO (center + chart (L y)) i : ℂ))) →
    let C := ((2 * Real.pi) * (d / 3)) ^ N
    ‖rootFourierBand p hp hb f‖ ^ 2 ≤
      ((volume : Measure V) K).toReal *
        (cellEnergy corner w * ((a ^ 3 * ∑ j : Fin 3,
          ∫ y : V, ‖((LineDeriv.lineDerivOp (axis j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ) y‖ ^ 2) / C ^ 2)) := by
  intro L hGap wO hRep C
  let g (y : V) := χ y * ((w (center + chart (L y)) i : ℂ) - (wO (center + chart (L y)) i : ℂ))
  let D := (a ^ 3 * ∑ j : Fin 3,
    ∫ y : V, ‖((LineDeriv.lineDerivOp (axis j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ) y‖ ^ 2) / C ^ 2
  let E := cellEnergy corner w * D
  let F : Signal := 𝓕 (rootFourierBand p hp hb f)
  have hD : 0 ≤ D := by
    apply div_nonneg (mul_nonneg (pow_nonneg ha.le _) _) (sq_nonneg C)
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hEnergy : 0 ≤ cellEnergy corner w := by
    rw [← (velocityModeEnergy_hasSum hw.1.continuous hw.2.1 corner).tsum_eq]
    exact tsum_nonneg fun k => velocityModeEnergy_nonneg w k
  have hgi : Integrable g := by
    have hPosition : Continuous (fun y : V => center + chart (L y)) :=
      continuous_const.add (chart.continuous.comp L.continuous)
    have hRead {v : Space → Space} (hv : Continuous v) :
        Continuous (fun y : V => (v (center + chart (L y)) i : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply i).comp (hv.comp hPosition))
    have hgc : Continuous g := χ.continuous.mul ((hRead hw.1.continuous).sub
      (hRead (smooth_periodicTerminalAnnularVelocity O w).continuous))
    apply hgc.integrable_of_hasCompactSupport
    apply hχc.mono'
    intro y hy
    by_contra hn
    exact hy (by simp only [g, image_eq_zero_of_notMem_tsupport hn, zero_mul])
  have hFRep : (F : V → ℂ) =ᵐ[volume] fun ξ => (p ξ : ℂ) * (𝓕 g) ξ := by
    have hFourier (ξ : V) : (𝓕 (f : V → ℂ)) ξ = (𝓕 g) ξ := by
      rw [Real.fourier_eq, Real.fourier_eq]
      apply integral_congr_ae
      filter_upwards [hRep] with y hy
      exact congrArg (fun z : ℂ => 𝐞 (-⟪y, ξ⟫_ℝ) • z) hy
    filter_upwards [ae_fourier_rootFourierBand hp hb f,
      ae_fourierLp_eq_integral_of_integrable f (hgi.congr hRep.symm)] with ξ hξ hξ'
    rw [show F ξ = (p ξ : ℂ) * (𝓕 f) ξ from hξ, hξ', hFourier]
  have hFint : Integrable (fun ξ : V => ‖F ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hFoutside : (∫ ξ : V, ‖F ξ‖ ^ 2) = ∫ ξ in K, ‖F ξ‖ ^ 2 := by
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards [hFRep] with ξ hξ
    by_cases h : ξ ∈ K
    · rw [indicator_of_mem h]
    · simp [h, hξ, hSupport ξ h]
  rw [← Lp.norm_fourier_eq (rootFourierBand p hp hb f), ← integral_sq_norm_lp_eq, hFoutside]
  letI : IsFiniteMeasure ((volume : Measure V).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  calc
    _ ≤ ∫ _ξ in K, E := by
      apply integral_mono_ae hFint.integrableOn (integrable_const E)
      filter_upwards [ae_restrict_of_ae hFRep, ae_restrict_mem hK.measurableSet] with ξ hξ hξK
      have hLeak : ‖(𝓕 g) ξ‖ ≤ Real.sqrt (cellEnergy corner w) * Real.sqrt D :=
        norm_fourier_cutoff_affine_annularExterior_le_of_guard ha hd e hdet center corner χ hCell
          hw O hsym i N ξ (hGap ξ hξK)
      have hNorm : ‖F ξ‖ ≤ Real.sqrt (cellEnergy corner w) * Real.sqrt D := by
        rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb ξ)).trans hLeak
      exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (by
        rw [mul_pow, Real.sq_sqrt hEnergy, Real.sq_sqrt hD])
    _ = _ := by simp [E, D, Measure.real, mul_comm]

end NavierStokes
