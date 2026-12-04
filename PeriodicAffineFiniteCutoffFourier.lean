import PeriodicAffineCutoffBandLeakage
import AffineFiniteCutoffBandDefect

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3100000 in
/-- A physical cutoff of the whole vector-valued finite periodic affine
    section has exactly the shifted cutoff Fourier transforms as its modes. -/
theorem ae_fourier_affine_finite_cutoff_modes
    (χ : 𝓢(V, ℂ)) (L : V →L[ℝ] V) (center : Space)
    (O : Finset WaveVector) (a : WaveVector → C³) (U : Packet)
    (hU : ∀ᵐ y ∂(volume : Measure V), U y =
      ∑ k ∈ O, (χ y * modeCharacter k (center + chart (L y))) • a k) :
    ∀ᵐ ξ ∂(volume : Measure V), (𝓕 U : Packet) ξ =
      ∑ k ∈ O, (𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k)) • (modeCharacter k center • a k) := by
  let m (k : WaveVector) (y : V) := χ y * modeCharacter k (center + chart (L y))
  let g (y : V) := ∑ k ∈ O, m k y • a k
  have hmC (k : WaveVector) : Continuous (m k) := χ.continuous.mul
    ((smooth_modeCharacter k).continuous.comp (continuous_const.add (chart.continuous.comp L.continuous)))
  have hmNorm (k : WaveVector) (y : V) : ‖m k y‖ = ‖χ y‖ := by simp [m, norm_modeCharacter]
  have hgi : Integrable g := by
    refine integrable_finset_sum O fun k _ => (χ.integrable.norm.mul_const ‖a k‖).mono' ?_ ?_
    · exact ((hmC k).smul continuous_const).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by rw [norm_smul, hmNorm]
  have hFourier (ξ : V) : (𝓕 g) ξ =
      ∑ k ∈ O, (𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k)) • (modeCharacter k center • a k) := by
    let b (k : WaveVector) (y : V) : ℂ := (↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) * m k y
    have hbNorm (k : WaveVector) (y : V) : ‖b k y‖ = ‖χ y‖ := by
      simp only [b, norm_mul, Circle.norm_coe, one_mul, hmNorm]
    have hbC (k : WaveVector) : Continuous (b k) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        ((continuous_id.inner continuous_const).neg))).mul (hmC k)
    have hbi (k : WaveVector) : Integrable (b k) :=
      χ.integrable.norm.mono' (hbC k).aestronglyMeasurable (Eventually.of_forall fun y => (hbNorm k y).le)
    have hbVec (k : WaveVector) : Integrable (fun y => b k y • a k) := by
      refine (χ.integrable.norm.mul_const ‖a k‖).mono' ((hbC k).smul continuous_const).aestronglyMeasurable ?_
      exact Eventually.of_forall fun y => by rw [norm_smul, hbNorm]
    rw [Real.fourier_eq]
    calc
      _ = ∫ y, ∑ k ∈ O, b k y • a k := integral_congr_ae (Eventually.of_forall fun y => by
        simp only [g, b, Finset.smul_sum, smul_smul, Circle.smul_def])
      _ = ∑ k ∈ O, ∫ y, b k y • a k := integral_finset_sum O fun k _ => hbVec k
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        let B : ℂ →L[ℂ] C³ := (ContinuousLinearMap.id ℂ ℂ).smulRight (a k)
        change (∫ y, B (b k y)) = _
        have hbF : (∫ y, b k y) = modeCharacter k center *
            (𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k)) := integral_cutoff_affine_mode χ L center k ξ
        calc
          _ = B (∫ y, b k y) := B.integral_comp_comm (hbi k)
          _ = _ := by
            rw [hbF]
            simp only [B, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul]
            rw [mul_comm]
  have hUFourier (ξ : V) : (𝓕 (U : V → C³)) ξ = (𝓕 g) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards [hU] with y hy
    exact congrArg (fun z : C³ => 𝐞 (-⟪y, ξ⟫_ℝ) • z) hy
  have hUg : (U : V → C³) =ᶠ[ae (volume : Measure V)] g := hU
  filter_upwards [ae_fourierLp_eq_integral_of_integrable U (hgi.congr hUg.symm)] with ξ hξ
  exact hξ.trans ((hUFourier ξ).trans (hFourier ξ))

#print axioms ae_fourier_affine_finite_cutoff_modes

end NavierStokes
