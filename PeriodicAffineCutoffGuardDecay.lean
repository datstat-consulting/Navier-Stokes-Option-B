import PeriodicAffineCutoffBandLeakage
import PeriodicAffineFourierSampling
import RecurrentFourierFrontier

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The linear part of the physical affine chart in Euclidean coordinates. -/
noncomputable def periodicAffineEuclideanLinearPart (a : ℝ) (e : Space ≃L[ℝ] Space) : V →L[ℝ] V :=
  chart.symm.toContinuousLinearMap.comp
    ((a⁻¹ • e.toContinuousLinearMap).comp chart.toContinuousLinearMap)

set_option maxHeartbeats 2500000 in
/-- Modulation of the cutoff by the output frequency preserves its
    one-cell sample bound, including the exact affine volume factor. -/
theorem sum_sq_fourier_affine_cutoff_samples_le
    {a : ℝ} (ha : 0 < a) (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) (χ : 𝓢(V, ℂ))
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition a center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (ξ : V) (K : Finset WaveVector) :
    let L := periodicAffineEuclideanLinearPart a e
    (∑ k ∈ K, ‖(𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k))‖ ^ 2) ≤
      a ^ 3 * ∫ y : V, ‖χ y‖ ^ 2 := by
  intro L
  let F (x : Space) := 𝐞 (-⟪chart.symm x, ξ⟫_ℝ) • χ (chart.symm x)
  have hF : Continuous F :=
    (Real.continuous_fourierChar.comp (chart.symm.continuous.inner continuous_const).neg).smul
      (χ.continuous.comp chart.symm.continuous)
  have hSupport : tsupport F ⊆ tsupport (fun y : Space => χ (chart.symm y)) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hxχ
    exact hx (by simp only [F, image_eq_zero_of_notMem_tsupport hxχ, smul_zero])
  have hν : MeasurePreserving (chart : V → Space) volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hSample (k : WaveVector) :
      affineScalarFourierTest (a⁻¹ • e.toContinuousLinearMap) center F k =
        modeCharacter k center * (𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k)) := by
    unfold affineScalarFourierTest
    rw [← hν.integral_comp chart.toHomeomorph.measurableEmbedding]
    refine (integral_congr_ae (.of_forall fun y : V => ?_)).trans
      (integral_cutoff_affine_mode χ L center k ξ)
    have hLinear : chart (L y) = (a⁻¹ • e.toContinuousLinearMap) (chart y) := by
      change chart (chart.symm ((a⁻¹ • e.toContinuousLinearMap) (chart y))) = _
      exact chart.apply_symm_apply _
    change F (chart y) * modeCharacter k ((a⁻¹ • e.toContinuousLinearMap) (chart y) + center) =
      (↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) * (χ y * modeCharacter k (center + chart (L y)))
    rw [hLinear, add_comm center]
    simp only [F, chart.symm_apply_apply, Circle.smul_def, smul_eq_mul, mul_assoc]
  have hNorm : (∫ y : Space, ‖F y‖ ^ 2) = ∫ y : V, ‖χ y‖ ^ 2 := by
    rw [← hν.integral_comp chart.toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (.of_forall fun y => by
      change ‖F (chart y)‖ ^ 2 = ‖χ y‖ ^ 2
      simp only [F, chart.symm_apply_apply, Circle.norm_smul])
  have h := sum_sq_affineScalarFourierTest_le ha e hdet center corner hF (hSupport.trans hCell) K
  simpa only [hSample, norm_mul, norm_modeCharacter, one_mul, hNorm] using h

private theorem norm_fourier_iterate_lineDeriv (χ : 𝓢(V, ℂ)) (b ξ : V) (N : ℕ) :
    ‖(𝓕 (((LineDeriv.lineDerivOp b : 𝓢(V, ℂ) → 𝓢(V, ℂ)))^[N] χ) : 𝓢(V, ℂ)) ξ‖ =
      ((2 * Real.pi) * |⟪ξ, b⟫_ℝ|) ^ N * ‖(𝓕 χ : 𝓢(V, ℂ)) ξ‖ := by
  have hWeight : Function.HasTemperateGrowth (fun x : V => ⟪x, b⟫_ℝ) := by
    have he : (fun x : V => ⟪x, b⟫_ℝ) = (innerSL ℝ b : V →L[ℝ] ℝ) :=
      funext fun x => (real_inner_comm x b).symm
    rw [he]
    exact (innerSL ℝ b).hasTemperateGrowth
  have hC : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.fourier_lineDerivOp_eq]
    simp only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hWeight, norm_smul,
      Real.norm_eq_abs, hC]
    rw [ih, pow_succ]
    ring

private theorem tsupport_iterate_lineDeriv_subset (χ : 𝓢(V, ℂ)) (b : V) (N : ℕ) :
    tsupport ((((LineDeriv.lineDerivOp b : 𝓢(V, ℂ) → 𝓢(V, ℂ)))^[N] χ) : V → ℂ) ⊆ tsupport (χ : V → ℂ) := by
  induction N with
  | zero => exact Subset.rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans ih

local notation "axis" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem exists_axis_inner_ge_third (z : V) :
    ∃ i : Fin 3, ‖z‖ / 3 ≤ |⟪z, axis i⟫_ℝ| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |z i|) Finset.univ_nonempty
  have hsq : ‖z‖ ^ 2 ≤ 3 * |z i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ j : Fin 3, |z i| ^ 2 := by
        exact Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (abs_nonneg _) (hi j hj) 2
      _ = _ := by simp
  have hAbs : ‖z‖ ≤ 3 * |z i| := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [hsq, sq_nonneg |z i|]
  have hInner : ⟪z, axis i⟫_ℝ = z i := by
    rw [real_inner_comm]
    exact EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin 3) z i
  exact ⟨i, by rw [hInner]; linarith only [hAbs]⟩

set_option maxHeartbeats 5100000 in
/-- A guard gap from the retained root frequency gives arbitrary
    inverse powers in the squared sample sum of the discarded modes.
    One-cell sampling keeps the volume factor independent of the
    cardinality of the discarded modes. -/
theorem sum_sq_fourier_affine_cutoff_samples_le_of_guard
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space) (χ : 𝓢(V, ℂ))
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition a center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (N : ℕ) (ξ : V) (K : Finset WaveVector) :
    let L := periodicAffineEuclideanLinearPart a e
    (∀ k ∈ K, d ≤ ‖ξ - L.adjoint (euclideanWaveVector k)‖) →
    let C := ((2 * Real.pi) * (d / 3)) ^ N
    (∑ k ∈ K, ‖(𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k))‖ ^ 2) ≤
      (a ^ 3 * ∑ i : Fin 3, ∫ y : V,
        ‖((LineDeriv.lineDerivOp (axis i) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ) y‖ ^ 2) / C ^ 2 := by
  intro L hGap C
  let η (k : WaveVector) := ξ - L.adjoint (euclideanWaveVector k)
  let D (i : Fin 3) := ((LineDeriv.lineDerivOp (axis i) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ)
  let b (i : Fin 3) (k : WaveVector) := ‖(𝓕 (D i) : 𝓢(V, ℂ)) (η k)‖ ^ 2
  have hC : 0 < C := pow_pos (mul_pos (by positivity) (by positivity)) _
  have hPoint (k : WaveVector) (hk : k ∈ K) : ‖(𝓕 χ : 𝓢(V, ℂ)) (η k)‖ ^ 2 ≤
      (∑ i : Fin 3, b i k) / C ^ 2 := by
    obtain ⟨i, hi⟩ := exists_axis_inner_ge_third (η k)
    have hz : d / 3 ≤ |⟪η k, axis i⟫_ℝ| := (div_le_div_of_nonneg_right (hGap k hk) (by norm_num)).trans hi
    have hp : C * ‖(𝓕 χ : 𝓢(V, ℂ)) (η k)‖ ≤ ‖(𝓕 (D i) : 𝓢(V, ℂ)) (η k)‖ := by
      rw [show D i = _ from rfl, norm_fourier_iterate_lineDeriv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hz (by positivity)) _) (norm_nonneg _)
    apply (le_div_iff₀ (sq_pos_of_pos hC)).2
    calc
      _ = (C * ‖(𝓕 χ : 𝓢(V, ℂ)) (η k)‖) ^ 2 := by ring
      _ ≤ b i k := pow_le_pow_left₀ (by positivity) hp 2
      _ ≤ _ := Finset.single_le_sum (f := fun j => b j k) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hDerivativeCell (i : Fin 3) :
      tsupport (fun y : Space => D i (chart.symm y)) ⊆ affinePosition a center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} := by
    have hsub := tsupport_iterate_lineDeriv_subset χ (axis i) N
    have hChart : tsupport (χ : V → ℂ) ⊆
        chart ⁻¹' tsupport (fun y : Space => χ (chart.symm y)) := by
      refine closure_minimal ?_ ((isClosed_tsupport _).preimage chart.continuous)
      intro x hx
      by_contra hx'
      exact hx (by simpa only [chart.symm_apply_apply] using image_eq_zero_of_notMem_tsupport hx')
    apply Subset.trans _ hCell
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    by_contra hy'
    have hn : chart.symm y ∉ tsupport (χ : V → ℂ) := fun h =>
      hy' (by simpa only [mem_preimage, chart.apply_symm_apply] using hChart h)
    exact hy (image_eq_zero_of_notMem_tsupport (fun h => hn (hsub h)))
  have hSample (i : Fin 3) : (∑ k ∈ K, b i k) ≤ a ^ 3 * ∫ y : V, ‖D i y‖ ^ 2 :=
    sum_sq_fourier_affine_cutoff_samples_le ha e hdet center corner (D i) (hDerivativeCell i) ξ K
  calc
    _ ≤ ∑ k ∈ K, (∑ i : Fin 3, b i k) / C ^ 2 := Finset.sum_le_sum hPoint
    _ = (∑ i : Fin 3, ∑ k ∈ K, b i k) / C ^ 2 := by
      rw [← Finset.sum_div]
      exact congrArg (· / C ^ 2) Finset.sum_comm
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg C)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hSample i

set_option maxHeartbeats 4100000 in
/-- Leakage into a root frequency after applying the same compact cutoff
    to the original and preprojected physical velocities. The torus
    gradient does not enter the bound. The energy is that of the original
    velocity on one full physical period cell. -/
theorem norm_fourier_cutoff_affine_annularExterior_le_of_guard
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space) (χ : 𝓢(V, ℂ))
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition a center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    (O : Finset WaveVector) (hsym : ∀ k, -k ∈ O ↔ k ∈ O) (i : Fin 3) (N : ℕ) (ξ : V) :
    let L := periodicAffineEuclideanLinearPart a e
    (∀ k ∉ O, d ≤ ‖ξ - L.adjoint (euclideanWaveVector k)‖) →
    let wO := periodicTerminalAnnularVelocity O w
    let C := ((2 * Real.pi) * (d / 3)) ^ N
    ‖𝓕 (fun y : V => χ y * ((w (center + chart (L y)) i : ℂ) -
      (wO (center + chart (L y)) i : ℂ))) ξ‖ ≤
      Real.sqrt (cellEnergy corner w) *
        Real.sqrt ((a ^ 3 * ∑ j : Fin 3,
          ∫ y : V, ‖((LineDeriv.lineDerivOp (axis j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ) y‖ ^ 2) / C ^ 2) := by
  classical
  intro L hGap wO C
  let A (k : WaveVector) := ‖velocityFourierCoeff w k i‖
  let B (k : WaveVector) := if k ∈ O then 0 else
    ‖(𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k))‖
  let M := (a ^ 3 * ∑ j : Fin 3,
    ∫ y : V, ‖((LineDeriv.lineDerivOp (axis j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ) y‖ ^ 2) / C ^ 2
  have hEnergy := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 corner
  have hA (k : WaveVector) : A k ^ 2 ≤ velocityModeEnergy w k :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖velocityFourierCoeff w k j‖) (Finset.mem_univ i)
  have hASum : Summable (fun k => A k ^ 2) :=
    hEnergy.summable.of_nonneg_of_le (fun _ => sq_nonneg _) hA
  have hBfinite (S : Finset WaveVector) : (∑ k ∈ S, B k ^ 2) ≤ M := by
    calc
      _ = ∑ k ∈ S.filter (fun k => k ∉ O),
          ‖(𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k))‖ ^ 2 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ O <;> simp [B, hk]
      _ ≤ M := sum_sq_fourier_affine_cutoff_samples_le_of_guard ha hd e hdet center corner χ hCell N ξ _
        (fun k hk => hGap k (Finset.mem_filter.mp hk).2)
  have hBSum : Summable (fun k => B k ^ 2) := summable_of_sum_le (fun _ => sq_nonneg _) hBfinite
  have hB (k : WaveVector) : 0 ≤ B k := by by_cases hk : k ∈ O <;> simp [B, hk]
  have hAB : Summable (fun k => A k * B k) :=
    (hASum.add hBSum).of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (hB k))
      (fun k => by nlinarith only [sq_nonneg (A k - B k), sq_nonneg (A k), sq_nonneg (B k)])
  let f (k : WaveVector) := (if k ∈ O then 0 else velocityFourierCoeff w k i) *
    modeCharacter k center * (𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k))
  have hf (k : WaveVector) : ‖f k‖ = A k * B k := by
    by_cases hk : k ∈ O <;> simp [f, A, B, hk, norm_modeCharacter]
  rw [fourier_cutoff_affine_annularExterior χ L center hw O hsym i ξ]
  change ‖∑' k, f k‖ ≤ Real.sqrt (cellEnergy corner w) * Real.sqrt M
  refine (norm_tsum_le_tsum_norm (hAB.congr (fun k => (hf k).symm))).trans ?_
  simp_rw [hf]
  apply hAB.tsum_le_of_sum_le
  intro S
  refine (Real.sum_mul_le_sqrt_mul_sqrt S A B).trans ?_
  have hAS (k : WaveVector) : 0 ≤ velocityModeEnergy w k := velocityModeEnergy_nonneg _ _
  have hSumA : (∑ k ∈ S, A k ^ 2) ≤ cellEnergy corner w :=
    (Finset.sum_le_sum fun k _ => hA k).trans
      ((hEnergy.summable.sum_le_tsum S (fun k _ => hAS k)).trans_eq hEnergy.tsum_eq)
  exact mul_le_mul (Real.sqrt_le_sqrt hSumA) (Real.sqrt_le_sqrt (hBfinite S))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end NavierStokes
