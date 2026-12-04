import PeriodicAffineShellPressureKernel
import PeriodicAffineShellPressureStressModes
import PeriodicInfiniteSourcePairing

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

private def shellPressureOutputReindex :
    WaveVector × ((Fin 3 × Fin 3) × WaveVector) ≃ PeriodicSourceIndex where
  toFun p := ((p.2.2, p.2.1.2), (p.1 - p.2.2, p.2.1.1))
  invFun z := (z.1.1 + z.2.1, (z.2.2, z.1.2), z.1.1)
  left_inv := by
    rintro ⟨k, ⟨i, j⟩, m⟩
    simp only
    rw [show m + (k - m) = k by abel]
  right_inv := by
    rintro ⟨⟨m, j⟩, n, i⟩
    simp only
    rw [show m + n - m = n by abel]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem summable_norm_affineShellPressureKernel_terms
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (F : Space → ℂ) :
    Summable (fun z : PeriodicSourceIndex =>
      ‖velocityFourierCoeff u z.1.1 z.1.2 * velocityFourierCoeff u z.2.1 z.2.2 *
        affineShellPressureKernel scale e center F z‖) := by
  let c := velocityFourierCoeff u
  let H := affineShellPressureKernel scale e center F
  let B := scale⁻¹ • e.toContinuousLinearMap
  let L := ∫ y, ‖F y‖
  let M (p : WaveVector × Fin 3) := ‖c p.1‖
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  have hM : Summable M := by
    refine (summable_prod_of_nonneg (fun p => norm_nonneg (c p.1))).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [M, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hc.mul_left 3
  have hpair : Summable (fun z : PeriodicSourceIndex => M z.1 * M z.2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨fun p => hM.mul_left (M p), ?_⟩
    change Summable (fun p : WaveVector × Fin 3 => ∑' q : WaveVector × Fin 3, M p * M q)
    simpa only [hM.tsum_mul_left] using hM.mul_right (∑' p, M p)
  have hsample (k : WaveVector) : ‖affineScalarFourierTest B center F k‖ ≤ L := by
    unfold affineScalarFourierTest
    calc
      _ ≤ ∫ y, ‖F y * modeCharacter k (B y + center)‖ := norm_integral_le_integral_norm _
      _ = _ := by simp only [norm_mul, norm_modeCharacter, mul_one, L]
  have hH (z : PeriodicSourceIndex) : ‖H z‖ ≤ scale⁻¹ ^ 2 * L := by
    dsimp only [H, affineShellPressureKernel]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (scale⁻¹ ^ 2 * 1) * L := mul_le_mul
        (mul_le_mul_of_nonneg_left (norm_periodicPressureMultiplier_le_one _ _ _) (sq_nonneg _))
        (hsample _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_one]
  apply (hpair.mul_right (scale⁻¹ ^ 2 * L)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  change ‖c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z‖ ≤ _
  simp only [norm_mul]
  calc
    _ ≤ (‖c z.1.1‖ * ‖c z.2.1‖) * ‖H z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul (norm_le_pi_norm (c z.1.1) z.1.2)
        (norm_le_pi_norm (c z.2.1) z.2.2) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hH z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- A bounded real multiplier on the sum frequency preserves absolute
    summability over the two original velocity inputs. -/
theorem summable_norm_outputGated_affineShellPressureKernel_terms
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (F : Space → ℂ)
    (v : WaveVector → ℝ) (hv : ∀ k, v k ∈ Icc (0 : ℝ) 1) :
    Summable (fun z : PeriodicSourceIndex =>
      ‖velocityFourierCoeff u z.1.1 z.1.2 * velocityFourierCoeff u z.2.1 z.2.2 *
        ((v (z.1.1 + z.2.1) : ℂ) * affineShellPressureKernel scale e center F z)‖) := by
  apply (summable_norm_affineShellPressureKernel_terms hu scale e center F).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro z
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv (z.1.1 + z.2.1)).1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hv (z.1.1 + z.2.1)).2) (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Grouping both input modes by their sum gives the pressure multiplier
    on the physical velocity stress, with the output gate on that sum. -/
theorem tsum_outputGated_affineShellPressureKernel_terms_eq_stressModes
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (F : Space → ℂ)
    (v : WaveVector → ℝ) (hv : ∀ k, v k ∈ Icc (0 : ℝ) 1) :
    (∑' z : PeriodicSourceIndex,
      velocityFourierCoeff u z.1.1 z.1.2 * velocityFourierCoeff u z.2.1 z.2.2 *
        ((v (z.1.1 + z.2.1) : ℂ) * affineShellPressureKernel scale e center F z)) =
      ∑' k : WaveVector, ((scale⁻¹ ^ 2 : ℝ) : ℂ) *
        periodicStressPressureMode (periodicVelocityStressCoeff u) k *
        ((v k : ℂ) * affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k) := by
  let c := velocityFourierCoeff u
  let H (z : PeriodicSourceIndex) := (v (z.1.1 + z.2.1) : ℂ) * affineShellPressureKernel scale e center F z
  let f (z : PeriodicSourceIndex) := c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z
  let Z (k : WaveVector) := (v k : ℂ) * affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k
  let σ : ℂ := ((scale⁻¹ ^ 2 : ℝ) : ℂ)
  have hf : Summable f := (summable_norm_outputGated_affineShellPressureKernel_terms hu scale e center F v hv).of_norm
  have hr : Summable (f ∘ shellPressureOutputReindex) :=
    (shellPressureOutputReindex.summable_iff (f := f)).mpr hf
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  change (∑' z, f z) = ∑' k, σ * periodicStressPressureMode (periodicVelocityStressCoeff u) k * Z k
  rw [← shellPressureOutputReindex.tsum_eq f]
  change (∑' p, (f ∘ shellPressureOutputReindex) p) = _
  rw [hr.tsum_prod]
  apply tsum_congr
  intro k
  have hk (i j : Fin 3) :
      (∑' m : WaveVector, (f ∘ shellPressureOutputReindex) (k, (i, j), m)) =
      σ * (periodicPressureMultiplier k i j * periodicVelocityStressCoeff u i j k) * Z k := by
    have hj : Summable (fun m => ‖c m j‖) :=
      hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_le_pi_norm (c m) j)
    have hi : Summable (fun m => ‖c m i‖) :=
      hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_le_pi_norm (c m) i)
    have hsum := (summable_norm_scalarConvolution_terms hj hi k).of_norm
    have hstress : periodicVelocityStressCoeff u i j k = scalarConvolution (fun l => c l j) (fun l => c l i) k := by
      have h := periodicFourierCoeff_stress_of_real_synthesis hc (velocityFourierCoeff_hermitian hu) i j k
      simpa only [c, velocityFourierSeries_initial hu, complexifyVelocity_apply, Complex.ofReal_re,
        periodicVelocityStressCoeff] using h
    rw [hstress, scalarConvolution]
    calc
      _ = ∑' m : WaveVector, (c m j * c (k - m) i) * (σ * periodicPressureMultiplier k i j * Z k) := by
        apply tsum_congr
        intro m
        change (c m j * c (k - m) i) * H ((m, j), (k - m, i)) = _
        simp only [H, affineShellPressureKernel, show m + (k - m) = k by abel, Z, σ]
        ring
      _ = _ := by rw [hsum.tsum_mul_right]; ring
  rw [(hr.prod_factor k).tsum_prod, tsum_fintype]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [hk, ← Finset.sum_mul, ← Finset.mul_sum]
  have hmode : (∑ i : Fin 3, ∑ j : Fin 3,
      periodicPressureMultiplier k i j * periodicVelocityStressCoeff u i j k) =
      periodicStressPressureMode (periodicVelocityStressCoeff u) k := by
    unfold periodicStressPressureMode periodicPressureMultiplier
    rw [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hmode]

/-- Group the full pressure source by its output frequencies. -/
theorem tsum_affineShellPressureKernel_terms_eq_stressModes
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (F : Space → ℂ) :
    (∑' z : PeriodicSourceIndex,
      velocityFourierCoeff u z.1.1 z.1.2 * velocityFourierCoeff u z.2.1 z.2.2 *
        affineShellPressureKernel scale e center F z) =
      ∑' k : WaveVector, ((scale⁻¹ ^ 2 : ℝ) : ℂ) *
        periodicStressPressureMode (periodicVelocityStressCoeff u) k *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k := by
  simpa only [Complex.ofReal_one, one_mul] using
    tsum_outputGated_affineShellPressureKernel_terms_eq_stressModes hu scale e center F (fun _ => 1)
      (fun _ => ⟨zero_le_one, le_rfl⟩)

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev shellChart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The actual pressure-shell pairing is an `L²` test of the physical
    normalized source at a regular mean-zero slice. -/
theorem SolvesOn.affineCutoffShellPressure_work_eq_normalizedSource
    {T ν origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (ht : physicalTime scale origin t ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (D : C³ ≃L[ℂ] C³) (z : Packet) (Ψ : V → C³) (hΨc : Continuous Ψ)
    (hΨ : Ψ =ᵐ[vol] ((affinePhysicalLeray D).adjoint z : V → C³))
    (hmean : velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let P := affinePressure clock center B p
    let g (x : Space) : Space := fun i => fderiv ℝ (χ ∘ shellChart.symm) x (basis i)
    let profile (x : Space) : ℂ := (dotVelocity (complexPacketRealVelocity (Ψ (shellChart.symm x))) (g x) : ℝ)
    let H := affineShellPressureKernel scale (F t) (center t) profile
    ∀ hk : Summable (periodicSourceKernelWeight H),
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) ((σ * P (shellChart y, t)) • g (shellChart y))) =
        (⟪periodicSourceTest zero_lt_one H hk, normalizedFourierSourceAt hu zero_lt_one 0 (clock t)⟫_ℂ).re := by
  intro clock B σ P g profile H hk
  have hW := hu.smoothPeriodicSolenoidal_slice ht
  have hsum := (summable_norm_affineShellPressureKernel_terms hW scale (F t) (center t) profile).of_norm
  rw [hu.inner_periodicSourceTest_eq_tsum ht hmean H hk hsum,
    tsum_affineShellPressureKernel_terms_eq_stressModes hW]
  rw [hu.affineCutoffShellPressure_work_eq_stressModes hν scale F center ht χ hχ hc D z Ψ hΨc hΨ]
  have hframe : (B t).toContinuousLinearMap = (scale : ℝ)⁻¹ • (F t).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    exact parabolicFrame_apply (fun _ => scale) F t y
  have hprofile : (fun x : Space =>
      (σ * dotVelocity (complexPacketRealVelocity (Ψ (shellChart.symm x))) (g x) : ℝ) : Space → ℂ) =
      fun x => (σ : ℂ) * profile x := by
    funext x
    exact Complex.ofReal_mul _ _
  rw [hframe]
  apply congrArg Complex.re
  apply tsum_congr
  intro k
  rw [hprofile]
  have hsample (A : Space →L[ℝ] Space) :
      affineScalarFourierTest A (center t) (fun x => (σ : ℂ) * profile x) k =
        (σ : ℂ) * affineScalarFourierTest A (center t) profile k := by
    unfold affineScalarFourierTest
    calc
      _ = ∫ y, (σ : ℂ) * (profile y * modeCharacter k (A y + center t)) :=
        integral_congr_ae (Eventually.of_forall fun _ => mul_assoc _ _ _)
      _ = _ := integral_const_mul _ _
  rw [hsample, ← mul_assoc, mul_comm _ (σ : ℂ)]

end NavierStokes
