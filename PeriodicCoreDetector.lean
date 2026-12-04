import PeriodicAffineDetector
import PeriodicWeightedAnnular

/-!
# Localized core detector profiles

The affine annulus is expressed on a common finite physical frequency section.
On the section the pulled-back core test is the adjoint of the outer band,
anti-Wick operator, spatial cutoff, and inner band applied in reverse order.
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

private theorem norm_le_sqrt_squaredSpeed (x : Space) : ‖x‖ ≤ Real.sqrt (squaredSpeed x) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) (squaredSpeed_nonneg x)).mpr
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private theorem sqrt_squaredSpeed_le_three_norm (x : Space) : Real.sqrt (squaredSpeed x) ≤ 3 * ‖x‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    squaredSpeed x ≤ ∑ _i : Fin 3, ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
    _ ≤ _ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; nlinarith

/-- The normalized covector corresponding to a physical lattice index. -/
noncomputable def affineNormalizedCovector (scale : ℝ) (F : Space →L[ℝ] Space) (k : WaveVector) : Space :=
  (2 * Real.pi / scale) • spatialTranspose F (fun i => (k i : ℝ))

theorem norm_affineNormalizedCovector_le {scale M : ℝ} (hscale : 0 < scale)
    (F : Space →L[ℝ] Space) (hF : ‖spatialTranspose F‖ ≤ M) (k : WaveVector) :
    ‖affineNormalizedCovector scale F k‖ ≤ M * (frequencyMagnitude k / scale) := by
  let x : Space := fun i => (k i : ℝ)
  have hM : 0 ≤ M := (norm_nonneg _).trans hF
  have hα : 0 ≤ 2 * Real.pi / scale := by positivity
  have hx : ‖x‖ ≤ Real.sqrt (waveLengthSq k) := norm_le_sqrt_squaredSpeed x
  change ‖(2 * Real.pi / scale) • spatialTranspose F x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hα]
  calc
    _ ≤ (2 * Real.pi / scale) * (‖spatialTranspose F‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((spatialTranspose F).le_opNorm x) hα
    _ ≤ (2 * Real.pi / scale) * (M * Real.sqrt (waveLengthSq k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hF hx (norm_nonneg _) hM) hα
    _ = _ := by unfold frequencyMagnitude; ring

theorem affineNormalizedCovector_annulus_compare {scale M : ℝ} (hscale : 0 < scale) (hM : 0 < M)
    (F : Space ≃L[ℝ] Space) (hF : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ M)
    (hFInv : ‖spatialTranspose F.symm.toContinuousLinearMap‖ ≤ M) (k : WaveVector) :
    (frequencyMagnitude k / scale) / (3 * M) ≤
      Real.sqrt (squaredSpeed (affineNormalizedCovector scale F.toContinuousLinearMap k)) ∧
    Real.sqrt (squaredSpeed (affineNormalizedCovector scale F.toContinuousLinearMap k)) ≤
      (3 * M) * (frequencyMagnitude k / scale) := by
  let x : Space := fun i => (k i : ℝ)
  let y := affineNormalizedCovector scale F.toContinuousLinearMap k
  let α := 2 * Real.pi / scale
  have hα : 0 ≤ α := by positivity
  have hback : spatialTranspose F.symm.toContinuousLinearMap y = α • x := by
    simp only [y, affineNormalizedCovector, map_smul, spatialTranspose_symm_apply, α, x]
  have hbackNorm : α * ‖x‖ ≤ M * ‖y‖ := by
    calc
      _ = ‖spatialTranspose F.symm.toContinuousLinearMap y‖ := by rw [hback, norm_smul, Real.norm_of_nonneg hα]
      _ ≤ ‖spatialTranspose F.symm.toContinuousLinearMap‖ * ‖y‖ := (spatialTranspose _).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right hFInv (norm_nonneg _)
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 3 * M)).mpr
    calc
      frequencyMagnitude k / scale = α * Real.sqrt (squaredSpeed x) := by
        change frequencyMagnitude k / scale = α * Real.sqrt (waveLengthSq k)
        unfold frequencyMagnitude
        dsimp only [α]
        ring
      _ ≤ α * (3 * ‖x‖) := mul_le_mul_of_nonneg_left (sqrt_squaredSpeed_le_three_norm x) hα
      _ = 3 * (α * ‖x‖) := by ring
      _ ≤ 3 * (M * ‖y‖) := mul_le_mul_of_nonneg_left hbackNorm (by norm_num)
      _ ≤ 3 * (M * Real.sqrt (squaredSpeed y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_le_sqrt_squaredSpeed y) hM.le) (by norm_num)
      _ = _ := by ring
  · exact (sqrt_squaredSpeed_le_three_norm y).trans
      ((mul_le_mul_of_nonneg_left (norm_affineNormalizedCovector_le hscale F.toContinuousLinearMap hF k)
        (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring))

/-- A physical Fourier section containing all indices in the indicated
    normalized annulus. -/
noncomputable def periodicPhysicalAnnulus (scale ρ R : ℝ) : Finset WaveVector :=
  (waveBox ⌈R * scale / (2 * Real.pi)⌉₊).filter fun k =>
    ρ * scale ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R * scale

theorem mem_periodicPhysicalAnnulus {scale ρ R : ℝ} {k : WaveVector} :
    k ∈ periodicPhysicalAnnulus scale ρ R ↔ ρ * scale ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R * scale := by
  classical
  rw [periodicPhysicalAnnulus, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply mem_waveBox.mpr
  intro i
  refine (wave_coordinate_le k i).trans ((le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr ?_ |>.trans (Nat.le_ceil _))
  simpa only [frequencyMagnitude, mul_comm (2 * Real.pi)] using h.2

theorem zero_notMem_periodicPhysicalAnnulus {scale ρ R : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ) :
    0 ∉ periodicPhysicalAnnulus scale ρ R := by
  intro h
  have h₀ := (mem_periodicPhysicalAnnulus.mp h).1
  simp only [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at h₀
  exact (mul_pos hρ hscale).not_ge h₀

/-- An affine annulus has a common physical section under uniform forward
    and inverse frame bounds. -/
theorem mem_periodicPhysicalAnnulus_of_affine {scale ρ R M : ℝ} (hscale : 0 < scale) (hM : 0 < M)
    (F : Space ≃L[ℝ] Space) (hF : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ M)
    (hFInv : ‖spatialTranspose F.symm.toContinuousLinearMap‖ ≤ M) (k : WaveVector)
    (hk : Real.sqrt (squaredSpeed (affineNormalizedCovector scale F.toContinuousLinearMap k)) ∈ Icc ρ R) :
    k ∈ periodicPhysicalAnnulus scale (ρ / (3 * M)) (3 * M * R) := by
  obtain ⟨h₁, h₂⟩ := affineNormalizedCovector_annulus_compare hscale hM F hF hFInv k
  apply mem_periodicPhysicalAnnulus.mpr
  constructor
  · have h := (div_le_iff₀ (by positivity : 0 < 3 * M)).mpr ((hk.1.trans h₂).trans_eq (mul_comm _ _))
    exact (le_div_iff₀ hscale).mp h
  · have h := (div_le_iff₀ (by positivity : 0 < 3 * M)).mp (h₁.trans hk.2)
    exact (div_le_iff₀ hscale).mp (h.trans_eq (mul_comm _ _))

/-- Derivative of the normalized lattice covector with the root scale fixed. -/
theorem hasDerivAt_affineNormalizedCovector {τ scale : ℝ} {F : ℝ → Space →L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivAt F F' τ) (k : WaveVector) :
    HasDerivAt (fun t => affineNormalizedCovector scale (F t) k) (affineNormalizedCovector scale F' k) τ := by
  have h := (spatialTranspose.hasFDerivAt.comp_hasDerivAt τ hF).clm_apply
    (hasDerivAt_const τ (fun i : Fin 3 => (k i : ℝ)))
  simpa only [affineNormalizedCovector, Function.comp_apply, map_zero, zero_add, add_zero] using
    h.const_smul (2 * Real.pi / scale)

/-- The differentiated annular symbol costs only the normalized frequency
    and the speed of the moving frame. -/
theorem hasDerivAt_affineAnnularSymbol {τ scale : ℝ} {F : ℝ → Space →L[ℝ] Space} {F' : Space →L[ℝ] Space}
    {p : Space → ℝ} (hp : Differentiable ℝ p) (hF : HasDerivAt F F' τ) (k : WaveVector) :
    HasDerivAt (fun t => p (affineNormalizedCovector scale (F t) k))
      (fderiv ℝ p (affineNormalizedCovector scale (F τ) k) (affineNormalizedCovector scale F' k)) τ :=
  ((hp _).hasFDerivAt).comp_hasDerivAt τ (hasDerivAt_affineNormalizedCovector hF k)

theorem affineAnnularSymbol_zero_outside_section {scale ρ R M : ℝ} (hscale : 0 < scale) (hM : 0 < M)
    (F : Space ≃L[ℝ] Space) (hF : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ M)
    (hFInv : ‖spatialTranspose F.symm.toContinuousLinearMap‖ ≤ M) (p : Space → ℝ)
    (hp : ∀ x, Real.sqrt (squaredSpeed x) ∉ Icc ρ R → p x = 0) {k : WaveVector}
    (hk : k ∉ periodicPhysicalAnnulus scale (ρ / (3 * M)) (3 * M * R)) :
    p (affineNormalizedCovector scale F.toContinuousLinearMap k) = 0 :=
  hp _ (fun h => hk (mem_periodicPhysicalAnnulus_of_affine hscale hM F hF hFInv k h))

theorem abs_affineAnnularSymbol_derivative_le {scale D M R : ℝ} (hscale : 0 < scale) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (F F' : Space →L[ℝ] Space) (p : Space → ℝ) (hp : ∀ x, ‖fderiv ℝ p x‖ ≤ D)
    (hF' : ‖spatialTranspose F'‖ ≤ M) (k : WaveVector) (hk : frequencyMagnitude k ≤ R * scale) :
    |fderiv ℝ p (affineNormalizedCovector scale F k) (affineNormalizedCovector scale F' k)| ≤ D * (M * R) := by
  let A := fderiv ℝ p (affineNormalizedCovector scale F k)
  let y := affineNormalizedCovector scale F' k
  change ‖A y‖ ≤ _
  refine (A.le_opNorm y).trans (mul_le_mul (hp _) ?_ (norm_nonneg _) hD)
  exact (norm_affineNormalizedCovector_le hscale F' hF' k).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hscale).mpr hk) hM)

/-- The physical representative of a spatial cutoff fixed in the moving
    chart. The map `G` is the inverse frame. -/
noncomputable def affinePulledBackCutoff (scale : ℝ) (χ : Space → ℝ)
    (G : Space →L[ℝ] Space) (center x : Space) : ℝ :=
  χ (scale • G (x - center))

noncomputable def affinePulledBackCutoffDerivative (scale : ℝ) (χ : Space → ℝ)
    (G G' : Space →L[ℝ] Space) (center center' x : Space) : ℝ :=
  fderiv ℝ χ (scale • G (x - center)) (scale • (G' (x - center) - G center'))

theorem hasDerivAt_affinePulledBackCutoff {τ scale : ℝ} {χ : Space → ℝ} (hχ : Differentiable ℝ χ)
    {G : ℝ → Space →L[ℝ] Space} {G' : Space →L[ℝ] Space} {center : ℝ → Space} {center' : Space}
    (hG : HasDerivAt G G' τ) (hc : HasDerivAt center center' τ) (x : Space) :
    HasDerivAt (fun t => affinePulledBackCutoff scale χ (G t) (center t) x)
      (affinePulledBackCutoffDerivative scale χ (G τ) G' (center τ) center' x) τ := by
  have hx := (hasDerivAt_const τ x).sub hc
  have h := (hG.clm_apply hx).const_smul scale
  simpa only [affinePulledBackCutoff, affinePulledBackCutoffDerivative, zero_sub, map_neg, ← sub_eq_add_neg] using
    ((hχ (scale • G τ (x - center τ))).hasFDerivAt.comp_hasDerivAt τ h)

/-- A compact spatial cutoff has a scale-independent time derivative under
    bounded affine motion and root-normalized center speed. -/
theorem abs_affinePulledBackCutoffDerivative_le {scale S M M' V D : ℝ}
    (hscale : 0 < scale) (hM : 0 ≤ M) (hM' : 0 ≤ M') (hV : 0 ≤ V) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (F : Space ≃L[ℝ] Space) (G' : Space →L[ℝ] Space) (center center' x : Space) (χ : Space → ℝ)
    (hF : ‖F.toContinuousLinearMap‖ ≤ M) (hG : ‖F.symm.toContinuousLinearMap‖ ≤ M) (hG' : ‖G'‖ ≤ M')
    (hc : ‖center'‖ ≤ V / scale) (hχ : ∀ y, ‖fderiv ℝ χ y‖ ≤ D) (hflat : ∀ y, S < ‖y‖ → fderiv ℝ χ y = 0) :
    |affinePulledBackCutoffDerivative scale χ F.symm.toContinuousLinearMap G' center center' x| ≤ D * (M' * M * S + M * V) := by
  let y := scale • F.symm (x - center)
  let d := scale • (G' (x - center) - F.symm center')
  change ‖fderiv ℝ χ y d‖ ≤ _
  by_cases hy : ‖y‖ ≤ S
  · have he : d = G' (F y) - scale • F.symm center' := by
      simp only [d, y, smul_sub, map_smul, F.apply_symm_apply]
      rw [show scale • x - scale • center = scale • (x - center) from (smul_sub _ _ _).symm, map_smul]
    have hmove : ‖d‖ ≤ M' * M * S + M * V := by
      rw [he]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (G'.le_opNorm _).trans ((mul_le_mul hG'
          (((F.toContinuousLinearMap).le_opNorm y).trans (mul_le_mul hF hy (norm_nonneg _) hM))
          (norm_nonneg _) hM').trans_eq (by ring))
      · rw [norm_smul, Real.norm_of_nonneg hscale.le]
        exact (mul_le_mul_of_nonneg_left ((F.symm.toContinuousLinearMap.le_opNorm center').trans
          (mul_le_mul hG hc (norm_nonneg _) hM)) hscale.le).trans_eq (by field_simp [hscale.ne'])
    exact ((fderiv ℝ χ y).le_opNorm d).trans (mul_le_mul (hχ y) hmove (norm_nonneg _) hD)
  · rw [hflat y (lt_of_not_ge hy), ContinuousLinearMap.zero_apply, norm_zero]
    positivity

theorem sum_norm_sq_periodicModeFunctional_le (O : Finset WaveVector) (f : PeriodicSignalL2) :
    (∑ k ∈ O, ‖periodicModeFunctional k f‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  simpa only [periodicModeFunctional_apply, mFourierCoeff_eq_inner_basis] using
    (Orthonormal.sum_inner_products_le (s := O) f UnitAddTorus.mFourierBasis.orthonormal)

theorem norm_periodicFourierBandCLM_le (O : Finset WaveVector) (p : WaveVector → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hp : ∀ k ∈ O, |p k| ≤ K) : ‖periodicFourierBandCLM O p‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro f
  have hs : ‖periodicFourierBandCLM O p f‖ ^ 2 ≤ (K * ‖f‖) ^ 2 := by
    rw [periodicFourierBandCLM_apply, periodicFourierBand, norm_sq_periodicModeSynthesis]
    calc
      _ ≤ ∑ k ∈ O, K ^ 2 * ‖periodicModeFunctional k f‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, periodicModeFunctional_apply]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hp k hk) 2) (sq_nonneg _)
      _ = K ^ 2 * (∑ k ∈ O, ‖periodicModeFunctional k f‖ ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (sum_norm_sq_periodicModeFunctional_le O f) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_nonneg hK (norm_nonneg _)) hs

/-- The localized core operator with its two smooth band multipliers. -/
noncomputable def periodicCoreOperator (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  (periodicFourierBandCLM O p₂).comp (Q.comp (C.comp (periodicFourierBandCLM O p₀)))

noncomputable def periodicCoreAdjointSignal (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (φ : PeriodicSignalL2) : PeriodicSignalL2 :=
  periodicFourierBand O p₀ (C.adjoint (Q.adjoint (periodicFourierBand O p₂ φ)))

theorem inner_periodicCoreAdjointSignal (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (φ f : PeriodicSignalL2) :
    ⟪periodicCoreAdjointSignal O p₀ p₂ Q C φ, f⟫_ℂ = ⟪φ, periodicCoreOperator O p₀ p₂ Q C f⟫_ℂ := by
  unfold periodicCoreAdjointSignal periodicCoreOperator
  simp only [ContinuousLinearMap.comp_apply, periodicFourierBandCLM_apply]
  rw [periodicFourierBand_inner_swap, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    periodicFourierBand_inner_swap]

/-- Its adjoint profile in the physical lattice, with the chart normalizing
    factor left in the tested equation. -/
noncomputable def periodicCoreAdjointProfile (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (φ : Fin 3 → PeriodicSignalL2) : WaveVector → ComplexVelocity :=
  fun k i => periodicModeFunctional k (periodicCoreAdjointSignal O p₀ p₂ Q C (φ i))

theorem periodicCoreAdjointProfile_zero_outside (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (φ : Fin 3 → PeriodicSignalL2) {k : WaveVector} (hk : k ∉ O) :
    periodicCoreAdjointProfile O p₀ p₂ Q C φ k = 0 := by
  funext i
  simp [periodicCoreAdjointProfile, periodicCoreAdjointSignal, mFourierCoeff_periodicFourierBand, hk]

theorem periodicBandPairing_coreAdjointProfile (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (φ : Fin 3 → PeriodicSignalL2) (c : WaveVector → ComplexVelocity) :
    periodicBandPairing O (periodicCoreAdjointProfile O p₀ p₂ Q C φ) c =
      ∑ i : Fin 3, ⟪φ i, periodicCoreOperator O p₀ p₂ Q C (periodicModeSynthesis O (fun k => c k i))⟫_ℂ := by
  unfold periodicBandPairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_periodicCoreAdjointSignal]
  simp only [periodicModeSynthesis, inner_sum, inner_smul_right, periodicCoreAdjointProfile, periodicModeFunctional_apply,
    mFourierCoeff_eq_inner_basis, inner_conj_symm, mul_comm]

private theorem sum_norm_sq_component_profile_le (O : Finset WaveVector) (f : Fin 3 → PeriodicSignalL2) :
    (∑ k ∈ O, ‖(fun i => periodicModeFunctional k (f i) : ComplexVelocity)‖ ^ 2) ≤ ∑ i : Fin 3, ‖f i‖ ^ 2 := by
  calc
    _ ≤ ∑ k ∈ O, ∑ i : Fin 3, ‖periodicModeFunctional k (f i)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      let x : ComplexVelocity := fun i => periodicModeFunctional k (f i)
      refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr ?_) 2).trans_eq
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      intro i
      exact (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i))
    _ ≤ _ := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i _ => sum_norm_sq_periodicModeFunctional_le O (f i)

theorem norm_periodicCoreAdjointSignal_le (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (φ : PeriodicSignalL2)
    (h₀ : ∀ k ∈ O, |p₀ k| ≤ 1) (h₂ : ∀ k ∈ O, |p₂ k| ≤ 1) (hQ : ‖Q‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖periodicCoreAdjointSignal O p₀ p₂ Q C φ‖ ≤ ‖φ‖ := by
  have happly (A : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (hA : ‖A‖ ≤ 1) (f : PeriodicSignalL2) :
      ‖A f‖ ≤ ‖f‖ := (A.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  unfold periodicCoreAdjointSignal
  simp only [← periodicFourierBandCLM_apply]
  exact (happly _ (norm_periodicFourierBandCLM_le O p₀ zero_le_one h₀) _).trans
    ((happly _ (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hC) _).trans
      ((happly _ (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hQ) _).trans
        (happly _ (norm_periodicFourierBandCLM_le O p₂ zero_le_one h₂) _)))

/-- The pulled-back profile inherits the normalized L² bound of the packet
    through the actual four-stage operator. -/
theorem periodicCoreAdjointProfile_norm_bound {scale B : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ) (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (φ : Fin 3 → PeriodicSignalL2) (h₀ : ∀ k ∈ O, |p₀ k| ≤ 1) (h₂ : ∀ k ∈ O, |p₂ k| ≤ 1)
    (hQ : ‖Q‖ ≤ 1) (hC : ‖C‖ ≤ 1) (hφ : scale ^ 3 * (∑ i : Fin 3, ‖φ i‖ ^ 2) ≤ B ^ 2) :
    scale ^ 3 * (∑ k ∈ O, ‖periodicCoreAdjointProfile O p₀ p₂ Q C φ k‖ ^ 2) ≤ B ^ 2 := by
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ scale ^ 3)).trans hφ
  exact (sum_norm_sq_component_profile_le O (fun i => periodicCoreAdjointSignal O p₀ p₂ Q C (φ i))).trans
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (norm_periodicCoreAdjointSignal_le O p₀ p₂ Q C (φ i) h₀ h₂ hQ hC) 2)

noncomputable def periodicModeRealFunctional (k : WaveVector) : PeriodicSignalL2 →L[ℝ] ℂ :=
  ({ toFun := periodicModeFunctional k
     map_add' := (periodicModeFunctional k).map_add
     map_smul' := by
       intro r f
       have hr : r • f = (r : ℂ) • f := by
         simpa only [Complex.real_smul, mul_one, one_smul] using (smul_assoc r (1 : ℂ) f).symm
       rw [RingHom.id_apply, hr, map_smul, smul_eq_mul]
       exact Complex.real_smul.symm } : PeriodicSignalL2 →ₗ[ℝ] ℂ).mkContinuous
    ‖periodicModeFunctional k‖ ((periodicModeFunctional k).le_opNorm)

theorem hasDerivAt_periodicFourierBand {τ : ℝ} (O : Finset WaveVector)
    {p : ℝ → WaveVector → ℝ} {p' : WaveVector → ℝ} {f : ℝ → PeriodicSignalL2} {f' : PeriodicSignalL2}
    (hp : ∀ k ∈ O, HasDerivAt (fun t => p t k) (p' k) τ) (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun t => periodicFourierBand O (p t) (f t))
      (periodicFourierBand O p' (f τ) + periodicFourierBand O (p τ) f') τ := by
  have h : HasDerivAt (fun t => periodicFourierBand O (p t) (f t))
      (∑ k ∈ O, (((p' k : ℂ) * periodicModeFunctional k (f τ) + (p τ k : ℂ) * periodicModeFunctional k f') •
        UnitAddTorus.mFourierBasis k)) τ := by
    simp only [periodicFourierBand, periodicModeSynthesis, ← periodicModeFunctional_apply]
    apply HasDerivAt.fun_sum
    intro k hk
    have ha : HasDerivAt (fun t => (p t k : ℂ)) (p' k : ℂ) τ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hp k hk)
    have hb : HasDerivAt (fun t => periodicModeFunctional k (f t)) (periodicModeFunctional k f') τ :=
      (periodicModeRealFunctional k).hasFDerivAt.comp_hasDerivAt τ hf
    exact (ha.mul hb).smul_const _
  simpa only [periodicFourierBand, periodicModeSynthesis, periodicModeFunctional_apply, add_smul, Finset.sum_add_distrib] using h

/-- The differentiated adjoint signal, including both moving annuli, the
    moving anti-Wick stage and cutoff, and the packet derivative. -/
noncomputable def periodicCoreAdjointSignalDerivative (O : Finset WaveVector) (p₀ p'₀ p₂ p'₂ : WaveVector → ℝ)
    (Q Q' C C' : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (φ φ' : PeriodicSignalL2) : PeriodicSignalL2 :=
  let g := periodicFourierBand O p₂ φ
  let g' := periodicFourierBand O p'₂ φ + periodicFourierBand O p₂ φ'
  let h := Q.adjoint g
  let h' := Q'.adjoint g + Q.adjoint g'
  let j := C.adjoint h
  let j' := C'.adjoint h + C.adjoint h'
  periodicFourierBand O p'₀ j + periodicFourierBand O p₀ j'

theorem hasDerivAt_periodicCoreAdjointSignal {τ : ℝ} (O : Finset WaveVector)
    {p₀ p₂ : ℝ → WaveVector → ℝ} {p'₀ p'₂ : WaveVector → ℝ}
    {Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2} {Q' C' : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2}
    {φ : ℝ → PeriodicSignalL2} {φ' : PeriodicSignalL2}
    (h₀ : ∀ k ∈ O, HasDerivAt (fun t => p₀ t k) (p'₀ k) τ)
    (h₂ : ∀ k ∈ O, HasDerivAt (fun t => p₂ t k) (p'₂ k) τ)
    (hQ : HasDerivAt (fun t => (Q t).adjoint.restrictScalars ℝ) (Q'.adjoint.restrictScalars ℝ) τ)
    (hC : HasDerivAt (fun t => (C t).adjoint.restrictScalars ℝ) (C'.adjoint.restrictScalars ℝ) τ)
    (hφ : HasDerivAt φ φ' τ) :
    HasDerivAt (fun t => periodicCoreAdjointSignal O (p₀ t) (p₂ t) (Q t) (C t) (φ t))
      (periodicCoreAdjointSignalDerivative O (p₀ τ) p'₀ (p₂ τ) p'₂ (Q τ) Q' (C τ) C' (φ τ) φ') τ :=
  hasDerivAt_periodicFourierBand O h₀ (hC.clm_apply (hQ.clm_apply (hasDerivAt_periodicFourierBand O h₂ hφ)))

noncomputable def periodicCoreAdjointProfileDerivative (O : Finset WaveVector) (p₀ p'₀ p₂ p'₂ : WaveVector → ℝ)
    (Q Q' C C' : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (φ φ' : Fin 3 → PeriodicSignalL2) : WaveVector → ComplexVelocity :=
  fun k i => periodicModeFunctional k (periodicCoreAdjointSignalDerivative O p₀ p'₀ p₂ p'₂ Q Q' C C' (φ i) (φ' i))

theorem hasDerivAt_periodicCoreAdjointProfile {τ : ℝ} (O : Finset WaveVector)
    {p₀ p₂ : ℝ → WaveVector → ℝ} {p'₀ p'₂ : WaveVector → ℝ}
    {Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2} {Q' C' : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2}
    {φ : ℝ → Fin 3 → PeriodicSignalL2} {φ' : Fin 3 → PeriodicSignalL2}
    (h₀ : ∀ k ∈ O, HasDerivAt (fun t => p₀ t k) (p'₀ k) τ)
    (h₂ : ∀ k ∈ O, HasDerivAt (fun t => p₂ t k) (p'₂ k) τ)
    (hQ : HasDerivAt (fun t => (Q t).adjoint.restrictScalars ℝ) (Q'.adjoint.restrictScalars ℝ) τ)
    (hC : HasDerivAt (fun t => (C t).adjoint.restrictScalars ℝ) (C'.adjoint.restrictScalars ℝ) τ)
    (hφ : ∀ i, HasDerivAt (fun t => φ t i) (φ' i) τ) (k : WaveVector) :
    HasDerivAt (fun t => periodicCoreAdjointProfile O (p₀ t) (p₂ t) (Q t) (C t) (φ t) k)
      (periodicCoreAdjointProfileDerivative O (p₀ τ) p'₀ (p₂ τ) p'₂ (Q τ) Q' (C τ) C' (φ τ) φ' k) τ := by
  apply hasDerivAt_pi.mpr
  intro i
  exact (periodicModeRealFunctional k).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_periodicCoreAdjointSignal O h₀ h₂ hQ hC (hφ i))

theorem norm_periodicCoreAdjointSignalDerivative_le {D₀ D₂ DQ DC : ℝ}
    (hD₀ : 0 ≤ D₀) (hD₂ : 0 ≤ D₂) (hDQ : 0 ≤ DQ) (hDC : 0 ≤ DC)
    (O : Finset WaveVector) (p₀ p'₀ p₂ p'₂ : WaveVector → ℝ) (Q Q' C C' : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (φ φ' : PeriodicSignalL2) (h₀ : ∀ k ∈ O, |p₀ k| ≤ 1) (h₂ : ∀ k ∈ O, |p₂ k| ≤ 1)
    (h'₀ : ∀ k ∈ O, |p'₀ k| ≤ D₀) (h'₂ : ∀ k ∈ O, |p'₂ k| ≤ D₂) (hQ : ‖Q‖ ≤ 1) (hC : ‖C‖ ≤ 1)
    (hQ' : ‖Q'‖ ≤ DQ) (hC' : ‖C'‖ ≤ DC) :
    ‖periodicCoreAdjointSignalDerivative O p₀ p'₀ p₂ p'₂ Q Q' C C' φ φ'‖ ≤
      (D₀ + DC + DQ + D₂) * ‖φ‖ + ‖φ'‖ := by
  let g := periodicFourierBand O p₂ φ
  let g' := periodicFourierBand O p'₂ φ + periodicFourierBand O p₂ φ'
  let h := Q.adjoint g
  let h' := Q'.adjoint g + Q.adjoint g'
  let j := C.adjoint h
  let j' := C'.adjoint h + C.adjoint h'
  have hband (p : WaveVector → ℝ) {D : ℝ} (hD : 0 ≤ D) (hp : ∀ k ∈ O, |p k| ≤ D) (f : PeriodicSignalL2) :
      ‖periodicFourierBand O p f‖ ≤ D * ‖f‖ := by
    rw [← periodicFourierBandCLM_apply]
    exact ((periodicFourierBandCLM O p).le_opNorm f).trans (mul_le_mul_of_nonneg_right
      (norm_periodicFourierBandCLM_le O p hD hp) (norm_nonneg _))
  have ha (A : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) {D : ℝ} (hA : ‖A‖ ≤ D) (f : PeriodicSignalL2) :
      ‖A.adjoint f‖ ≤ D * ‖f‖ := by
    exact (A.adjoint.le_opNorm f).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hA) (norm_nonneg _))
  have hg : ‖g‖ ≤ ‖φ‖ := by simpa only [g, one_mul] using hband p₂ zero_le_one h₂ φ
  have hg' : ‖g'‖ ≤ D₂ * ‖φ‖ + ‖φ'‖ := by
    apply (norm_add_le _ _).trans
    exact add_le_add (hband p'₂ hD₂ h'₂ φ) (by simpa only [one_mul] using hband p₂ zero_le_one h₂ φ')
  have hh : ‖h‖ ≤ ‖φ‖ := (by simpa only [h, one_mul] using ha Q hQ g : ‖h‖ ≤ ‖g‖).trans hg
  have hh' : ‖h'‖ ≤ (DQ + D₂) * ‖φ‖ + ‖φ'‖ := by
    refine (norm_add_le _ _).trans ((add_le_add
      ((ha Q' hQ' g).trans (mul_le_mul_of_nonneg_left hg hDQ))
      ((by simpa only [one_mul] using ha Q hQ g' : ‖Q.adjoint g'‖ ≤ ‖g'‖).trans hg')).trans_eq ?_)
    ring
  have hj : ‖j‖ ≤ ‖φ‖ := (by simpa only [j, one_mul] using ha C hC h : ‖j‖ ≤ ‖h‖).trans hh
  have hj' : ‖j'‖ ≤ (DC + DQ + D₂) * ‖φ‖ + ‖φ'‖ := by
    refine (norm_add_le _ _).trans ((add_le_add
      ((ha C' hC' h).trans (mul_le_mul_of_nonneg_left hh hDC))
      ((by simpa only [one_mul] using ha C hC h' : ‖C.adjoint h'‖ ≤ ‖h'‖).trans hh')).trans_eq ?_)
    ring
  change ‖periodicFourierBand O p'₀ j + periodicFourierBand O p₀ j'‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add
    ((hband p'₀ hD₀ h'₀ j).trans (mul_le_mul_of_nonneg_left hj hD₀))
    ((by simpa only [one_mul] using hband p₀ zero_le_one h₀ j' : ‖periodicFourierBand O p₀ j'‖ ≤ ‖j'‖).trans hj')).trans_eq ?_)
  ring

/-- Uniform normalized square bound for the differentiated packet profile. -/
theorem periodicCoreAdjointProfileDerivative_norm_bound {scale B B' D₀ D₂ DQ DC : ℝ}
    (hscale : 0 < scale) (hD₀ : 0 ≤ D₀) (hD₂ : 0 ≤ D₂) (hDQ : 0 ≤ DQ) (hDC : 0 ≤ DC)
    (O : Finset WaveVector) (p₀ p'₀ p₂ p'₂ : WaveVector → ℝ) (Q Q' C C' : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (φ φ' : Fin 3 → PeriodicSignalL2) (h₀ : ∀ k ∈ O, |p₀ k| ≤ 1) (h₂ : ∀ k ∈ O, |p₂ k| ≤ 1)
    (h'₀ : ∀ k ∈ O, |p'₀ k| ≤ D₀) (h'₂ : ∀ k ∈ O, |p'₂ k| ≤ D₂) (hQ : ‖Q‖ ≤ 1) (hC : ‖C‖ ≤ 1)
    (hQ' : ‖Q'‖ ≤ DQ) (hC' : ‖C'‖ ≤ DC)
    (hφ : scale ^ 3 * (∑ i : Fin 3, ‖φ i‖ ^ 2) ≤ B ^ 2) (hφ' : scale ^ 3 * (∑ i : Fin 3, ‖φ' i‖ ^ 2) ≤ B' ^ 2) :
    scale ^ 3 * (∑ k ∈ O, ‖periodicCoreAdjointProfileDerivative O p₀ p'₀ p₂ p'₂ Q Q' C C' φ φ' k‖ ^ 2) ≤
      2 * ((D₀ + DC + DQ + D₂) ^ 2 * B ^ 2 + B' ^ 2) := by
  let D := D₀ + DC + DQ + D₂
  let g (i : Fin 3) := periodicCoreAdjointSignalDerivative O p₀ p'₀ p₂ p'₂ Q Q' C C' (φ i) (φ' i)
  have hg (i : Fin 3) : ‖g i‖ ^ 2 ≤ 2 * (D ^ 2 * ‖φ i‖ ^ 2 + ‖φ' i‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_periodicCoreAdjointSignalDerivative_le
      hD₀ hD₂ hDQ hDC O p₀ p'₀ p₂ p'₂ Q Q' C C' (φ i) (φ' i) h₀ h₂ h'₀ h'₂ hQ hC hQ' hC') 2).trans ?_
    nlinarith only [sq_nonneg (D * ‖φ i‖ - ‖φ' i‖)]
  calc
    _ ≤ scale ^ 3 * ∑ i : Fin 3, ‖g i‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_norm_sq_component_profile_le O g) (by positivity)
    _ ≤ scale ^ 3 * ∑ i : Fin 3, 2 * (D ^ 2 * ‖φ i‖ ^ 2 + ‖φ' i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hg i) (by positivity)
    _ = 2 * (D ^ 2 * (scale ^ 3 * ∑ i : Fin 3, ‖φ i‖ ^ 2) + scale ^ 3 * ∑ i : Fin 3, ‖φ' i‖ ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hφ (sq_nonneg _)) hφ') (by norm_num)

theorem norm_periodicDyadicAmbientAntiWick_le_one (a : PeriodicFramePhase → ℝ) (ha : Measurable a)
    (habs : ∀ z, |a z| ≤ 1) : ‖periodicDyadicAmbientAntiWick a ha habs‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  let J : PeriodicMeanZeroL2 →L[ℂ] PeriodicSignalL2 := periodicMeanZero.subtypeL
  let Jstar := @ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicSignalL2 _ _ _ _ _ periodicMeanZeroComplete _ J
  let v := Jstar f
  let A := @antiWick PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ periodicDyadicGaussianIsometry a ha habs
  have hJ (w : PeriodicMeanZeroL2) : ‖J w‖ = ‖w‖ := rfl
  have hv : ‖v‖ ≤ ‖f‖ := by
    by_cases hz : ‖v‖ = 0
    · rw [hz]; exact norm_nonneg _
    have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hpair : ⟪v, v⟫_ℂ = ⟪f, J v⟫_ℂ :=
      @ContinuousLinearMap.adjoint_inner_left ℂ PeriodicMeanZeroL2 PeriodicSignalL2 _ _ _ _ _ periodicMeanZeroComplete _ J v f
    have hnorm : ‖v‖ ^ 2 ≤ ‖f‖ * ‖v‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) f (J v)
      rw [← hpair, inner_self_eq_norm_sq_to_K] at h
      change ‖((‖v‖ : ℝ) : ℂ) ^ 2‖ ≤ ‖f‖ * ‖J v‖ at h
      rwa [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hJ] at h
    exact (le_of_mul_le_mul_right (by simpa only [pow_two] using hnorm) hvp)
  change ‖J (A v)‖ ≤ ‖f‖
  calc
    _ = ‖A v‖ := hJ _
    _ ≤ ‖v‖ := @norm_antiWick_apply_le PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
      periodicDyadicGaussianIsometry a ha habs v
    _ ≤ _ := hv

/-- The physical-index core with the concrete dyadic packet mask and the
    real spatial cutoff multiplier on the reference torus. -/
noncomputable def periodicPacketCoreOperator (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (χ : PacketTorus → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ z, |χ z| ≤ 1) : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  periodicCoreOperator O p₀ p₂ (periodicDyadicAmbientAntiWick a ha ha₁)
    (realL2Multiplier (μ := periodicTorusMeasure) χ hχ hχ₁)

theorem periodicPacketCoreAdjointProfile_norm_bound {scale B : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ) (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (χ : PacketTorus → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ z, |χ z| ≤ 1) (φ : Fin 3 → PeriodicSignalL2)
    (h₀ : ∀ k ∈ O, |p₀ k| ≤ 1) (h₂ : ∀ k ∈ O, |p₂ k| ≤ 1) (hφ : scale ^ 3 * (∑ i : Fin 3, ‖φ i‖ ^ 2) ≤ B ^ 2) :
    scale ^ 3 * (∑ k ∈ O, ‖periodicCoreAdjointProfile O p₀ p₂ (periodicDyadicAmbientAntiWick a ha ha₁)
      (realL2Multiplier (μ := periodicTorusMeasure) χ hχ hχ₁) φ k‖ ^ 2) ≤ B ^ 2 :=
  periodicCoreAdjointProfile_norm_bound hscale O p₀ p₂ _ _ φ h₀ h₂
    (norm_periodicDyadicAmbientAntiWick_le_one a ha ha₁)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by
      rw [one_mul]
      exact norm_realL2Multiplier_apply_le hχ hχ₁ f)) hφ

/-- The core operator has the gradient bound from its inner and outer
    annuli. The estimate uses the physical band edges and contraction of
    both intermediate operators. -/
theorem periodicCoreOperator_gradient_le {scale ρ R : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ)
    (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ) (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (f : PeriodicSignalL2) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) (h₀ : ∀ k ∈ O, |p₀ k| ≤ 1) (h₂ : ∀ k ∈ O, |p₂ k| ≤ 1)
    (hQ : ‖Q‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    (∑ k ∈ O, (frequencyMagnitude k * ‖periodicModeFunctional k (periodicCoreOperator O p₀ p₂ Q C f)‖) ^ 2) ≤
      (R / ρ) ^ 2 * ∑ k ∈ O, (frequencyMagnitude k * ‖periodicModeFunctional k f‖) ^ 2 := by
  let g := periodicFourierBandCLM O p₀ f
  have happly (A : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (hA : ‖A‖ ≤ 1) (w : PeriodicSignalL2) :
      ‖A w‖ ≤ ‖w‖ := (A.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  have hT : ‖periodicCoreOperator O p₀ p₂ Q C f‖ ≤ ‖g‖ := by
    unfold periodicCoreOperator
    simp only [ContinuousLinearMap.comp_apply]
    exact (happly _ (norm_periodicFourierBandCLM_le O p₂ zero_le_one h₂) _).trans
      ((happly _ hQ _).trans (happly _ hC _))
  have hg : (ρ * scale) ^ 2 * ‖g‖ ^ 2 ≤ ∑ k ∈ O, (frequencyMagnitude k * ‖periodicModeFunctional k f‖) ^ 2 := by
    simp only [g, periodicFourierBandCLM_apply, periodicFourierBand, norm_sq_periodicModeSynthesis, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    let w := ‖UnitAddTorus.mFourierCoeff f k‖
    have h₀sq : |p₀ k| ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h₀ k hk) 2
    calc
      _ = ((ρ * scale) ^ 2 * |p₀ k| ^ 2) * w ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]; dsimp only [w]; ring
      _ ≤ frequencyMagnitude k ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (sq_nonneg (ρ * scale)) h₀sq).trans
          (pow_le_pow_left₀ (mul_nonneg hρ.le hscale.le) (hlo k hk) 2)) (sq_nonneg w)
      _ = _ := by rw [mul_pow, periodicModeFunctional_apply]
  let E := ∑ k ∈ O, (frequencyMagnitude k * ‖periodicModeFunctional k f‖) ^ 2
  calc
    _ ≤ (R * scale) ^ 2 * ∑ k ∈ O, ‖periodicModeFunctional k (periodicCoreOperator O p₀ p₂ Q C f)‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frequencyMagnitude_nonneg k) (hhi k hk) 2) (sq_nonneg _)
    _ ≤ (R * scale) ^ 2 * ‖periodicCoreOperator O p₀ p₂ Q C f‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_norm_sq_periodicModeFunctional_le O _) (sq_nonneg _)
    _ ≤ (R * scale) ^ 2 * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT 2) (sq_nonneg _)
    _ = (R / ρ) ^ 2 * ((ρ * scale) ^ 2 * ‖g‖ ^ 2) := by field_simp [hρ.ne']
    _ ≤ (R / ρ) ^ 2 * E := mul_le_mul_of_nonneg_left hg (sq_nonneg _)

/-- The normalized core coefficient obeys the moving-detector equation with
    the adjoint test obtained from the four actual stages. -/
theorem SolvesOn.hasDerivWithinAt_affineCorePairing {T ν τ scale origin : ℝ} {J : Set ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hτ : τ ∈ J) (hJ : J ⊆ Ici τ)
    (htime : MapsTo (physicalTime scale origin) J (Ico 0 T))
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (hdet : ∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    {F' : Space →L[ℝ] Space} {center' : Space} (hF : HasDerivAt (fun t => (F t).toContinuousLinearMap) F' τ)
    (hc : HasDerivWithinAt center center' J τ) (O : Finset WaveVector)
    (χ₀ χ₂ : Space → ℝ) (hχ₀ : Differentiable ℝ χ₀) (hχ₂ : Differentiable ℝ χ₂)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (Q' C' : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (hQ : HasDerivAt (fun t => (Q t).adjoint.restrictScalars ℝ) (Q'.adjoint.restrictScalars ℝ) τ)
    (hC : HasDerivAt (fun t => (C t).adjoint.restrictScalars ℝ) (C'.adjoint.restrictScalars ℝ) τ)
    (φ : ℝ → Fin 3 → PeriodicSignalL2) (φ' : Fin 3 → PeriodicSignalL2)
    (hφ : ∀ i, HasDerivAt (fun t => φ t i) (φ' i) τ) :
    let a (t : ℝ) (k : WaveVector) := affineNormalizedCovector scale (F t).toContinuousLinearMap k
    let a' := affineNormalizedCovector scale F'
    let p₀ (t : ℝ) (k : WaveVector) := χ₀ (a t k)
    let p₂ (t : ℝ) (k : WaveVector) := χ₂ (a t k)
    let p'₀ (k : WaveVector) := fderiv ℝ χ₀ (a τ k) (a' k)
    let p'₂ (k : WaveVector) := fderiv ℝ χ₂ (a τ k) (a' k)
    let uτ (t : ℝ) (x : Space) := u (x, physicalTime scale origin t)
    let c := velocityFourierCoeff (uτ τ)
    let v (t : ℝ) := periodicCoreAdjointProfile O (p₀ t) (p₂ t) (Q t) (C t) (φ t)
    let v' := periodicCoreAdjointProfileDerivative O (p₀ τ) p'₀ (p₂ τ) p'₂ (Q τ) Q' (C τ) C' (φ τ) φ'
    let q := affineBandTest (F τ).toContinuousLinearMap (center τ) (v τ)
    let q' := affineBandTestDerivative (F τ).toContinuousLinearMap F' (center τ) center' (v τ) v'
    HasDerivWithinAt (fun t => ∑ i : Fin 3, ⟪φ t i, periodicCoreOperator O (p₀ t) (p₂ t) (Q t) (C t)
        (periodicModeSynthesis O (fun k => affineBandModeIntegral scale (center t) (F t) (uτ t) k i))⟫_ℂ)
      ((scale : ℂ) ^ 2 * periodicBandPairing O q' c - periodicBandPairing O q (fun k => (viscousRate ν k : ℂ) • c k) -
        periodicBandPairing O q (fun k => fullProjectedConvection c c k)) J τ := by
  intro a a' p₀ p₂ p'₀ p'₂ uτ c v v' q q'
  have hv (k : WaveVector) : HasDerivWithinAt (fun t => v t k) (v' k) J τ :=
    (hasDerivAt_periodicCoreAdjointProfile O (fun k _ => hasDerivAt_affineAnnularSymbol hχ₀ hF k)
      (fun k _ => hasDerivAt_affineAnnularSymbol hχ₂ hF k) hQ hC hφ k).hasDerivWithinAt
  have h := hu.hasDerivWithinAt_affineBandMode_pairing hν hscale hτ hJ htime F center hdet hF.hasDerivWithinAt hc O v v' hv
  have heq (t : ℝ) := (periodicBandPairing_coreAdjointProfile O (p₀ t) (p₂ t) (Q t) (C t) (φ t)
    (affineBandModeIntegral scale (center t) (F t) (uτ t))).symm
  exact h.congr (fun t _ => heq t) (heq τ)

end NavierStokes
