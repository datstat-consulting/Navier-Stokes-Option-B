import AffineBesselTime
import AffineWeakTime
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# Negative Sobolev time bounds from affine momentum

The divergence of a square-integrable flux has a bounded Fourier
coordinate in order `-σ` for `σ ≥ 1`. Its pairing with a positive-order
Schwartz test agrees with integration by parts in physical space.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)
private noncomputable abbrev cartesianBasis := EuclideanSpace.basisFun (Fin 3) ℝ

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [IsScalarTower ℝ ℂ F]

private noncomputable def fourierRealCLM : L² F →L[ℝ] L² F :=
  (Lp.fourierTransformₗᵢ V F).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private noncomputable def besselSnapshotLinear (σ : ℝ) (hσ : 0 ≤ σ) : L² F →L[ℝ] L² F :=
  (lowerFourierSobolev 0 σ hσ).comp fourierRealCLM

private theorem norm_besselSnapshotLinear_le (σ : ℝ) (hσ : 0 ≤ σ) (u : L² F) :
    ‖besselSnapshotLinear σ hσ u‖ ≤ ‖u‖ := by
  have hb : ∀ᵐ ξ ∂(volume : Measure V),
      ‖besselSnapshotLinear σ hσ u ξ‖ ≤ ‖(𝓕 u) ξ‖ := by
    filter_upwards [coeFn_lowerFourierSobolev 0 σ hσ (𝓕 u)] with ξ hξ
    change ‖lowerFourierSobolev 0 σ hσ (𝓕 u) ξ‖ ≤ _
    rw [hξ, norm_smul, Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
    have hw := (annularSobolevWeight_mono (sub_nonpos.mpr hσ) ξ).trans_eq
      (annularSobolevWeight_zero ξ)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg ((𝓕 u) ξ))
  calc
    ‖besselSnapshotLinear σ hσ u‖ ≤ ‖𝓕 u‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp (𝓕 u)).eLpNorm_lt_top.ne (eLpNorm_mono_ae hb)
    _ = ‖u‖ := (Lp.fourierTransformₗᵢ V F).norm_map u

private theorem norm_mul_besselWeight_le {σ : ℝ} (hσ : 1 ≤ σ) (ξ : V) :
    ‖ξ‖ * annularSobolevWeight (-σ) ξ ≤ 1 := by
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hsqrt : ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) :=
    (Real.le_sqrt (norm_nonneg ξ) hpos.le).2 (by linarith)
  have hw : annularSobolevWeight (-1) ξ = (√(1 + ‖ξ‖ ^ 2))⁻¹ := by
    unfold annularSobolevWeight
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ ‖ξ‖ * annularSobolevWeight (-1) ξ :=
      mul_le_mul_of_nonneg_left (annularSobolevWeight_mono (neg_le_neg hσ) ξ) (norm_nonneg ξ)
    _ ≤ 1 := by rw [hw, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 hpos)]; exact hsqrt

noncomputable def besselPartialDerivativeSymbol (i : Fin 3) (ξ : V) : ℂ :=
  (2 * Real.pi * Complex.I) * (⟪ξ, cartesianBasis i⟫_ℝ : ℂ)

theorem continuous_besselPartialDerivativeSymbol (i : Fin 3) : Continuous (besselPartialDerivativeSymbol i) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))

private theorem conj_besselPartialDerivativeSymbol (i : Fin 3) (ξ : V) :
    (starRingEnd ℂ) (besselPartialDerivativeSymbol i ξ) = -besselPartialDerivativeSymbol i ξ := by
  unfold besselPartialDerivativeSymbol
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

private theorem norm_weighted_besselPartialDerivativeSymbol_le {σ : ℝ} (hσ : 1 ≤ σ) (i : Fin 3) (ξ : V) :
    ‖(annularSobolevWeight (-σ) ξ : ℂ) * besselPartialDerivativeSymbol i ξ‖ ≤ 2 * Real.pi := by
  have hinner : ‖⟪ξ, cartesianBasis i⟫_ℝ‖ ≤ ‖ξ‖ := by
    simpa only [cartesianBasis.norm_eq_one, mul_one] using
      norm_inner_le_norm (𝕜 := ℝ) ξ (cartesianBasis i)
  rw [norm_mul, Complex.norm_of_nonneg (annularSobolevWeight_pos _ _).le,
    besselPartialDerivativeSymbol, norm_mul, norm_mul, Complex.norm_I, mul_one,
    norm_mul, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_real]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ annularSobolevWeight (-σ) ξ * ((2 * Real.pi) * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity))
        (annularSobolevWeight_pos _ _).le
    _ = 2 * Real.pi * (‖ξ‖ * annularSobolevWeight (-σ) ξ) := by ring
    _ ≤ 2 * Real.pi := mul_le_of_le_one_right (by positivity) (norm_mul_besselWeight_le hσ ξ)

theorem norm_orderThree_besselPartialDerivativeSymbol_le (i : Fin 3) (ξ : V) :
    ‖(annularSobolevWeight (-3) ξ : ℂ) * besselPartialDerivativeSymbol i ξ‖ ≤
      (2 * Real.pi) * annularSobolevWeight (-2) ξ := by
  have hw : annularSobolevWeight (-3) ξ = annularSobolevWeight (-2) ξ * annularSobolevWeight (-1) ξ := by
    rw [← annularSobolevWeight_add, show (-2 : ℝ) + -1 = -3 by norm_num]
  rw [hw, Complex.ofReal_mul, mul_assoc, norm_mul,
    Complex.norm_of_nonneg (annularSobolevWeight_pos _ _).le, mul_comm (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (norm_weighted_besselPartialDerivativeSymbol_le le_rfl i ξ)
    (annularSobolevWeight_pos _ _).le

private noncomputable def weightedDerivativeOperator (σ : ℝ) (i : Fin 3) (ξ : V) : F →L[ℝ] F :=
  ContinuousLinearMap.lsmul ℝ ℂ ((annularSobolevWeight (-σ) ξ : ℂ) * besselPartialDerivativeSymbol i ξ)

omit [CompleteSpace F] in
private theorem measurable_weightedDerivativeOperator (σ : ℝ) (i : Fin 3) :
    AEStronglyMeasurable (weightedDerivativeOperator (F := F) σ i) (volume : Measure V) :=
  ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).continuous.comp
    ((Complex.continuous_ofReal.comp (continuous_annularSobolevWeight (-σ))).mul
      (continuous_besselPartialDerivativeSymbol i))).aestronglyMeasurable

omit [CompleteSpace F] in
private theorem norm_weightedDerivativeOperator_le {σ : ℝ} (hσ : 1 ≤ σ) (i : Fin 3) :
    ∀ᵐ ξ ∂(volume : Measure V), ‖weightedDerivativeOperator (F := F) σ i ξ‖ ≤ 2 * Real.pi := by
  refine Eventually.of_forall fun ξ =>
    ContinuousLinearMap.opNorm_le_bound (weightedDerivativeOperator (F := F) σ i ξ)
      (by positivity) fun v => ?_
  change ‖((annularSobolevWeight (-σ) ξ : ℂ) * besselPartialDerivativeSymbol i ξ) • v‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_weighted_besselPartialDerivativeSymbol_le hσ i ξ) (norm_nonneg v)

/-- The order-`-σ` coordinate of a distributional partial derivative. -/
noncomputable def besselFluxDerivative (σ : ℝ) (hσ : 1 ≤ σ) (i : Fin 3) : L² F →L[ℝ] L² F :=
  (pointwiseL2Operator (weightedDerivativeOperator (F := F) σ i) (measurable_weightedDerivativeOperator σ i)
    (by positivity) (norm_weightedDerivativeOperator_le (F := F) hσ i)).comp fourierRealCLM

theorem coeFn_besselFluxDerivative (σ : ℝ) (hσ : 1 ≤ σ) (i : Fin 3) (q : L² F) :
    (besselFluxDerivative σ hσ i q : V → F) =ᵐ[volume]
      fun ξ => ((annularSobolevWeight (-σ) ξ : ℂ) * besselPartialDerivativeSymbol i ξ) • (𝓕 q) ξ :=
  coeFn_pointwiseL2Operator (measurable_weightedDerivativeOperator σ i)
    (by positivity) (norm_weightedDerivativeOperator_le (F := F) hσ i) (𝓕 q)

private theorem norm_besselFluxDerivative_le (σ : ℝ) (hσ : 1 ≤ σ) (i : Fin 3) (q : L² F) :
    ‖besselFluxDerivative σ hσ i q‖ ≤ (2 * Real.pi) * ‖q‖ := by
  let A := pointwiseL2Operator (weightedDerivativeOperator (F := F) σ i)
    (measurable_weightedDerivativeOperator σ i) (by positivity) (norm_weightedDerivativeOperator_le (F := F) hσ i)
  change ‖A (𝓕 q)‖ ≤ _
  rw [← (Lp.fourierTransformₗᵢ V F).norm_map q]
  exact A.le_of_opNorm_le
    (norm_pointwiseL2Operator_le (measurable_weightedDerivativeOperator σ i)
      (by positivity) (norm_weightedDerivativeOperator_le (F := F) hσ i)) (𝓕 q)

private theorem coeFn_fourier_partial_schwartz (i : Fin 3) (φ : 𝓢(V, F)) :
    ((𝓕 ((LineDeriv.lineDerivOp (cartesianBasis i) φ).toLp 2 volume) : L² F) : V → F) =ᵐ[volume]
      fun ξ => besselPartialDerivativeSymbol i ξ • (𝓕 (φ.toLp 2 volume)) ξ := by
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  have ht : Function.HasTemperateGrowth (fun ξ : V => ⟪ξ, cartesianBasis i⟫_ℝ) := by
    let A : V →L[ℝ] ℝ := innerSL ℝ (cartesianBasis i)
    rw [show (fun ξ : V => ⟪ξ, cartesianBasis i⟫_ℝ) = (A : V → ℝ) from
      funext fun ξ => (real_inner_comm ξ (cartesianBasis i)).symm]
    exact A.hasTemperateGrowth
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (LineDeriv.lineDerivOp (cartesianBasis i) φ)) 2 volume,
    SchwartzMap.coeFn_toLp (𝓕 φ) 2 volume] with ξ hξ hφξ
  rw [hξ, hφξ, SchwartzMap.fourier_lineDerivOp_eq]
  change (2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM F (fun x => ⟪x, cartesianBasis i⟫_ℝ) (𝓕 φ) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply ht]
  change (2 * Real.pi * Complex.I) • (⟪ξ, cartesianBasis i⟫_ℝ • (𝓕 φ) ξ) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  rfl

/-- The negative Bessel coordinate of a derivative pairs with the
    positive coordinate by the physical distributional pairing. -/
theorem inner_besselFluxDerivative_schwartz {σ : ℝ} (hσ : 1 ≤ σ) (i : Fin 3)
    (q : L² F) (φ : 𝓢(V, F)) {z : L² F} (hz : RepresentsFourierSobolev σ (φ.toLp 2 volume) z) :
    ⟪besselFluxDerivative σ hσ i q, z⟫_ℂ =
      -⟪q, (LineDeriv.lineDerivOp (cartesianBasis i) φ).toLp 2 volume⟫_ℂ := by
  rw [← Lp.inner_fourier_eq q, L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [coeFn_besselFluxDerivative σ hσ i q, hz, coeFn_fourier_partial_schwartz i φ] with
    ξ hqξ hzξ hdξ
  rw [hqξ, hzξ, hdξ, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right,
    inner_smul_right, map_mul, Complex.conj_ofReal, conj_besselPartialDerivativeSymbol]
  have hw : annularSobolevWeight (-σ) ξ * annularSobolevWeight σ ξ = 1 := by
    rw [← annularSobolevWeight_add, neg_add_cancel, annularSobolevWeight_zero]
  let pairing := ⟪(𝓕 q) ξ, (𝓕 (φ.toLp 2 volume)) ξ⟫_ℂ
  change ((annularSobolevWeight (-σ) ξ : ℂ) * -besselPartialDerivativeSymbol i ξ) *
      ((annularSobolevWeight σ ξ : ℂ) * pairing) = -(besselPartialDerivativeSymbol i ξ * pairing)
  rw [mul_neg, neg_mul, neg_inj, mul_mul_mul_comm, ← Complex.ofReal_mul, hw, Complex.ofReal_one, one_mul]

/-- The coordinate of divergence in order `-σ`. -/
noncomputable def besselFluxDivergence (σ : ℝ) (hσ : 1 ≤ σ) : (Fin 3 → L² F) →L[ℝ] L² F :=
  ∑ i, (besselFluxDerivative σ hσ i).comp (ContinuousLinearMap.proj i)

private theorem besselFluxDivergence_apply (σ : ℝ) (hσ : 1 ≤ σ) (q : Fin 3 → L² F) :
    besselFluxDivergence σ hσ q = ∑ i, besselFluxDerivative σ hσ i (q i) := by
  simp [besselFluxDivergence]

theorem norm_besselFluxDivergence_le (σ : ℝ) (hσ : 1 ≤ σ) (q : Fin 3 → L² F) :
    ‖besselFluxDivergence σ hσ q‖ ≤ (3 * (2 * Real.pi)) * ‖q‖ := by
  rw [besselFluxDivergence_apply]
  calc
    _ ≤ ∑ i, ‖besselFluxDerivative σ hσ i (q i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, (2 * Real.pi) * ‖q‖ := by
      refine Finset.sum_le_sum fun i _ => (norm_besselFluxDerivative_le σ hσ i (q i)).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm q i) (by positivity)
    _ = _ := by simp [mul_assoc]

/-- The Fourier Sobolev coordinate of the physical divergence of a
    Schwartz flux. -/
theorem besselFluxDivergence_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (q : Fin 3 → 𝓢(V, F)) :
    besselFluxDivergence σ hσ (fun i => (q i).toLp 2 volume) =
      besselSnapshotLinear σ (zero_le_one.trans hσ)
        ((∑ i : Fin 3, LineDeriv.lineDerivOp (cartesianBasis i) (q i)).toLp 2 volume) := by
  let T := SchwartzMap.toLpCLM ℝ F 2 (volume : Measure V)
  have hi (i : Fin 3) :
      besselFluxDerivative σ hσ i ((q i).toLp 2 volume) =
        besselSnapshotLinear σ (zero_le_one.trans hσ)
          ((LineDeriv.lineDerivOp (cartesianBasis i) (q i)).toLp 2 volume) := by
    apply Lp.ext
    filter_upwards [coeFn_besselFluxDerivative σ hσ i ((q i).toLp 2 volume),
      represents_negativeBesselSnapshot σ (zero_le_one.trans hσ)
        ((LineDeriv.lineDerivOp (cartesianBasis i) (q i)).toLp 2 volume),
      coeFn_fourier_partial_schwartz i (q i)] with ξ h₁ h₂ h₃
    change besselFluxDerivative σ hσ i ((q i).toLp 2 volume) ξ =
      negativeBesselSnapshot σ (zero_le_one.trans hσ)
        ((LineDeriv.lineDerivOp (cartesianBasis i) (q i)).toLp 2 volume) ξ
    rw [h₁, h₂, h₃, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rfl
  rw [besselFluxDivergence_apply]
  change (∑ i, besselFluxDerivative σ hσ i ((q i).toLp 2 volume)) =
    besselSnapshotLinear σ (zero_le_one.trans hσ) (T (∑ i, LineDeriv.lineDerivOp (cartesianBasis i) (q i)))
  simp only [map_sum, hi]
  rfl

/-- The time derivative coordinate from the divergence flux, the
    order-zero term and the residual of affine momentum. -/
noncomputable def affineBesselTimeDerivative (σ : ℝ) (hσ : 1 ≤ σ)
    (Q : Fin 3 → L² F) (b R : L² F) : L² F :=
  besselFluxDivergence σ hσ Q + besselSnapshotLinear σ (zero_le_one.trans hσ) b + R

theorem affineBesselTimeDerivative_schwartz {σ : ℝ} (hσ : 1 ≤ σ) (Q : Fin 3 → L² F)
    (b R : L² F) (φ : 𝓢(V, F)) {z : L² F} (hz : RepresentsFourierSobolev σ (φ.toLp 2 volume) z) :
    (⟪affineBesselTimeDerivative σ hσ Q b R, z⟫_ℂ).re =
      -(∑ i : Fin 3, (⟪Q i, (LineDeriv.lineDerivOp (cartesianBasis i) φ).toLp 2 volume⟫_ℂ).re) +
        (⟪b, φ.toLp 2 volume⟫_ℂ).re + (⟪R, z⟫_ℂ).re := by
  have hb : ⟪besselSnapshotLinear σ (zero_le_one.trans hσ) b, z⟫_ℂ = ⟪b, φ.toLp 2 volume⟫_ℂ :=
    inner_eq_of_opposite_fourierSobolevCoordinates hz
      (represents_negativeBesselSnapshot σ (zero_le_one.trans hσ) b)
  simp only [affineBesselTimeDerivative, inner_add_left, Complex.add_re, hb, besselFluxDivergence_apply,
    sum_inner, inner_besselFluxDerivative_schwartz hσ _ _ _ hz, Finset.sum_neg_distrib,
    Complex.neg_re, Complex.re_sum]

/-- The `L^{4/3}_t H^{-σ}_x` budget on a finite time strip. -/
theorem memLp_and_eLpNorm_affineBesselTimeDerivative_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 1 ≤ σ)
    {Q : X → Fin 3 → L² F} {b R : X → L² F}
    (hQ : MemLp Q 2 μ) (hb : MemLp b 2 μ) (hR : MemLp R (4 / 3) μ) :
    MemLp (fun r => affineBesselTimeDerivative σ hσ (Q r) (b r) (R r)) (4 / 3) μ ∧
      eLpNorm (fun r => affineBesselTimeDerivative σ hσ (Q r) (b r) (R r)) (4 / 3) μ ≤
        (ENNReal.ofReal (3 * (2 * Real.pi)) * eLpNorm Q 2 μ + eLpNorm b 2 μ) *
          (μ univ) ^ (1 / 4 : ℝ) + eLpNorm R (4 / 3) μ := by
  simpa only [affineBesselTimeDerivative, ENNReal.ofReal_one, one_mul] using
    memLp_and_eLpNorm_linear_flux_add_le hQ hb hR (besselFluxDivergence σ hσ)
      (besselSnapshotLinear σ (zero_le_one.trans hσ)) (by positivity) zero_le_one
      (norm_besselFluxDivergence_le σ hσ)
      (fun u => by simpa only [one_mul] using norm_besselSnapshotLinear_le σ (zero_le_one.trans hσ) u)

/-- Compact snapshots with the affine momentum flux and residual budgets
    have a strong ancient limit that retains the terminal norm bound. -/
theorem exists_compact_ancient_orbit_of_affine_bessel_momentum
    {σ : ℝ} (hσ : 1 ≤ σ) {K : Set (L² F)} (hK : IsCompact K)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {u : ℕ → ℝ → L² F} (hu : ∀ n t, t ∈ Icc (-(L n)) 0 → u n t ∈ K)
    {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k)
    {Q : ℕ → ℝ → Fin 3 → L² F} {b R : ℕ → ℝ → L² F}
    (hflux : ∀ k n : ℕ, (k : ℝ) ≤ L n →
      let μ := volume.restrict (Ioc (-(k : ℝ)) 0)
      MemLp (Q n) 2 μ ∧ MemLp (b n) 2 μ ∧ MemLp (R n) (4 / 3) μ ∧
        (ENNReal.ofReal (3 * (2 * Real.pi)) * eLpNorm (Q n) 2 μ + eLpNorm (b n) 2 μ) *
          ENNReal.ofReal (k : ℝ) ^ (1 / 4 : ℝ) + eLpNorm (R n) (4 / 3) μ ≤ ENNReal.ofReal (D k))
    (hmomentum : ∀ k n : ℕ, (k : ℝ) ≤ L n → ∀ a c, a ∈ Icc (-(k : ℝ)) 0 →
      c ∈ Icc (-(k : ℝ)) 0 → a ≤ c →
      ∀ (φ : 𝓢(V, F)) (z : L² F), RepresentsFourierSobolev σ (φ.toLp 2 volume) z →
        (⟪u n c - u n a, φ.toLp 2 volume⟫_ℂ).re = ∫ r in a..c,
          -(∑ i : Fin 3, (⟪Q n r i, (LineDeriv.lineDerivOp
            (EuclideanSpace.basisFun (Fin 3) ℝ i) φ).toLp 2 volume⟫_ℂ).re) +
            (⟪b n r, φ.toLp 2 volume⟫_ℂ).re + (⟪R n r, z⟫_ℂ).re)
    {m : ℝ} (hm : ∀ n, m ≤ ‖u n 0‖) :
    ∃ (φ : ℕ → ℕ) (W : C(ℝ, L² F)), StrictMono φ ∧ IsCompact (closure (W '' Iic 0)) ∧
      m ≤ ‖W 0‖ ∧ ∀ k : ℕ, TendstoUniformlyOn (fun n => u (φ n)) W atTop (Icc (-(k : ℝ)) 0) := by
  let g (n : ℕ) (r : ℝ) := affineBesselTimeDerivative σ hσ (Q n r) (b n r) (R n r)
  refine exists_compact_ancient_orbit_of_bessel_weak_momentum (zero_le_one.trans hσ)
    hK hL hu hD (g := g) ?_ ?_ hm
  · intro k n hn
    let μ := (volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0)
    letI : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    obtain ⟨hQ, hb, hR, hbudget⟩ := hflux k n hn
    have h := memLp_and_eLpNorm_affineBesselTimeDerivative_le (μ := μ) hσ hQ hb hR
    have hvol : μ univ = ENNReal.ofReal (k : ℝ) := by
      change (volume.restrict (Ioc (-(k : ℝ)) 0)) univ = _
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add, zero_add]
    exact ⟨h.1, h.2.trans (by rw [hvol]; exact hbudget)⟩
  · intro k n hn a c ha hc hac φ z hz
    rw [hmomentum k n hn a c ha hc hac φ z hz]
    simp only [g, affineBesselTimeDerivative_schwartz hσ _ _ _ φ hz]

private theorem ae_fourier_weakPartial (u v : L² F) (i : Fin 3)
    (h : LineDeriv.lineDerivOp (cartesianBasis i) (Lp.toTemperedDistribution u) =
      Lp.toTemperedDistribution v) :
    ((𝓕 v : L² F) : V → F) =ᵐ[volume] fun ξ => besselPartialDerivativeSymbol i ξ • (𝓕 u) ξ := by
  let q : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ (cartesianBasis i))
  have hq (ξ : V) : q ξ = (⟪ξ, cartesianBasis i⟫_ℝ : ℂ) := by
    change (⟪cartesianBasis i, ξ⟫_ℝ : ℂ) = _
    rw [real_inner_comm]
  have hF := TemperedDistribution.fourier_lineDerivOp_eq (Lp.toTemperedDistribution u)
    (cartesianBasis i)
  rw [h, Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq,
    show (fun ξ => (⟪ξ, cartesianBasis i⟫_ℝ : ℂ)) = q from funext fun ξ => (hq ξ).symm] at hF
  have hlocal : LocallyIntegrable (fun ξ => besselPartialDerivativeSymbol i ξ • (𝓕 u) ξ) volume := by
    intro x
    let K := Metric.closedBall x 1
    have hK : IsCompact K := isCompact_closedBall x 1
    have hU := ((Lp.memLp (𝓕 u : L² F)).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_besselPartialDerivativeSymbol i).continuousOn
    refine ⟨K, Metric.closedBall_mem_nhds x zero_lt_one,
      hU.bdd_smul M (continuous_besselPartialDerivativeSymbol i).aestronglyMeasurable ?_⟩
    exact (ae_restrict_iff' hK.isClosed.measurableSet).2 (Eventually.of_forall hM)
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 v : L² F)).locallyIntegrable (by norm_num)) hlocal
  intro p hp hpc
  let φ := (hpc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hp)
  have ht := congrArg (fun w : 𝓢'(V, F) => w φ) hF
  change Lp.toTemperedDistribution (𝓕 v) φ =
    (2 * Real.pi * Complex.I : ℂ) •
      TemperedDistribution.smulLeftCLM F q (Lp.toTemperedDistribution (𝓕 u)) φ at ht
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply q.hasTemperateGrowth,
    ← integral_smul] at ht
  refine ht.trans (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
  change (2 * Real.pi * Complex.I : ℂ) • ((q ξ * (p ξ : ℂ)) • (𝓕 u) ξ) =
    p ξ • (besselPartialDerivativeSymbol i ξ • (𝓕 u) ξ)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), hq, besselPartialDerivativeSymbol]
  let s : ℂ := 2 * Real.pi * Complex.I
  let a : ℂ := ⟪ξ, cartesianBasis i⟫_ℝ
  let r : ℂ := p ξ
  let w : F := (𝓕 u : L² F) ξ
  change s • ((a * r) • w) = r • ((s * a) • w)
  rw [smul_smul, smul_smul]
  exact congrArg (fun b : ℂ => b • w) (by ring)

private theorem coeFn_besselFluxDivergence (σ : ℝ) (hσ : 1 ≤ σ) (q : Fin 3 → L² F) :
    (besselFluxDivergence σ hσ q : V → F) =ᵐ[volume] fun ξ =>
      ∑ i : Fin 3, ((annularSobolevWeight (-σ) ξ : ℂ) * besselPartialDerivativeSymbol i ξ) • (𝓕 (q i)) ξ := by
  rw [besselFluxDivergence_apply]
  simp only [Fin.sum_univ_three]
  let T (i : Fin 3) := besselFluxDerivative σ hσ i (q i)
  filter_upwards [Lp.coeFn_add (T 0 + T 1) (T 2), Lp.coeFn_add (T 0) (T 1),
    coeFn_besselFluxDerivative σ hσ 0 (q 0), coeFn_besselFluxDerivative σ hσ 1 (q 1),
    coeFn_besselFluxDerivative σ hσ 2 (q 2)] with ξ h012 h01 h0 h1 h2
  rw [h012]
  change (T 0 + T 1) ξ + T 2 ξ = _
  rw [h01, Pi.add_apply, h0, h1, h2]

/-- The order-one Fourier Sobolev coordinate formed from an `L²` field
    and its three distributional derivative rows. -/
noncomputable def orderOneBesselCoordinate (u : L² F) (q : Fin 3 → L² F) : L² F :=
  besselSnapshotLinear 1 zero_le_one u - ((2 * Real.pi) ^ 2)⁻¹ • besselFluxDivergence 1 le_rfl q

private theorem sum_sq_cartesianPairing (ξ : V) :
    (∑ i : Fin 3, ⟪ξ, cartesianBasis i⟫_ℝ ^ 2) = ‖ξ‖ ^ 2 := by
  have hi (i : Fin 3) : ⟪ξ, cartesianBasis i⟫_ℝ = ξ.ofLp i :=
    (real_inner_comm _ _).trans (((cartesianBasis).repr_apply_apply ξ i).symm.trans
      (EuclideanSpace.basisFun_repr (Fin 3) ℝ ξ i))
  rw [EuclideanSpace.norm_sq_eq]
  simp only [hi, Real.norm_eq_abs, sq_abs]

private theorem annularSobolevWeight_two (ξ : V) :
    annularSobolevWeight 2 ξ = 1 + ‖ξ‖ ^ 2 := by
  unfold annularSobolevWeight
  norm_num

/-- The divergence of the weak gradient supplies the second-order
    part of the order-one coordinate. -/
theorem represents_orderOneBesselCoordinate (u : L² F) (q : Fin 3 → L² F)
    (hq : ∀ i, LineDeriv.lineDerivOp (cartesianBasis i) (Lp.toTemperedDistribution u) =
      Lp.toTemperedDistribution (q i)) :
    RepresentsFourierSobolev 1 u (orderOneBesselCoordinate u q) := by
  let c : ℝ := (2 * Real.pi) ^ 2
  let J := besselSnapshotLinear 1 zero_le_one u
  let T := besselFluxDivergence 1 le_rfl q
  have ha : ∀ᵐ ξ ∂volume, ∀ i,
      (𝓕 (q i) : L² F) ξ = besselPartialDerivativeSymbol i ξ • (𝓕 u) ξ :=
    ae_all_iff.mpr fun i => ae_fourier_weakPartial u (q i) i (hq i)
  filter_upwards [Lp.coeFn_sub J (c⁻¹ • T), Lp.coeFn_smul c⁻¹ T,
    represents_negativeBesselSnapshot 1 zero_le_one u, coeFn_besselFluxDivergence 1 le_rfl q, ha] with
    ξ hsub hsmul hJ hT hqξ
  let w := annularSobolevWeight (-1) ξ
  let v : F := (𝓕 u : L² F) ξ
  change (J - c⁻¹ • T) ξ = annularSobolevWeight 1 ξ • v
  have hJ' : J ξ = w • v := hJ
  change T ξ = ∑ i : Fin 3, ((w : ℂ) * besselPartialDerivativeSymbol i ξ) • (𝓕 (q i) : L² F) ξ at hT
  have hdiv : T ξ = (-(w * c * ‖ξ‖ ^ 2)) • v := by
    rw [hT]
    calc
      _ = ∑ i : Fin 3, (-(w * c * ⟪ξ, cartesianBasis i⟫_ℝ ^ 2)) • v := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hqξ i, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
        congr 1
        let a : ℝ := ⟪ξ, cartesianBasis i⟫_ℝ
        change ((w : ℂ) * ((2 * Real.pi * Complex.I) * (a : ℂ))) *
            ((2 * Real.pi * Complex.I) * (a : ℂ)) = ((-(w * c * a ^ 2) : ℝ) : ℂ)
        push_cast [c]
        calc
          _ = (w : ℂ) * (2 * Real.pi : ℂ) ^ 2 * (a : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = _ := by rw [Complex.I_sq]; ring
      _ = _ := by
        rw [← Finset.sum_smul, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_sq_cartesianPairing]
  rw [hsub, Pi.sub_apply, hsmul]
  change J ξ - c⁻¹ • T ξ = _
  rw [hJ', hdiv, smul_smul, ← sub_smul]
  congr 1
  have hc : c ≠ 0 := by dsimp only [c]; positivity
  calc
    _ = w * (1 + ‖ξ‖ ^ 2) := by field_simp [hc]; ring
    _ = w * annularSobolevWeight 2 ξ := by rw [annularSobolevWeight_two]
    _ = _ := by
      dsimp only [w]
      rw [← annularSobolevWeight_add, show (-1 : ℝ) + 2 = 1 by norm_num]

/-- Square-integrable velocities and derivative rows give the
    square-integrable time field of positive Sobolev coordinates. -/
theorem memLp_orderOneBesselCoordinate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → L² F} {q : X → Fin 3 → L² F} (hu : MemLp u 2 μ) (hq : MemLp q 2 μ) :
    MemLp (fun t => orderOneBesselCoordinate (u t) (q t)) 2 μ := by
  exact (hu.continuousLinearMap_comp (besselSnapshotLinear 1 zero_le_one)).sub
    ((hq.continuousLinearMap_comp (besselFluxDivergence 1 le_rfl)).const_smul (((2 * Real.pi) ^ 2)⁻¹ : ℝ))

/-- The squared norm of the order-one coordinate is the velocity norm
    squared plus the Fourier-normalized squared gradient norm. -/
theorem norm_sq_orderOneBesselCoordinate (u : L² F) (q : Fin 3 → L² F)
    (hq : ∀ i, LineDeriv.lineDerivOp (cartesianBasis i) (Lp.toTemperedDistribution u) =
      Lp.toTemperedDistribution (q i)) :
    ‖orderOneBesselCoordinate u q‖ ^ 2 =
      ‖u‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin 3, ‖q i‖ ^ 2 := by
  let c : ℝ := (2 * Real.pi) ^ 2
  let z := orderOneBesselCoordinate u q
  let U : L² F := 𝓕 u
  let Q (i : Fin 3) : L² F := 𝓕 (q i)
  have hc : c ≠ 0 := by dsimp only [c]; positivity
  have ha : ∀ᵐ ξ ∂volume, ∀ i, Q i ξ = besselPartialDerivativeSymbol i ξ • U ξ :=
    ae_all_iff.mpr fun i => ae_fourier_weakPartial u (q i) i (hq i)
  have henergy : ∀ᵐ ξ ∂volume,
      ‖z ξ‖ ^ 2 = ‖U ξ‖ ^ 2 + c⁻¹ * ∑ i : Fin 3, ‖Q i ξ‖ ^ 2 := by
    filter_upwards [represents_orderOneBesselCoordinate u q hq, ha] with ξ hz hg
    have hsum : (∑ i : Fin 3, ‖Q i ξ‖ ^ 2) = c * ‖U ξ‖ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [← sum_sq_cartesianPairing, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hg i, besselPartialDerivativeSymbol, norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_real]
      norm_num only [Complex.norm_ofNat]
      simp only [mul_pow, Real.norm_eq_abs, sq_abs, c]
      ring
    change z ξ = annularSobolevWeight 1 ξ • U ξ at hz
    rw [hz, norm_smul, Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le, mul_pow, hsum,
      pow_two (annularSobolevWeight 1 ξ), ← annularSobolevWeight_add, show (1 : ℝ) + 1 = 2 by norm_num,
      annularSobolevWeight_two]
    field_simp [hc]
  have hI (v : L² F) : Integrable (fun ξ => ‖v ξ‖ ^ 2) (volume : Measure V) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hsum : Integrable (fun ξ => ∑ i : Fin 3, ‖Q i ξ‖ ^ 2) (volume : Measure V) :=
    integrable_finset_sum _ fun i _ => hI (Q i)
  calc
    ‖z‖ ^ 2 = ∫ ξ, ‖z ξ‖ ^ 2 := (integral_sq_norm_lp_eq z).symm
    _ = ∫ ξ, ‖U ξ‖ ^ 2 + c⁻¹ * ∑ i : Fin 3, ‖Q i ξ‖ ^ 2 := integral_congr_ae henergy
    _ = _ := by
      rw [integral_add (hI U) (hsum.const_mul c⁻¹), integral_const_mul,
        integral_finset_sum _ (fun i _ => hI (Q i)), integral_sq_norm_lp_eq]
      simp only [integral_sq_norm_lp_eq, U, Q, Lp.norm_fourier_eq, c]

end NavierStokes
