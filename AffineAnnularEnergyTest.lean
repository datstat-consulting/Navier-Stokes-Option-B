import AffineResidualBridge

/-!
# Energy tests from spatially localized annular fields

Bessel weights are bounded on the compact Fourier band. The spatial
cutoff then acts on the positive Bessel coordinate, with the radius
bound from the localized Sobolev estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L²" F:max => Lp F 2 vol

section Band

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [IsScalarTower ℝ ℂ F]

private theorem exists_band_fourierSobolevOperator {K : Set V} (hK : IsCompact K) (k : ℝ) :
    ∃ C ≥ (0 : ℝ), ∃ B : L² F →L[ℝ] L² F, ‖B‖ ≤ C ∧
      ∀ u : L² F, (∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u) ξ = 0) →
        RepresentsFourierSobolev k u (B u) := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (continuous_annularSobolevWeight k).continuousOn
  let C := max 0 D
  have hC : 0 ≤ C := le_max_left _ _
  let p := K.indicator (annularSobolevWeight k)
  let W (ξ : V) := p ξ • ContinuousLinearMap.id ℝ F
  have hp : Measurable p :=
    (continuous_annularSobolevWeight k).measurable.indicator hK.isClosed.measurableSet
  have hW : AEStronglyMeasurable W vol := hp.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hb : ∀ᵐ ξ ∂vol, ‖W ξ‖ ≤ C := by
    refine Eventually.of_forall fun ξ => ?_
    have hmul : ‖W ξ‖ ≤ ‖p ξ‖ := by
      rw [show W ξ = p ξ • ContinuousLinearMap.id ℝ F from rfl, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
    refine hmul.trans ?_
    by_cases hx : ξ ∈ K
    · rw [show p ξ = annularSobolevWeight k ξ from indicator_of_mem hx _]
      exact (hD ξ hx).trans (le_max_right _ _)
    · rw [show p ξ = 0 from indicator_of_notMem hx _, norm_zero]
      exact hC
  let M := pointwiseL2Operator W hW hC hb
  let T := (Lp.fourierTransformₗᵢ V F).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let B := M.comp T
  have hM : ‖M‖ ≤ C := norm_pointwiseL2Operator_le hW hC hb
  have hB : ‖B‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro u
    have h := M.le_of_opNorm_le hM (T u)
    simpa only [B, ContinuousLinearMap.comp_apply, show ‖T u‖ = ‖u‖ from Lp.norm_fourier_eq u] using h
  refine ⟨C, hC, B, hB, fun u hsupp => ?_⟩
  filter_upwards [coeFn_pointwiseL2Operator hW hC hb (T u), hsupp] with ξ hξ hzero
  change M (T u) ξ = annularSobolevWeight k ξ • (𝓕 u) ξ
  rw [hξ]
  change p ξ • (𝓕 u) ξ = annularSobolevWeight k ξ • (𝓕 u) ξ
  by_cases hx : ξ ∈ K
  · rw [show p ξ = annularSobolevWeight k ξ from indicator_of_mem hx _]
  · rw [hzero hx, smul_zero, smul_zero]

/-- A Fourier band supplies every nonnegative Sobolev order of its
    spatially localized velocity. The bound is uniform in the cutoff radius. -/
theorem exists_spatiallyLocalizedBand_fourierSobolevOperator
    {K : Set V} (hK : IsCompact K) (χ : 𝓢(V, ℂ)) {k : ℝ} (hk : 0 ≤ k) :
    ∃ C ≥ (0 : ℝ), ∀ R (hR : 1 ≤ R), ∃ B : L² F →L[ℝ] L² F, ‖B‖ ≤ C ∧
      ∀ u : L² F, (∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u) ξ = 0) →
        RepresentsFourierSobolev k
          (schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') u) (B u) := by
  obtain ⟨C₀, hC₀, W, hW, hWrep⟩ := exists_band_fourierSobolevOperator (F := F) hK k
  obtain ⟨C₁, hC₁, hcut⟩ := exists_dilatedCutoff_fourierSobolevOperator (F := F) χ k hk
  refine ⟨C₁ * C₀, mul_nonneg hC₁ hC₀, fun R hR => ?_⟩
  obtain ⟨Z, hZ, hZrep⟩ := hcut R hR
  exact ⟨Z.comp W, (ContinuousLinearMap.opNorm_comp_le Z W).trans
    (mul_le_mul hZ hW (norm_nonneg _) hC₁), fun u hu => hZrep u (W u) (hWrep u hu)⟩

set_option maxHeartbeats 1450000 in
/-- For one finite prefix, its common compact Fourier band gives a
    positive Sobolev coordinate of the actual localized metric test.
    The constant may depend on that band. -/
theorem exists_memLp_affineLocalizedEnergyVelocity_coordinate_of_band
    {K : Set V} (hK : IsCompact K) (χ : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∃ B : L² F →L[ℝ] L² F,
      ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] (A : ℝ → F →L[ℂ] F) (u : ℝ → L² F),
        AEStronglyMeasurable A μ → AEStronglyMeasurable u μ →
        (∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (u t)) ξ = 0) →
        ∀ {D E : ℝ}, 0 ≤ D → (∀ᵐ t ∂μ, ‖A t‖ ≤ D) → (∀ᵐ t ∂μ, ‖u t‖ ≤ E) →
        let z (t : ℝ) := B ((A t).compLpL 2 vol (u t))
        (∀ᵐ t ∂μ, RepresentsFourierSobolev s
          (affineLocalizedEnergyVelocity χ R (zero_lt_one.trans_le hR).ne' (A t) (u t)) (z t)) ∧
        MemLp z 4 μ ∧ (∀ᵐ t ∂μ, ‖z t‖ ≤ C * D * E) := by
  obtain ⟨C₀, hC₀, W, hW, hWrep⟩ := exists_band_fourierSobolevOperator (F := F) hK s
  obtain ⟨C₁, hC₁, hcut⟩ := exists_dilatedCutoff_fourierSobolevOperator (F := F) χ s hs
  obtain ⟨Z, hZ, hZrep⟩ := hcut R hR
  let B := Z.comp (Z.comp W)
  let C := C₁ * (C₁ * C₀)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hB : ‖B‖ ≤ C := by
    have hzW : ‖Z.comp W‖ ≤ C₁ * C₀ := (ContinuousLinearMap.opNorm_comp_le Z W).trans
      (mul_le_mul hZ hW (norm_nonneg _) hC₁)
    exact (ContinuousLinearMap.opNorm_comp_le Z (Z.comp W)).trans
      (mul_le_mul hZ hzW (norm_nonneg _) hC₁)
  refine ⟨C, hC, B, ?_⟩
  intro μ _ A u hA hu hBand D E hD hAb hUb z
  let v (t : ℝ) := (A t).compLpL 2 vol (u t)
  have hvBand : ∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (v t)) ξ = 0 := hBand.mono fun t ht => by
    rw [show 𝓕 (v t) = (A t).compLpL 2 vol (𝓕 (u t)) from fourier_compLpL_affineCoefficient (A t) (u t)]
    filter_upwards [ht, (A t).coeFn_compLpL (𝓕 (u t) : L² F)] with ξ hξ hApp hOut
    rw [hApp, hξ hOut, map_zero]
  have hRep : ∀ᵐ t ∂μ, RepresentsFourierSobolev s
      (affineLocalizedEnergyVelocity χ R (zero_lt_one.trans_le hR).ne' (A t) (u t)) (z t) :=
    hvBand.mono fun t ht => hZrep _ _ (hZrep _ _ (hWrep (v t) ht))
  have hZmeas : AEStronglyMeasurable z μ :=
    B.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_affineCoefficientLp hA hu)
  have hZb : ∀ᵐ t ∂μ, ‖z t‖ ≤ C * D * E := by
    filter_upwards [hAb, hUb] with t ha ht
    calc
      _ ≤ C * ‖v t‖ := B.le_of_opNorm_le hB _
      _ ≤ C * (D * E) := mul_le_mul_of_nonneg_left ((norm_affineCoefficientLp_le (A t) (u t)).trans
        (mul_le_mul ha ht (norm_nonneg _) hD)) hC
      _ = _ := by ring
  exact ⟨hRep, MemLp.of_bound hZmeas _ hZb, hZb⟩

/-- A smooth annular Fourier multiplier evaluated in the physical coordinates. -/
noncomputable def affineAnnularVelocity (p : 𝓢(V, ℂ)) (u : L² F) : L² F :=
  𝓕⁻ (schwartzCutoffL2 p (𝓕 u))

omit [IsScalarTower ℝ ℂ F] in
theorem continuous_affineAnnularVelocity (p : 𝓢(V, ℂ)) : Continuous (affineAnnularVelocity (F := F) p) :=
  (Lp.fourierTransformₗᵢ V F).symm.continuous.comp
    ((schwartzCutoffL2CLM (F := F) p).continuous.comp (Lp.fourierTransformₗᵢ V F).continuous)

omit [IsScalarTower ℝ ℂ F] in
theorem norm_affineAnnularVelocity_le (p : 𝓢(V, ℂ)) (u : L² F) :
    ‖affineAnnularVelocity p u‖ ≤ SchwartzMap.seminorm ℂ 0 0 p * ‖u‖ := by
  change ‖(Lp.fourierTransformₗᵢ V F).symm (schwartzCutoffL2 p (𝓕 u))‖ ≤ _
  rw [(Lp.fourierTransformₗᵢ V F).symm.norm_map]
  simpa only [Lp.norm_fourier_eq] using norm_schwartzCutoffL2_le p (𝓕 u)

/-- A frequency cutoff multiplies the weighted Fourier coordinate by
    the same symbol at every Sobolev order. -/
theorem RepresentsFourierSobolev.affineAnnularVelocity {s : ℝ} {u z : L² F}
    (hz : RepresentsFourierSobolev s u z) (p : 𝓢(V, ℂ)) :
    RepresentsFourierSobolev s (NavierStokes.affineAnnularVelocity p u) (schwartzCutoffL2 p z) := by
  have hF : (𝓕 (NavierStokes.affineAnnularVelocity p u) : L² F) = schwartzCutoffL2 p (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V F).apply_symm_apply _
  change ∀ᵐ ξ ∂vol, schwartzCutoffL2 p z ξ =
    annularSobolevWeight s ξ • (𝓕 (NavierStokes.affineAnnularVelocity p u)) ξ
  rw [hF]
  filter_upwards [coeFn_schwartzCutoffL2 p z, coeFn_schwartzCutoffL2 p (𝓕 u), hz] with ξ h₁ h₂ hξ
  rw [h₁, h₂, hξ]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact smul_comm _ _ _

omit [CompleteSpace F] in
/-- On a compact Fourier band the difference between two Sobolev
    orders gives a bounded multiplier, with a common bound for the band. -/
theorem exists_annularSobolevReweightOperator {K : Set V} (hK : IsCompact K) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : 𝓢(V, ℂ)), (∀ ξ ∉ K, p ξ = 0) →
      ∃ A : L² F →L[ℝ] L² F, ‖A‖ ≤ C * SchwartzMap.seminorm ℂ 0 0 p ∧
        ∀ z : L² F, (A z : V → F) =ᵐ[vol] fun ξ => ((annularSobolevWeight s ξ : ℂ) * p ξ) • z ξ := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (continuous_annularSobolevWeight s).continuousOn
  let C := max 0 D
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun p hp => ?_⟩
  let c (ξ : V) := (annularSobolevWeight s ξ : ℂ) * p ξ
  let M (ξ : V) := ContinuousLinearMap.lsmul ℝ ℂ (E := F) (c ξ)
  let P := SchwartzMap.seminorm ℂ 0 0 p
  have hP : 0 ≤ P := apply_nonneg _ _
  have hc : Continuous c := (Complex.continuous_ofReal.comp (continuous_annularSobolevWeight s)).mul p.continuous
  have hM : AEStronglyMeasurable M vol :=
    ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).continuous.comp hc).aestronglyMeasurable
  have hb : ∀ᵐ ξ ∂vol, ‖M ξ‖ ≤ C * P := Eventually.of_forall fun ξ => by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hP)
    intro z
    change ‖c ξ • z‖ ≤ _
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hξ : ξ ∈ K
    · have hW : annularSobolevWeight s ξ ≤ C :=
        (Real.le_norm_self _).trans ((hD ξ hξ).trans (le_max_right _ _))
      rw [show c ξ = (annularSobolevWeight s ξ : ℂ) * p ξ from rfl, norm_mul,
        Complex.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
      exact mul_le_mul hW (SchwartzMap.norm_le_seminorm ℂ p ξ) (norm_nonneg _) hC
    · rw [show c ξ = 0 by simp only [c, hp ξ hξ, mul_zero], norm_zero]
      exact mul_nonneg hC hP
  exact ⟨pointwiseL2Operator M hM (mul_nonneg hC hP) hb, norm_pointwiseL2Operator_le hM _ hb,
    fun z => coeFn_pointwiseL2Operator hM _ hb z⟩

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem memLp_eLpNorm_schwartzCutoffL2_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : ℝ≥0∞} (p : 𝓢(V, ℂ)) {P : ℝ} (hP : 0 ≤ P)
    (hp : SchwartzMap.seminorm ℂ 0 0 p ≤ P) {u : X → L² F} (hu : MemLp u q μ) :
    let v (t : X) := schwartzCutoffL2 p (u t)
    MemLp v q μ ∧ eLpNorm v q μ ≤ ENNReal.ofReal P * eLpNorm u q μ := by
  intro v
  have hv : AEStronglyMeasurable v μ :=
    (schwartzCutoffL2CLM p).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hb : ∀ᵐ t ∂μ, ‖v t‖ ≤ ‖(P • u) t‖ := Eventually.of_forall fun t => by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hP]
    exact (norm_schwartzCutoffL2_le p (u t)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  refine ⟨(hu.const_smul P).of_le hv hb, ?_⟩
  have h := eLpNorm_mono_ae (p := q) hb
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hP] at h

omit [IsScalarTower ℝ ℂ F] in
theorem ae_fourier_affineAnnularVelocity_zero_off {K : Set V} (p : 𝓢(V, ℂ))
    (hp : ∀ ξ ∉ K, p ξ = 0) (u : L² F) :
    ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (affineAnnularVelocity p u)) ξ = 0 := by
  have h : (𝓕 (affineAnnularVelocity p u) : L² F) = schwartzCutoffL2 p (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V F).apply_symm_apply _
  rw [h]
  filter_upwards [coeFn_schwartzCutoffL2 p (𝓕 u)] with ξ hξ hout
  rw [hξ, hp ξ hout, zero_smul]

/-- The localized Fourier coordinates inherit the time norm of the
    pre-cutoff annular velocity, uniformly in the radii of localization. -/
theorem exists_memLp_spatiallyLocalizedBand_fourierSobolevCoordinate
    {K : Set V} (hK : IsCompact K) (χ : 𝓢(V, ℂ)) {k : ℝ} (hk : 0 ≤ k)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℝ≥0∞}
    {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n) {w : ℕ → X → L² F}
    (hw : ∀ n, MemLp (w n) q μ)
    (hband : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (w n t)) ξ = 0) :
    ∃ C ≥ (0 : ℝ), ∃ z : ℕ → X → L² F,
      (∀ n, MemLp (z n) q μ ∧ eLpNorm (z n) q μ ≤ ENNReal.ofReal C * eLpNorm (w n) q μ) ∧
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev k
        (schwartzCutoffL2 (dilatedSpatialCutoff χ (R n) (zero_lt_one.trans_le (hR n)).ne') (w n t))
        (z n t)) := by
  obtain ⟨C, hC, h⟩ := exists_spatiallyLocalizedBand_fourierSobolevOperator (F := F) hK χ hk
  choose B hB hrep using fun n => h (R n) (hR n)
  let z (n : ℕ) (t : X) := B n (w n t)
  refine ⟨C, hC, z, ?_, fun n => (hband n).mono fun t ht => hrep n (w n t) ht⟩
  intro n
  have hz : AEStronglyMeasurable (z n) μ :=
    (B n).continuous.comp_aestronglyMeasurable (hw n).aestronglyMeasurable
  have hb : ∀ᵐ t ∂μ, ‖z n t‖ ≤ ‖(C • w n) t‖ := by
    refine Eventually.of_forall fun t => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
    exact (B n).le_of_opNorm_le (hB n) (w n t)
  refine ⟨((hw n).const_smul C).of_le hz hb, ?_⟩
  have hnorm := eLpNorm_mono_ae (p := q) hb
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC] at hnorm

/-- For a spatially localized band with bounded pre-cutoff energy,
    construct the metric energy test and pass a vanishing residual to
    its time-integrated work. -/
theorem exists_localizedEnergyTest_of_spatiallyLocalizedBand_residual_zero
    {K : Set V} (hK : IsCompact K) (χ : 𝓢(V, ℂ))
    {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n)
    (χE : 𝓢(V, ℂ)) {Rₑ : ℝ} (hRₑ : 1 ≤ Rₑ) {s : ℝ} (hs : 0 ≤ s)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w d : ℕ → X → L² F} {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hwBound : ∀ n, ∀ᵐ t ∂μ, ‖w n t‖ ≤ M)
    (hband : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (w n t)) ξ = 0)
    {gInv : ℕ → X → F →L[ℂ] F}
    (hgInv : ∀ n, AEStronglyMeasurable (gInv n) μ) (hgInvBound : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ D)
    (hd : ∀ n, MemLp (d n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    let u (n : ℕ) (t : X) := schwartzCutoffL2
      (dilatedSpatialCutoff χ (R n) (zero_lt_one.trans_le (hR n)).ne') (w n t)
    ∃ test : ℕ → X → L² F,
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s
        (affineLocalizedEnergyVelocity χE Rₑ (zero_lt_one.trans_le hRₑ).ne' (gInv n t) (u n t))
        (test n t)) ∧
      Tendsto (fun n => ∫ t, (⟪d n t, test n t⟫_ℂ).re ∂μ) atTop (𝓝 0) := by
  intro u
  let b : X → ℝ := fun _ => M
  have hb : MemLp b 2 μ := memLp_const M
  have hwp (n : ℕ) : ∀ᵐ t ∂μ, ‖w n t‖ ≤ ‖b t‖ := (hwBound n).mono fun t ht => by
    simpa only [b, Real.norm_of_nonneg hM] using ht
  have hwLp (n : ℕ) : MemLp (w n) 2 μ := hb.of_le (hw n) (hwp n)
  obtain ⟨C, hC, z, hz, hrep⟩ := exists_memLp_spatiallyLocalizedBand_fourierSobolevCoordinate
    hK χ (k := 2 * s) (mul_nonneg (by norm_num) hs) hR hwLp hband
  have hzBound : ∀ᶠ n in atTop, (eLpNorm (z n) 2 μ).toReal ≤ C * (eLpNorm b 2 μ).toReal := by
    refine Eventually.of_forall fun n => ?_
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.eLpNorm_lt_top.ne)
      ((hz n).2.trans (mul_le_mul_right (eLpNorm_mono_ae (p := 2) (hwp n)) _))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h
  let Cχ := SchwartzMap.seminorm ℂ 0 0 χ
  have hCχ : 0 ≤ Cχ := apply_nonneg _ _
  have hu (n : ℕ) : ∀ᵐ t ∂μ, ‖u n t‖ ≤ Cχ * M :=
    (hwBound n).mono fun t ht =>
      (norm_dilatedSpatialCutoffL2_le χ (R n) (zero_lt_one.trans_le (hR n)).ne' _).trans
        (mul_le_mul_of_nonneg_left ht hCχ)
  exact exists_localizedEnergyTest_realSobolevResidualPairing_zero χE hRₑ hs le_rfl
    (mul_nonneg hCχ hM) hD hu hgInv hgInvBound (fun n => (hz n).1) hrep hzBound hd hlim

/-- The tested velocity is formed by the annular Fourier multiplier
    followed by the spatial cutoff. A uniform energy bound for its
    unfiltered input supplies the localized test's Sobolev control. -/
theorem exists_localizedEnergyTest_of_annularCutoff_residual_zero
    {K : Set V} (hK : IsCompact K) (p : ℕ → 𝓢(V, ℂ))
    (hp : ∀ n ξ, ξ ∉ K → p n ξ = 0) {P : ℝ} (hP : 0 ≤ P)
    (hpBound : ∀ n, SchwartzMap.seminorm ℂ 0 0 (p n) ≤ P)
    (χ : 𝓢(V, ℂ)) {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n)
    (χE : 𝓢(V, ℂ)) {Rₑ : ℝ} (hRₑ : 1 ≤ Rₑ) {s : ℝ} (hs : 0 ≤ s)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u d : ℕ → X → L² F} {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (huBound : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ M)
    {gInv : ℕ → X → F →L[ℂ] F}
    (hgInv : ∀ n, AEStronglyMeasurable (gInv n) μ) (hgInvBound : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ D)
    (hd : ∀ n, MemLp (d n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    let z (n : ℕ) (t : X) := schwartzCutoffL2
      (dilatedSpatialCutoff χ (R n) (zero_lt_one.trans_le (hR n)).ne') (affineAnnularVelocity (p n) (u n t))
    ∃ test : ℕ → X → L² F,
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s
        (affineLocalizedEnergyVelocity χE Rₑ (zero_lt_one.trans_le hRₑ).ne' (gInv n t) (z n t))
        (test n t)) ∧
      Tendsto (fun n => ∫ t, (⟪d n t, test n t⟫_ℂ).re ∂μ) atTop (𝓝 0) := by
  let w (n : ℕ) (t : X) := affineAnnularVelocity (p n) (u n t)
  have hw (n : ℕ) : AEStronglyMeasurable (w n) μ :=
    (continuous_affineAnnularVelocity (p n)).comp_aestronglyMeasurable (hu n)
  have hwBound (n : ℕ) : ∀ᵐ t ∂μ, ‖w n t‖ ≤ P * M := (huBound n).mono fun t ht =>
    (norm_affineAnnularVelocity_le (p n) (u n t)).trans (mul_le_mul (hpBound n) ht (norm_nonneg _) hP)
  exact exists_localizedEnergyTest_of_spatiallyLocalizedBand_residual_zero hK χ hR χE hRₑ hs
    (mul_nonneg hP hM) hD hw hwBound
    (fun n => Eventually.of_forall fun t => ae_fourier_affineAnnularVelocity_zero_off (p n) (hp n) (u n t))
    hgInv hgInvBound hd hlim

set_option maxHeartbeats 650000 in
/-- The same outer annular cutoff can act on the residual and on the
    receiver. Compact frequency support supplies the receiver Sobolev
    bound and the filtered residual remains small in its time norm. -/
theorem integrable_and_tendsto_annularCoreEnergyWork_zero
    {K : Set V} (hK : IsCompact K) (p : ℕ → 𝓢(V, ℂ))
    (hp : ∀ n ξ, ξ ∉ K → p n ξ = 0) {P : ℝ} (hP : 0 ≤ P)
    (hpBound : ∀ n, SchwartzMap.seminorm ℂ 0 0 (p n) ≤ P)
    (χ : 𝓢(V, ℂ)) {R : ℝ} (hR : 1 ≤ R) {s : ℝ} (hs : 0 ≤ s)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w r d : ℕ → X → L² F} {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hwBound : ∀ n, ∀ᵐ t ∂μ, ‖w n t‖ ≤ M)
    {gInv : ℕ → X → F →L[ℂ] F}
    (hgInv : ∀ n, AEStronglyMeasurable (gInv n) μ) (hgInvBound : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ D)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t))
    (hd : ∀ n, MemLp (d n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    let Y (n : ℕ) (t : X) := affineAnnularVelocity (p n) (w n t)
    let dCore (n : ℕ) (t : X) := schwartzCutoffL2 (p n) (d n t)
    let work (n : ℕ) (t : X) := (⟪affineAnnularVelocity (p n) (r n t),
      affineLocalizedEnergyVelocity χ R (zero_lt_one.trans_le hR).ne' (gInv n t) (Y n t)⟫_ℂ).re
    (∀ n, MemLp (dCore n) (4 / 3) μ) ∧
      Tendsto (fun n => (eLpNorm (dCore n) (4 / 3) μ).toReal) atTop (𝓝 0) ∧
      (∀ n, Integrable (work n) μ) ∧ Tendsto (fun n => ∫ t, work n t ∂μ) atTop (𝓝 0) := by
  intro Y dCore work
  obtain ⟨C, hC, B, hB, hBrep⟩ := exists_band_fourierSobolevOperator (F := F) hK (2 * s)
  let z (n : ℕ) (t : X) := B (Y n t)
  have hY (n : ℕ) : ∀ᵐ t ∂μ, ‖Y n t‖ ≤ P * M := (hwBound n).mono fun t ht =>
    (norm_affineAnnularVelocity_le (p n) (w n t)).trans (mul_le_mul (hpBound n) ht (norm_nonneg _) hP)
  have hzRep (n : ℕ) : ∀ᵐ t ∂μ, RepresentsFourierSobolev (2 * s) (Y n t) (z n t) :=
    Eventually.of_forall fun t => hBrep _ (ae_fourier_affineAnnularVelocity_zero_off (p n) (hp n) (w n t))
  let b : X → ℝ := fun _ => C * (P * M)
  have hb : MemLp b 2 μ := memLp_const _
  have hzb (n : ℕ) : ∀ᵐ t ∂μ, ‖z n t‖ ≤ ‖b t‖ := (hY n).mono fun t ht => by
    rw [show ‖b t‖ = C * (P * M) from Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg hP hM))]
    exact (B.le_of_opNorm_le hB (Y n t)).trans (mul_le_mul_of_nonneg_left ht hC)
  have hzLp (n : ℕ) : MemLp (z n) 2 μ :=
    hb.of_le (B.continuous.comp_aestronglyMeasurable
      ((continuous_affineAnnularVelocity (p n)).comp_aestronglyMeasurable (hw n))) (hzb n)
  have hzBound : ∀ᶠ n in atTop, (eLpNorm (z n) 2 μ).toReal ≤ (eLpNorm b 2 μ).toReal :=
    Eventually.of_forall fun n => ENNReal.toReal_mono hb.eLpNorm_lt_top.ne (eLpNorm_mono_ae (hzb n))
  have hdCore (n : ℕ) : MemLp (dCore n) (4 / 3) μ ∧
      eLpNorm (dCore n) (4 / 3) μ ≤ ENNReal.ofReal P * eLpNorm (d n) (4 / 3) μ :=
    memLp_eLpNorm_schwartzCutoffL2_le (p n) hP (hpBound n) (hd n)
  have hCoreLim : Tendsto (fun n => (eLpNorm (dCore n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (Eventually.of_forall fun n => ?_) (by simpa only [mul_zero] using hlim.const_mul P)
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hd n).eLpNorm_lt_top.ne)
      (hdCore n).2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hP] at h
  exact ⟨fun n => (hdCore n).1, hCoreLim,
    integrable_and_tendsto_affineLocalizedEnergy_innerResidual_zero χ hR hs le_rfl
      (mul_nonneg hP hM) hD hY hgInv hgInvBound hzLp hzRep hzBound
      (fun n => (hrep n).mono fun t ht => ht.affineAnnularVelocity (p n)) (fun n => (hdCore n).1) hCoreLim⟩

end Band

end NavierStokes
