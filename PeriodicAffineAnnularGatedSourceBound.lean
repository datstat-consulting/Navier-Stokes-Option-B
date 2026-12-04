import PeriodicRecordedAffineAnnularOwnedHighSource
import PeriodicAffineOutputGatedSource
import AffineCutoffAdjointDerivativeEnergy

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A positive proportional floor on the retained output removes the
    low-frequency part of the inverse-frequency sampling estimate. -/
theorem sum_inv_frequency_affineScalarFourierTest_le_of_annularFloor
    {scale lo : ℝ} (hscale : 0 < scale) (hlo : 0 < lo)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hcell : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (O : Finset WaveVector) (hO : ∀ q ∈ O, lo * scale ≤ frequencyMagnitude q) :
    (∑ q ∈ O, ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F q‖ ^ 2 /
      frequencyMagnitude q) ≤ (scale ^ 2 / lo) * ∫ y, ‖F y‖ ^ 2 := by
  let c (q : WaveVector) := ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F q‖ ^ 2
  have hLoScale : 0 < lo * scale := mul_pos hlo hscale
  calc
    _ ≤ ∑ q ∈ O, c q / (lo * scale) := Finset.sum_le_sum fun q hq =>
      div_le_div_of_nonneg_left (sq_nonneg _) hLoScale (hO q hq)
    _ = (∑ q ∈ O, c q) / (lo * scale) := (Finset.sum_div _ _ _).symm
    _ ≤ (scale ^ 3 * ∫ y, ‖F y‖ ^ 2) / (lo * scale) :=
      div_le_div_of_nonneg_right (sum_sq_affineScalarFourierTest_le hscale e hdet center corner hF hcell O)
        hLoScale.le
    _ = _ := by field_simp [hscale.ne', hlo.ne']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
/-- The exact annular source projection is bounded by the chart profile's
    L² energy on one cell. The constant is independent of the support's
    size in chart coordinates. -/
theorem norm_sq_annularOutputProjection_periodicSourceTest_le_of_profile
    {scale lo A : ℝ} (hscale : 0 < scale) (hlo : 0 < lo) (_hA : 0 ≤ A)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hcell : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (O : Finset WaveVector) (hO : ∀ q ∈ O, lo * scale ≤ frequencyMagnitude q)
    (H : PeriodicSourceIndex → ℂ) (hk : Summable (periodicSourceKernelWeight H))
    (hH : ∀ z, let q := z.1.1 + z.2.1
      ‖H z‖ ≤ A * ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F q‖) :
    ‖physicalAnnularOutputProjection O (periodicSourceTest zero_lt_one H hk)‖ ^ 2 ≤
      (360 * A ^ 2) * ((scale ^ 2 / lo) * ∫ y, ‖F y‖ ^ 2) := by
  classical
  let v (q : WaveVector) : ℝ := if q ∈ O then 1 else 0
  have hv (q : WaveVector) : v q ∈ Icc (0 : ℝ) 1 := by
    by_cases hq : q ∈ O <;> simp [v, hq]
  let G (z : PeriodicSourceIndex) : ℂ := (v (z.1.1 + z.2.1) : ℂ) * H z
  let c (q : WaveVector) : ℝ := ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F q‖
  let Z (q : WaveVector) : ℝ := if q ∈ O then c q / frequencyMagnitude q else 0
  have hω (q : WaveVector) (hq : q ∈ O) : 0 < frequencyMagnitude q :=
    (mul_pos hlo hscale).trans_le (hO q hq)
  have hZ : Summable (fun q => frequencyMagnitude q * Z q ^ 2) :=
    summable_of_ne_finset_zero (s := O) fun q hq => by simp [Z, hq]
  have hG (z : PeriodicSourceIndex) :
      ‖G z‖ ≤ A * frequencyMagnitude (z.1.1 + z.2.1) * Z (z.1.1 + z.2.1) := by
    let q := z.1.1 + z.2.1
    by_cases hq : q ∈ O
    · change ‖(v q : ℂ) * H z‖ ≤ A * frequencyMagnitude q * Z q
      rw [show v q = 1 from if_pos hq, Complex.ofReal_one, one_mul, show Z q = _ from if_pos hq]
      rw [show A * frequencyMagnitude q * (c q / frequencyMagnitude q) = A * c q by field_simp [(hω q hq).ne']]
      exact hH z
    · change ‖(v q : ℂ) * H z‖ ≤ A * frequencyMagnitude q * Z q
      simp only [show v q = 0 from if_neg hq, Complex.ofReal_zero, zero_mul, norm_zero,
        show Z q = 0 from if_neg hq, mul_zero, le_rfl]
  have hSum : (∑' q, frequencyMagnitude q * Z q ^ 2) ≤
      (scale ^ 2 / lo) * ∫ y, ‖F y‖ ^ 2 := by
    rw [tsum_eq_sum (s := O) (fun q hq => by simp [Z, hq])]
    calc
      _ = ∑ q ∈ O, c q ^ 2 / frequencyMagnitude q := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [show Z q = _ from if_pos hq]
        field_simp [(hω q hq).ne']
      _ ≤ _ := sum_inv_frequency_affineScalarFourierTest_le_of_annularFloor hscale hlo
        e hdet center corner hF hcell O hO
  obtain ⟨hGsum, hProject⟩ := physicalSourceOutputRealMultiplier_periodicSourceTest_eq v hv H hk
  have hProj : physicalAnnularOutputProjection O (periodicSourceTest zero_lt_one H hk) =
      periodicSourceTest zero_lt_one G hGsum := hProject
  rw [hProj]
  have hNorm := norm_sq_periodicSourceTest_le_tsum_output_profile zero_lt_one G Z A hZ hG
  exact (by simpa only [one_pow, mul_one] using hNorm :
    ‖periodicSourceTest zero_lt_one G hGsum‖ ^ 2 ≤
      360 * A ^ 2 * ∑' q, frequencyMagnitude q * Z q ^ 2).trans
      (mul_le_mul_of_nonneg_left hSum (by positivity))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- The hard annular projection of the original derivative-source bundle
    uses only the actual spatial derivative energy of its cutoff receiver. -/
theorem scaled_norm_sq_annularOutputProjection_affineHighDerivativeSource_le
    {scale lo E : ℝ} (hscale : 1 ≤ scale) (hlo : 0 < lo) (hE : 0 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {θ : Space → Space} (hθ : ContDiff ℝ 1 θ)
    (hcell : tsupport θ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (hGrad : Integrable (fun y => ‖fderiv ℝ θ y‖ ^ 2))
    (O : Finset WaveVector) (hO : ∀ q ∈ O, lo * scale ≤ frequencyMagnitude q)
    (S : Set WaveVector) (g : PhysicalPeriodicSource) (hg : AffineHighDerivativeSourceBundle scale e center θ S g) :
    scale ^ 2 * ‖physicalAnnularOutputProjection O g‖ ^ 2 ≤
      (81 * (360 / lo) * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2) *
        ∫ y, ‖fderiv ℝ θ y‖ ^ 2 := by
  classical
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  let B := ∫ y, ‖fderiv ℝ θ y‖ ^ 2
  let D := 360 / lo * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2
  have hB : 0 ≤ B := integral_nonneg fun y => sq_nonneg _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨hk, rfl⟩ := hg
  let I : Finset (Fin 3 × Fin 3) := Finset.univ
  let g (p : Fin 3 × Fin 3) := physicalAnnularOutputProjection O
    (periodicSourceTest zero_lt_one (affineHighDerivativeKernel scale e center θ S p.1 p.2) (hk p.1 p.2))
  have hComponent (p : Fin 3 × Fin 3) (_ : p ∈ I) : scale ^ 2 * ‖g p‖ ^ 2 ≤ D * (Real.sqrt B) ^ 2 := by
    let F := affineHighDerivativeProfile scale e θ p.1 p.2
    let H := affineHighDerivativeKernel scale e center θ S p.1 p.2
    let C := 3 * ‖scale⁻¹ • e.symm (basis p.1)‖ *
      ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis p.2)‖
    have hF : Continuous F := continuous_affineHighDerivativeProfile scale e hθ p.1 p.2
    have hFcell := (tsupport_affineHighDerivativeProfile_subset scale e θ p.1 p.2).trans hcell
    have hBound (z : PeriodicSourceIndex) :
        ‖H z‖ ≤ 1 * ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F (z.1.1 + z.2.1)‖ := by
      by_cases hz : z.1.1 ∈ S ∧ z.1.2 = p.1 ∧ z.2.2 = p.2
      · simp [H, F, affineHighDerivativeKernel, hz]
      · simp [H, affineHighDerivativeKernel, hz]
    have hBase := norm_sq_annularOutputProjection_periodicSourceTest_le_of_profile ha hlo zero_le_one
      e hdet center corner hF hFcell O hO H (hk p.1 p.2) hBound
    have hPoint (y : Space) : ‖F y‖ ^ 2 ≤ C ^ 2 * ‖fderiv ℝ θ y‖ ^ 2 := by
      have h : ‖F y‖ ≤ C * ‖fderiv ℝ θ y‖ := norm_affineHighDerivativeProfile_le scale e θ p.1 p.2 y
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hFInt : Integrable (fun y => ‖F y‖ ^ 2) := (hGrad.const_mul (C ^ 2)).mono'
      (hF.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hPoint y)
    have hEnergy : (∫ y, ‖F y‖ ^ 2) ≤ C ^ 2 * B :=
      (integral_mono hFInt (hGrad.const_mul (C ^ 2)) hPoint).trans_eq (integral_const_mul _ _)
    have hFrame : scale ^ 4 * C ^ 2 ≤ (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 :=
      affineHighDerivative_frame_factor_le hscale hE e he hei p.1 p.2
    have hBase' : ‖g p‖ ^ 2 ≤ 360 * ((scale ^ 2 / lo) * ∫ y, ‖F y‖ ^ 2) := by
      simpa only [one_pow, mul_one] using hBase
    calc
      _ ≤ scale ^ 2 * (360 * ((scale ^ 2 / lo) * ∫ y, ‖F y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hBase' (sq_nonneg _)
      _ ≤ scale ^ 2 * (360 * ((scale ^ 2 / lo) * (C ^ 2 * B))) := by gcongr
      _ = (360 / lo) * ((scale ^ 4 * C ^ 2) * B) := by ring
      _ ≤ D * (Real.sqrt B) ^ 2 := by
        rw [Real.sq_sqrt hB]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFrame hB)
          (div_nonneg (by norm_num) hlo.le)).trans_eq (by dsimp only [D]; ring)
  rw [map_sum]
  change scale ^ 2 * ‖∑ p ∈ I, g p‖ ^ 2 ≤ _
  have hSum := scaled_norm_finite_bundle_sq_le I g ha.le hD (Real.sqrt_nonneg B) hComponent
  simpa only [I, D, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul,
    Nat.cast_ofNat, Real.sq_sqrt hB, show (9 : ℝ) ^ 2 = 81 by norm_num, mul_assoc] using hSum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
/-- A smooth expanding cutoff of the actual band-limited adjoint receiver
    gives one high-source constant over every radius and annular scale. -/
theorem exists_scaledCutoffAdjoint_annularHighSourceBound
    {K : Set V} (hK : IsCompact K) {lo E : ℝ} (hlo : 0 < lo) (hE : 0 ≤ E)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχb : ∀ y, |χ y| ≤ 1)
    {D : ℝ} (hD : 0 ≤ D) (hDχ : ∀ y, ‖fderiv ℝ χ y‖ ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {scale radius : ℝ}, 1 ≤ scale → 1 ≤ radius →
      ∀ (O : Finset WaveVector), (∀ q ∈ O, lo * scale ≤ frequencyMagnitude q) →
      ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ E → ‖e.symm.toContinuousLinearMap‖ ≤ E →
        LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ center corner : Space,
      tsupport (scaledCutoff radius χ) ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ (w : Packet), w ∈ packetFourierBand K → ∀ (Ψ : V → C³),
        Continuous Ψ → Ψ =ᵐ[vol] (w : V → C³) →
      let θ (x : Space) := scaledCutoff radius χ x • complexPacketRealVelocity (Ψ (chart.symm x))
      ∀ (S : Set WaveVector) (g : PhysicalPeriodicSource),
        AffineHighDerivativeSourceBundle scale e center θ S g →
        scale ^ 2 * ‖physicalAnnularOutputProjection O g‖ ^ 2 ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨B, hB, hGrad⟩ := exists_cutoffRealAdjoint_fderiv_energy_cap hK hχ hχb hD hDχ
  let A := 81 * (360 / lo) * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro scale radius hscale hRadius O hO e he hei hdet center corner hCell w hw Ψ hΨ hRep θ S g hg
  let P : Space →L[ℝ] Space := radius⁻¹ • ContinuousLinearMap.id ℝ Space
  have hΨsmooth := continuous_representative_of_compact_packetBand_smooth hK hw hΨ hRep
  have hθ : ContDiff ℝ 1 θ := (hχ.comp P.contDiff).smul
    ((complexPacketRealVelocity.contDiff.comp (hΨsmooth.comp chart.symm.contDiff)).of_le (by simp))
  have hSupport : tsupport θ ⊆ tsupport (scaledCutoff radius χ) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hx'
    exact hx (by simp only [θ, image_eq_zero_of_notMem_tsupport hx', zero_smul])
  obtain ⟨hGradInt, hEnergy⟩ := hGrad hRadius w hw Ψ hΨ hRep
  have hNorm := scaled_norm_sq_annularOutputProjection_affineHighDerivativeSource_le hscale hlo hE
    e he hei hdet center corner hθ (hSupport.trans hCell) hGradInt O hO S g hg
  exact hNorm.trans ((mul_le_mul_of_nonneg_left hEnergy hA).trans_eq
    (show A * (B * ‖w‖ ^ 2) = A * B * ‖w‖ ^ 2 by ring))

#print axioms sum_inv_frequency_affineScalarFourierTest_le_of_annularFloor
#print axioms norm_sq_annularOutputProjection_periodicSourceTest_le_of_profile
#print axioms scaled_norm_sq_annularOutputProjection_affineHighDerivativeSource_le
#print axioms exists_scaledCutoffAdjoint_annularHighSourceBound

end NavierStokes
