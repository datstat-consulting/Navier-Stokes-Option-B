import AffineHighFrequencyResidual
import EuclideanPressureHeatKernel

/-!
# Heat covariance on a fixed Fourier band

The Gaussian multiplier acts on both the velocity and the stress divergence.
One derivative controls the input smoothing error, while a fixed output band
controls the stress multiplier error by the square of the heat length.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local instance heatScalarTower : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private theorem norm_heatRealSmul (a : ℝ) (b : C³) : ‖a • b‖ = ‖a‖ * ‖b‖ := by
  have hs : a • b = (a : ℂ) • b := by
    ext i
    exact Complex.real_smul
  rw [hs, norm_smul, Complex.norm_real]

local instance heatNormSMul : NormSMulClass ℝ C³ where
  norm_smul := norm_heatRealSmul

/-- The heat multiplier at diffusion time `h²`. -/
noncomputable def heatSymbol (h : ℝ) (ξ : V) : ℝ :=
  Real.exp (-(2 * Real.pi * h * ‖ξ‖) ^ 2)

theorem fourier_heatKernel_eq_heatSymbol {h : ℝ} (hh : 0 < h) (ξ : V) :
    𝓕 (fun x => (euclideanPressureHeatKernel (h ^ 2) x : ℂ)) ξ =
      (heatSymbol h ξ : ℂ) := by
  rw [fourier_euclideanPressureHeatKernel (by positivity : 0 < h ^ 2), heatSymbol,
    Complex.ofReal_exp, ← Complex.ofReal_neg]
  congr 2
  ring

private theorem heatSymbol_nonneg (h : ℝ) (ξ : V) : 0 ≤ heatSymbol h ξ := (Real.exp_pos _).le

private theorem heatSymbol_le_one (h : ℝ) (ξ : V) : heatSymbol h ξ ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

private theorem one_sub_heatSymbol_le_sq (h : ℝ) (ξ : V) :
    1 - heatSymbol h ξ ≤ (2 * Real.pi * h * ‖ξ‖) ^ 2 := by
  have := Real.add_one_le_exp (-(2 * Real.pi * h * ‖ξ‖) ^ 2)
  unfold heatSymbol
  linarith

private theorem one_sub_heatSymbol_le_length {h : ℝ} (hh : 0 ≤ h) (ξ : V) :
    1 - heatSymbol h ξ ≤ 2 * Real.pi * h * ‖ξ‖ := by
  by_cases hl : 2 * Real.pi * h * ‖ξ‖ ≤ 1
  · have hprod := mul_nonneg (show 0 ≤ 2 * Real.pi * h * ‖ξ‖ by positivity) (sub_nonneg.mpr hl)
    exact (one_sub_heatSymbol_le_sq h ξ).trans (by nlinarith only [hprod])
  · exact (sub_le_self _ (heatSymbol_nonneg h ξ)).trans (le_of_not_ge hl)

theorem abs_heatSymbol_sub_one_le_rpow {h θ : ℝ} (hh : 0 ≤ h) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (ξ : V) :
    |heatSymbol h ξ - 1| ≤ (2 * Real.pi * h) ^ θ * annularSobolevWeight θ ξ := by
  let a := 2 * Real.pi * h
  let s := a * ‖ξ‖
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hs : 0 ≤ s := mul_nonneg ha (norm_nonneg ξ)
  rw [abs_of_nonpos (sub_nonpos.mpr (heatSymbol_le_one h ξ)), neg_sub]
  have hsθ : 1 - heatSymbol h ξ ≤ s ^ θ := by
    rcases le_or_gt s 1 with hle | hgt
    · refine (one_sub_heatSymbol_le_length hh ξ).trans ?_
      change s ≤ s ^ θ
      by_cases hs₀ : s = 0
      · rw [hs₀, Real.zero_rpow hθ.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hs (Ne.symm hs₀)) hle hθ₁
    · exact (sub_le_self _ (heatSymbol_nonneg h ξ)).trans (Real.one_le_rpow hgt.le hθ.le)
  refine hsθ.trans ?_
  change (a * ‖ξ‖) ^ θ ≤ a ^ θ * annularSobolevWeight θ ξ
  rw [Real.mul_rpow ha (norm_nonneg ξ)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ha _)
  have hw : (annularSobolevWeight 1 ξ) ^ θ = annularSobolevWeight θ ξ := by
    unfold annularSobolevWeight
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [← hw]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_annularSobolevWeight_one ξ) hθ.le

private noncomputable def heatMap (h : ℝ) (ξ : V) : C³ →L[ℝ] C³ :=
  heatSymbol h ξ • ContinuousLinearMap.id ℝ C³

private theorem aestronglyMeasurable_heatMap (h : ℝ) :
    AEStronglyMeasurable (heatMap h) vol := by
  have hc : Continuous (fun ξ => heatSymbol h ξ) := by
    unfold heatSymbol
    fun_prop
  exact (hc.smul continuous_const).aestronglyMeasurable

private theorem norm_heatMap_le (h : ℝ) (ξ : V) : ‖heatMap h ξ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro b
  change ‖heatSymbol h ξ • b‖ ≤ 1 * ‖b‖
  rw [norm_heatRealSmul, Real.norm_of_nonneg (heatSymbol_nonneg h ξ)]
  exact mul_le_mul_of_nonneg_right (heatSymbol_le_one h ξ) (norm_nonneg b)

/-- Gaussian smoothing acting on the Fourier coordinate. -/
noncomputable def heatFourierMultiplier (h : ℝ) : Packet →L[ℝ] Packet :=
  pointwiseL2Operator (heatMap h) (aestronglyMeasurable_heatMap h) zero_le_one
    (.of_forall (norm_heatMap_le h))

theorem coeFn_heatFourierMultiplier (h : ℝ) (b : Packet) :
    (heatFourierMultiplier h b : V → C³) =ᵐ[vol] fun ξ => heatSymbol h ξ • b ξ :=
  coeFn_pointwiseL2Operator (aestronglyMeasurable_heatMap h) zero_le_one
    (.of_forall (norm_heatMap_le h)) b

theorem norm_heatFourierMultiplier_le (h : ℝ) : ‖heatFourierMultiplier h‖ ≤ 1 :=
  norm_pointwiseL2Operator_le (aestronglyMeasurable_heatMap h) zero_le_one
    (.of_forall (norm_heatMap_le h))

/-- The inverse Fourier transform of the smoothed velocity coordinate. -/
noncomputable def heatVelocity (h : ℝ) (u : Packet) : Packet :=
  𝓕⁻ (heatFourierMultiplier h (𝓕 u))

theorem continuous_heatVelocity (h : ℝ) : Continuous (heatVelocity h) :=
  (Lp.fourierTransformₗᵢ V C³).symm.continuous.comp
    ((heatFourierMultiplier h).continuous.comp (Lp.fourierTransformₗᵢ V C³).continuous)

theorem norm_heatVelocity_le (h : ℝ) (u : Packet) : ‖heatVelocity h u‖ ≤ ‖u‖ := by
  change ‖(Lp.fourierTransformₗᵢ V C³).symm (heatFourierMultiplier h (𝓕 u))‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map, ← Lp.norm_fourier_eq u]
  exact ((heatFourierMultiplier h).le_opNorm _).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (norm_heatFourierMultiplier_le h) (norm_nonneg (𝓕 u)))

theorem norm_sub_heatVelocity_le_orderOne {h : ℝ} (hh : 0 ≤ h)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    ‖u - heatVelocity h u‖ ≤ (2 * Real.pi * h) * ‖z‖ := by
  let F := Lp.fourierTransformₗᵢ V C³
  let b := F u
  let H := heatFourierMultiplier h
  let a := 2 * Real.pi * h
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hf : F (u - heatVelocity h u) = b - H b := by
    rw [map_sub]
    exact congrArg (fun c => b - c) (F.apply_symm_apply (H b))
  rw [← F.norm_map (u - heatVelocity h u), hf, ← (show ‖a • z‖ = a * ‖z‖ by
    rw [norm_smul, Real.norm_of_nonneg ha])]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub b (H b), coeFn_heatFourierMultiplier h b, hz,
    Lp.coeFn_smul a z] with ξ hd he hzξ hs
  change ‖(b - H b) ξ‖ ≤ ‖(a • z : Packet) ξ‖
  change z ξ = annularSobolevWeight 1 ξ • b ξ at hzξ
  rw [hd, Pi.sub_apply, he, show b ξ - heatSymbol h ξ • b ξ = (1 - heatSymbol h ξ) • b ξ by
    simpa only [one_smul] using (sub_smul (1 : ℝ) (heatSymbol h ξ) (b ξ)).symm,
    hs, Pi.smul_apply, hzξ, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr (heatSymbol_le_one h ξ)),
    Real.norm_of_nonneg ha, Real.norm_of_nonneg (annularSobolevWeight_pos 1 ξ).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((one_sub_heatSymbol_le_length hh ξ).trans
      (mul_le_mul_of_nonneg_left (norm_le_annularSobolevWeight_one ξ) ha)) (norm_nonneg _)

private theorem norm_reweight_heatFourierMultiplier_sub_le
    (U : Packet →L[ℝ] Packet) {K : Set V} {κ : ℝ} (hκ : ∀ ξ ∈ K, ‖ξ‖ ≤ κ)
    {c : V → ℂ} (hc : ∀ ξ ∉ K, c ξ = 0)
    (hU : ∀ b : Packet, (U b : V → C³) =ᵐ[vol] fun ξ => c ξ • b ξ)
    {h : ℝ} (hh : 0 ≤ h) (b : Packet) :
    ‖U (heatFourierMultiplier h b - b)‖ ≤ (2 * Real.pi * h * κ) ^ 2 * (‖U‖ * ‖b‖) := by
  let H := heatFourierMultiplier h
  let r := (2 * Real.pi * h * κ) ^ 2
  have hr₀ : 0 ≤ r := sq_nonneg _
  have hle : ‖U (H b - b)‖ ≤ ‖r • U b‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hU (H b - b), hU b, Lp.coeFn_sub (H b) b, coeFn_heatFourierMultiplier h b,
      Lp.coeFn_smul r (U b)] with ξ hu hb hd he hr
    change ‖U (H b - b) ξ‖ ≤ ‖(r • U b : Packet) ξ‖
    rw [hu, hd, Pi.sub_apply, he, hr, Pi.smul_apply, hb]
    by_cases hξ : ξ ∈ K
    · rw [show heatSymbol h ξ • b ξ - b ξ = (heatSymbol h ξ - 1) • b ξ by
        simpa only [one_smul] using (sub_smul (heatSymbol h ξ) (1 : ℝ) (b ξ)).symm]
      rw [smul_comm (c ξ) (heatSymbol h ξ - 1)]
      simp only [norm_smul]
      rw [Real.norm_of_nonneg hr₀, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (heatSymbol_le_one h ξ))]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [neg_sub]
      refine (one_sub_heatSymbol_le_sq h ξ).trans ?_
      have hl : 2 * Real.pi * h * ‖ξ‖ ≤ 2 * Real.pi * h * κ :=
        mul_le_mul_of_nonneg_left (hκ ξ hξ) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hl 2
    · simp only [hc ξ hξ, zero_smul, smul_zero, norm_zero, le_refl]
  exact hle.trans (by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (U.le_opNorm b) (sq_nonneg _))

/-- The order-minus-three stress divergence of the heat covariance, reweighted
    and restricted by the outer band operator. -/
noncomputable def affineAnnularHeatStress (U : Packet →L[ℝ] Packet)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (h : ℝ) (u : Packet) : Packet :=
  U (heatFourierMultiplier h (affineBesselConvectionL1 G gInv u u) -
    affineBesselConvectionL1 G gInv (heatVelocity h u) (heatVelocity h u))

theorem norm_affineAnnularHeatStress_le
    (U : Packet →L[ℝ] Packet) {K : Set V} {κ : ℝ} (hκ : ∀ ξ ∈ K, ‖ξ‖ ≤ κ)
    {c : V → ℂ} (hc : ∀ ξ ∉ K, c ξ = 0)
    (hU : ∀ b : Packet, (U b : V → C³) =ᵐ[vol] fun ξ => c ξ • b ξ)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) {h : ℝ} (hh : 0 ≤ h)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    ‖affineAnnularHeatStress U G gInv h u‖ ≤
      ‖U‖ * affineBesselConvectionL1Bound G gInv *
        ((2 * Real.pi * h * κ) ^ 2 * ‖u‖ ^ 2 + 2 * ‖u‖ * ((2 * Real.pi * h) * ‖z‖)) := by
  let B := affineBesselConvectionL1 G gInv
  let C := affineBesselConvectionL1Bound G gInv
  let w := heatVelocity h u
  let H := heatFourierMultiplier h
  let r := (2 * Real.pi * h * κ) ^ 2
  have hC := affineBesselConvectionL1Bound_nonneg G gInv
  have hdiscard := norm_affineBesselConvectionL1_sub_le_of_discarded G gInv
    (show w + (u - w) = u by abel) (norm_heatVelocity_le h u)
  change ‖U (H (B u u) - B w w)‖ ≤ ‖U‖ * C * (r * ‖u‖ ^ 2 + _)
  rw [show H (B u u) - B w w = (H (B u u) - B u u) + (B u u - B w w) by abel, map_add]
  calc
    _ ≤ ‖U (H (B u u) - B u u)‖ + ‖U (B u u - B w w)‖ := norm_add_le _ _
    _ ≤ r * (‖U‖ * ‖B u u‖) + ‖U‖ * ‖B u u - B w w‖ :=
      add_le_add (norm_reweight_heatFourierMultiplier_sub_le U hκ hc hU hh _) (U.le_opNorm _)
    _ ≤ r * (‖U‖ * (C * (‖u‖ * ‖u‖))) +
        ‖U‖ * (2 * C * (‖u‖ * ((2 * Real.pi * h) * ‖z‖))) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_affineBesselConvectionL1_le G gInv u u) (norm_nonneg U)) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hdiscard.trans
          (by gcongr; exact norm_sub_heatVelocity_le_orderOne hh hz)) (norm_nonneg U)
    _ = _ := by ring

private theorem continuous_affineAnnularHeatStress_family {X : Type*} [TopologicalSpace X]
    (U : Packet →L[ℝ] Packet) (h : ℝ)
    {G : X → C³ ≃L[ℂ] C³} (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {gInv : X → C³ →L[ℂ] C³} (hgInv : Continuous gInv) :
    Continuous (fun a : X × Packet => affineAnnularHeatStress U (G a.1) (gInv a.1) h a.2) := by
  let w (a : X × Packet) := heatVelocity h a.2
  have hw : Continuous w := (continuous_heatVelocity h).comp continuous_snd
  have hFull := continuous_affineBesselConvectionL1
    (hG.comp continuous_fst) (hGi.comp continuous_fst) (hgInv.comp continuous_fst)
    continuous_snd continuous_snd
  have hSmooth := continuous_affineBesselConvectionL1
    (hG.comp continuous_fst) (hGi.comp continuous_fst) (hgInv.comp continuous_fst) hw hw
  exact U.continuous.comp (((heatFourierMultiplier h).continuous.comp hFull).sub hSmooth)

theorem exists_fourThirds_rate_of_l2_majorant
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {e : ℕ → X → Packet} (hmeas : ∀ n, AEStronglyMeasurable (e n) μ)
    {y : ℕ → X → ℝ} (hy : ∀ n, MemLp (y n) 2 μ)
    {Y : ℝ} (hY : 0 ≤ Y) (hybound : ∀ n, (eLpNorm (y n) 2 μ).toReal ≤ Y)
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (hlim : Tendsto r atTop (𝓝 0))
    (hmajor : ∀ n, ∀ᵐ t ∂μ, ‖e n t‖ ≤ ‖(r n • y n) t‖) :
    ∃ C ≥ (0 : ℝ), (∀ n, MemLp (e n) (4 / 3) μ) ∧
      (∀ n, (eLpNorm (e n) (4 / 3) μ).toReal ≤ C * r n) ∧
      Tendsto (fun n => (eLpNorm (e n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  let Vtime := μ univ ^ (1 / 4 : ℝ)
  have hV : Vtime ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne
  have he2 (n : ℕ) : MemLp (e n) 2 μ := ((hy n).const_smul (r n)).of_le (hmeas n) (hmajor n)
  have hnorm2 (n : ℕ) : eLpNorm (e n) 2 μ ≤ ENNReal.ofReal (r n) * eLpNorm (y n) 2 μ := by
    have hm := eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) (hmajor n)
    rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (hr n)] at hm
  have hp₂ : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  have hpower : 1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  let C := Y * Vtime.toReal
  have hrate (n : ℕ) : (eLpNorm (e n) (4 / 3) μ).toReal ≤ C * r n := by
    have ht := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp₂ (hmeas n)
    rw [hpower] at ht
    have hf : (ENNReal.ofReal (r n) * eLpNorm (y n) 2 μ * Vtime) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hy n).eLpNorm_lt_top.ne) hV
    have hr' := ENNReal.toReal_mono hf (ht.trans (mul_le_mul_left (hnorm2 n) Vtime))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hr n)] at hr'
    exact hr'.trans (calc
      _ ≤ r n * Y * Vtime.toReal :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hybound n) (hr n)) ENNReal.toReal_nonneg
      _ = _ := by dsimp only [C]; ring)
  have hrateLim : Tendsto (fun n => C * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  exact ⟨C, mul_nonneg hY ENNReal.toReal_nonneg, fun n => (he2 n).mono_exponent hp₂, hrate,
    squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) (.of_forall hrate) hrateLim⟩

set_option maxHeartbeats 700000 in
/-- Uniform convergence of the Fourier heat covariance on a fixed output band
    under an energy bound and an order-one time budget. -/
theorem exists_annularHeatStress_tendsto_zero
    {K : Set V} (hK : IsCompact K) (σ : ℝ) (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ K, p ξ = 0)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {G : ℕ → X → C³ ≃L[ℂ] C³} (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {gInv : ℕ → X → C³ →L[ℂ] C³} (hgInv : ∀ n, Continuous (gInv n))
    {b₀ E D : ℝ} (hb₀ : 0 ≤ b₀) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hBbound : ∀ n, ∀ᵐ t ∂μ, affineBesselConvectionL1Bound (G n t) (gInv n t) ≤ b₀)
    {u z : ℕ → X → Packet} (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hU : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ E) (hz : ∀ n, MemLp (z n) 2 μ)
    (hzbound : ∀ n, (eLpNorm (z n) 2 μ).toReal ≤ D)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u n t) (z n t))
    {h : ℕ → ℝ} (hh : ∀ n, 0 ≤ h n) (hlim : Tendsto h atTop (𝓝 0)) :
    ∃ U : Packet →L[ℝ] Packet,
      (∀ b : Packet, (U b : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • b ξ) ∧
      ∃ C ≥ (0 : ℝ),
        let e (n : ℕ) (t : X) := affineAnnularHeatStress U (G n t) (gInv n t) (h n) (u n t)
        (∀ n, MemLp (e n) (4 / 3) μ) ∧
        (∀ n, (eLpNorm (e n) (4 / 3) μ).toReal ≤ C * (h n + (h n) ^ 2)) ∧
        Tendsto (fun n => (eLpNorm (e n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  obtain ⟨P, _, hP⟩ :=
    @exists_annularSobolevReweightOperator C³ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) K hK (3 - σ)
  obtain ⟨U, _, hUrep⟩ := hP p hp
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let κ := max 0 R
  have hκ : ∀ ξ ∈ K, ‖ξ‖ ≤ κ := fun ξ hξ => (hR ξ hξ).trans (le_max_right _ _)
  let e (n : ℕ) (t : X) := affineAnnularHeatStress U (G n t) (gInv n t) (h n) (u n t)
  let y (n : ℕ) (t : X) := 1 + ‖z n t‖
  let A := ‖U‖ * b₀ * ((2 * Real.pi * κ) ^ 2 * E ^ 2 + 4 * Real.pi * E)
  let B (n : ℕ) := A * (h n + (h n) ^ 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB (n : ℕ) : 0 ≤ B n := mul_nonneg hA (add_nonneg (hh n) (sq_nonneg _))
  have hone : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  have hy (n : ℕ) : MemLp (y n) 2 μ := hone.add (hz n).norm
  have hybound (n : ℕ) : (eLpNorm (y n) 2 μ).toReal ≤
      (eLpNorm (fun _ : X => (1 : ℝ)) 2 μ).toReal + D := by
    have hs := eLpNorm_add_le hone.aestronglyMeasurable (hz n).norm.aestronglyMeasurable
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    rw [eLpNorm_norm] at hs
    have hfin := ENNReal.add_ne_top.mpr ⟨hone.eLpNorm_lt_top.ne, (hz n).eLpNorm_lt_top.ne⟩
    have hr := ENNReal.toReal_mono hfin hs
    rw [ENNReal.toReal_add hone.eLpNorm_lt_top.ne (hz n).eLpNorm_lt_top.ne] at hr
    exact hr.trans (add_le_add le_rfl (hzbound n))
  have hmeas (n : ℕ) : AEStronglyMeasurable (e n) μ := by
    let f (a : X × Packet) := affineAnnularHeatStress U (G n a.1) (gInv n a.1) (h n) a.2
    let a (t : X) : X × Packet := (t, u n t)
    have hf : Continuous f := continuous_affineAnnularHeatStress_family U (h n)
      (G := G n) (hG n) (hGi n) (gInv := gInv n) (hgInv n)
    have ha : AEStronglyMeasurable a μ := (aestronglyMeasurable_id (μ := μ)).prodMk (hu n)
    exact (hf.comp_aestronglyMeasurable (μ := μ) ha : AEStronglyMeasurable (f ∘ a) μ)
  have hmajor (n : ℕ) : ∀ᵐ t ∂μ, ‖e n t‖ ≤ ‖(B n • y n) t‖ := by
    filter_upwards [hrep n, hBbound n, hU n] with t ht hb hEn
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hB n), Real.norm_of_nonneg
      (show 0 ≤ y n t from add_nonneg zero_le_one (norm_nonneg _))]
    calc
      _ ≤ ‖U‖ * affineBesselConvectionL1Bound (G n t) (gInv n t) *
          ((2 * Real.pi * h n * κ) ^ 2 * ‖u n t‖ ^ 2 +
            2 * ‖u n t‖ * ((2 * Real.pi * h n) * ‖z n t‖)) :=
        norm_affineAnnularHeatStress_le U hκ (fun ξ hξ => by simp [hp ξ hξ]) hUrep _ _ (hh n) ht
      _ ≤ ‖U‖ * b₀ * ((2 * Real.pi * h n * κ) ^ 2 * E ^ 2 +
          2 * E * ((2 * Real.pi * h n) * ‖z n t‖)) := by
        have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hEn 2)
          (sq_nonneg (2 * Real.pi * h n * κ))
        have hl := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hEn (show (0 : ℝ) ≤ 2 by norm_num))
          (show 0 ≤ (2 * Real.pi * h n) * ‖z n t‖ by have := hh n; positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hb (norm_nonneg U)) (add_le_add hs hl)
          (by have := hh n; positivity) (mul_nonneg (norm_nonneg U) hb₀)
      _ = ‖U‖ * b₀ * (((2 * Real.pi * κ) ^ 2 * E ^ 2) * (h n) ^ 2 +
          (4 * Real.pi * E) * (h n * ‖z n t‖)) := by ring
      _ ≤ B n * y n t := by
        have ha : 0 ≤ (2 * Real.pi * κ) ^ 2 * E ^ 2 := by positivity
        have he : 0 ≤ 4 * Real.pi * E := by positivity
        have hs : 0 ≤ (h n) ^ 2 := sq_nonneg _
        have hh₀ := hh n
        have hz₀ := norm_nonneg (z n t)
        have hsq : (h n) ^ 2 ≤ (h n + (h n) ^ 2) * y n t := by
          exact (le_add_of_nonneg_left hh₀).trans
            (le_mul_of_one_le_right (add_nonneg hh₀ hs) (le_add_of_nonneg_right hz₀))
        have hl : h n * ‖z n t‖ ≤ (h n + (h n) ^ 2) * y n t :=
          mul_le_mul (le_add_of_nonneg_right hs) (le_add_of_nonneg_left zero_le_one) hz₀ (add_nonneg hh₀ hs)
        calc
          _ ≤ ‖U‖ * b₀ * (((2 * Real.pi * κ) ^ 2 * E ^ 2) * ((h n + (h n) ^ 2) * y n t) +
              (4 * Real.pi * E) * ((h n + (h n) ^ 2) * y n t)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hsq ha) (mul_le_mul_of_nonneg_left hl he))
              (mul_nonneg (norm_nonneg U) hb₀)
          _ = _ := by dsimp only [B, A]; ring
  have hrateLim : Tendsto B atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] using
      (hlim.add (hlim.pow 2)).const_mul A
  obtain ⟨C, hC, hemem, heRate, heLim⟩ :=
    exists_fourThirds_rate_of_l2_majorant hmeas hy (add_nonneg ENNReal.toReal_nonneg hD)
      hybound hB hrateLim hmajor
  refine ⟨U, hUrep, C * A, mul_nonneg hC hA, hemem, fun n => (heRate n).trans_eq ?_, heLim⟩
  simp only [B, mul_assoc]

end NavierStokes
