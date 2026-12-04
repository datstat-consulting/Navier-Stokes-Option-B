import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic

/-!
# Affine pressure recovery in (L^2)

For the inverse transpose `D` of the frame, the Poisson symbol has
denominator `‖D ξ‖²`. Double divergence of a stress supplies two factors
of frequency, so the resulting pressure multiplier is bounded on `L²`.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Index" => Fin 3 × Fin 3

abbrev ComplexPressureStress := EuclideanSpace ℂ Index

local notation "StressL2" => Lp ComplexPressureStress 2 (volume : Measure V)
local notation "PressureL2" => Lp ℂ 2 (volume : Measure V)

private noncomputable def affinePressureDirection (D : V →L[ℝ] V) (ξ : V) : V :=
  ‖D ξ‖⁻¹ • ξ

private noncomputable def affinePressureSymbol (D : V →L[ℝ] V) (ξ : V) : ComplexPressureStress :=
  WithLp.toLp 2 fun k : Index =>
    (-(affinePressureDirection D ξ k.1 * affinePressureDirection D ξ k.2) : ℝ)

private theorem measurable_affinePressureSymbol (D : V →L[ℝ] V) : Measurable (affinePressureSymbol D) := by
  let P := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Index => ℂ)).symm
  have hdir : Measurable (affinePressureDirection D) :=
    (D.continuous.norm.measurable.inv).smul measurable_id
  have hcoord (i : Fin 3) : Measurable (fun ξ => affinePressureDirection D ξ i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp hdir
  have hm : Measurable (fun ξ (k : Index) =>
      (↑(-(affinePressureDirection D ξ k.1 * affinePressureDirection D ξ k.2) : ℝ) : ℂ)) :=
    measurable_pi_lambda _ fun k => Complex.continuous_ofReal.measurable.comp
      (((hcoord k.1).mul (hcoord k.2)).neg)
  exact P.continuous.measurable.comp hm

private theorem norm_affinePressureSymbol (D : V →L[ℝ] V) (ξ : V) :
    ‖affinePressureSymbol D ξ‖ = ‖affinePressureDirection D ξ‖ ^ 2 := by
  let η := affinePressureDirection D ξ
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq (affinePressureSymbol D ξ), Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ j : Fin 3, ‖(↑(-(η i * η j) : ℝ) : ℂ)‖ ^ 2) = (‖η‖ ^ 2) ^ 2
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq, mul_pow]
  rw [EuclideanSpace.norm_sq_eq, pow_two (∑ i, ‖η i‖ ^ 2), Finset.sum_mul_sum]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem norm_affinePressureSymbol_le (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (ξ : V) : ‖affinePressureSymbol D ξ‖ ≤ c⁻¹ := by
  rw [norm_affinePressureSymbol]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa only [affinePressureDirection, smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      using inv_nonneg.mpr hc.le
  · have hd : 0 < ‖D ξ‖ ^ 2 := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hξ))).trans_le (hD ξ)
    rw [affinePressureDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      mul_pow, inv_pow, ← div_eq_inv_mul]
    apply (div_le_iff₀ hd).mpr
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using
      mul_le_mul_of_nonneg_left (hD ξ) (inv_nonneg.mpr hc.le)

private noncomputable def affinePressureSymbolMap (D : V →L[ℝ] V) (ξ : V) :
    ComplexPressureStress →L[ℂ] ℂ :=
  innerSL ℂ (affinePressureSymbol D ξ)

private theorem aestronglyMeasurable_affinePressureSymbolMap (D : V →L[ℝ] V) :
    AEStronglyMeasurable (affinePressureSymbolMap D) (volume : Measure V) :=
  (innerSL ℂ).continuous.comp_aestronglyMeasurable
    (measurable_affinePressureSymbol D).aestronglyMeasurable

private theorem norm_affinePressureSymbolMap_le (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (ξ : V) : ‖affinePressureSymbolMap D ξ‖ ≤ c⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
  intro S
  change ‖⟪affinePressureSymbol D ξ, S⟫_ℂ‖ ≤ _
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_affinePressureSymbol_le D hc hD ξ) (norm_nonneg S))

private theorem affinePressureSymbol_apply_norm_le (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (S : StressL2) (ξ : V) :
    ‖affinePressureSymbolMap D ξ (S ξ)‖ ≤ ‖((c⁻¹ : ℝ) : ℂ) • S ξ‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  exact (affinePressureSymbolMap D ξ).le_of_opNorm_le (norm_affinePressureSymbolMap_le D hc hD ξ) _

private theorem memLp_affinePressureFourier (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (S : StressL2) :
    MemLp (fun ξ => affinePressureSymbolMap D ξ (S ξ)) 2 (volume : Measure V) := by
  have hm := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((aestronglyMeasurable_affinePressureSymbolMap D).prodMk (Lp.aestronglyMeasurable S))
  exact ((Lp.memLp S).const_smul (↑(c⁻¹) : ℂ)).mono hm
    (Eventually.of_forall (affinePressureSymbol_apply_norm_le D hc hD S))

private noncomputable def affinePressureFourierMap (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) : StressL2 →L[ℂ] PressureL2 := by
  let m := memLp_affinePressureFourier D hc hD
  let P (S : StressL2) := (m S).toLp (fun ξ => affinePressureSymbolMap D ξ (S ξ))
  let Pₗ : StressL2 →ₗ[ℂ] PressureL2 :=
    { toFun := P
      map_add' := by
        intro S T
        apply Lp.ext
        filter_upwards [(m (S + T)).coeFn_toLp, (m S).coeFn_toLp, (m T).coeFn_toLp,
          Lp.coeFn_add S T, Lp.coeFn_add (P S) (P T)] with ξ hsum hS hT hST hP
        change P (S + T) ξ = (P S + P T) ξ
        rw [hsum, hP, Pi.add_apply, hS, hT, hST, Pi.add_apply, map_add]
      map_smul' := by
        intro a S
        apply Lp.ext
        filter_upwards [(m (a • S)).coeFn_toLp, (m S).coeFn_toLp, Lp.coeFn_smul a S, Lp.coeFn_smul a (P S)]
          with ξ hsum hS hAS hP
        change P (a • S) ξ = (a • P S) ξ
        rw [hsum, hP, Pi.smul_apply, hS, hAS, Pi.smul_apply, map_smul] }
  refine Pₗ.mkContinuous c⁻¹ fun S => ?_
  have h : ‖P S‖ ≤ ‖(↑(c⁻¹) : ℂ) • S‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(m S).coeFn_toLp, Lp.coeFn_smul (↑(c⁻¹) : ℂ) S] with ξ hξ hs
    change ‖P S ξ‖ ≤ _
    rw [hξ, hs, Pi.smul_apply]
    exact affinePressureSymbol_apply_norm_le D hc hD S ξ
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] using h

/-- Pressure obtained from the double divergence of a stress in a
    constant elliptic affine metric. -/
noncomputable def affinePressureL2 (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) : StressL2 →L[ℂ] PressureL2 :=
  ((Lp.fourierTransformₗᵢ V ℂ).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((affinePressureFourierMap D hc hD).comp
      ((Lp.fourierTransformₗᵢ V ComplexPressureStress).toLinearIsometry.toContinuousLinearMap))

/-- Plancherel preserves the sharp ellipticity bound for the multiplier. -/
theorem norm_affinePressureL2_apply_le (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (S : StressL2) :
    ‖affinePressureL2 D hc hD S‖ ≤ c⁻¹ * ‖S‖ := by
  change ‖𝓕⁻ (affinePressureFourierMap D hc hD (𝓕 S))‖ ≤ _
  have hinverse : ‖𝓕⁻ (affinePressureFourierMap D hc hD (𝓕 S))‖ =
      ‖affinePressureFourierMap D hc hD (𝓕 S)‖ :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _
  rw [hinverse, ← Lp.norm_fourier_eq S]
  apply (affinePressureFourierMap D hc hD).le_of_opNorm_le
  unfold affinePressureFourierMap
  exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hc.le) _

private theorem affinePressureSymbol_poisson (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (ξ : V) (S : ComplexPressureStress) :
    (↑(‖D ξ‖ ^ 2) : ℂ) * affinePressureSymbolMap D ξ S =
      -(∑ k : Index, (↑(ξ k.1 * ξ k.2) : ℂ) * S k) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [PiLp.zero_apply]
  let η := affinePressureDirection D ξ
  have hd : ‖D ξ‖ ≠ 0 := by
    intro hzero
    have hpos := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hξ))).trans_le (hD ξ)
    simp [hzero] at hpos
  have hinner : affinePressureSymbolMap D ξ S =
      ∑ k : Index, (↑(-(η k.1 * η k.2) : ℝ) : ℂ) * S k := by
    change ⟪affinePressureSymbol D ξ, S⟫_ℂ = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RCLike.inner_apply', affinePressureSymbol, WithLp.ofLp_toLp, Complex.conj_ofReal, η]
  rw [hinner, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have hcoef : ‖D ξ‖ ^ 2 * -(η k.1 * η k.2) = -(ξ k.1 * ξ k.2) := by
    change ‖D ξ‖ ^ 2 * -((‖D ξ‖⁻¹ * ξ k.1) * (‖D ξ‖⁻¹ * ξ k.2)) = _
    calc
      _ = -((‖D ξ‖ * ‖D ξ‖⁻¹) ^ 2 * (ξ k.1 * ξ k.2)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hd, one_pow, one_mul]
  rw [hcoef, Complex.ofReal_neg, neg_mul]

/-- The reconstructed pressure solves the Fourier form of
    `-Δ_g p = div div S`, with (g^{-1} = D^{mathsf T} D). -/
theorem affinePressureL2_fourier_poisson (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (S : StressL2) :
    ∀ᵐ ξ ∂(volume : Measure V), (↑(‖D ξ‖ ^ 2) : ℂ) * (𝓕 (affinePressureL2 D hc hD S)) ξ =
      -(∑ k : Index, (↑(ξ k.1 * ξ k.2) : ℂ) * (𝓕 S) ξ k) := by
  have hF : 𝓕 (affinePressureL2 D hc hD S) = affinePressureFourierMap D hc hD (𝓕 S) :=
    (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _
  have hp := (memLp_affinePressureFourier D hc hD (𝓕 S)).coeFn_toLp
  filter_upwards [hp] with ξ hξ
  rw [hF]
  change affinePressureFourierMap D hc hD (𝓕 S) ξ = affinePressureSymbolMap D ξ ((𝓕 S) ξ) at hξ
  rw [hξ]
  exact affinePressureSymbol_poisson D hc hD ξ _

/-- The Fourier pressure equation determines a unique `L²` pressure. -/
theorem eq_affinePressureL2_of_fourier_poisson (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (S : StressL2) (p : PressureL2)
    (hp : ∀ᵐ ξ ∂(volume : Measure V), (↑(‖D ξ‖ ^ 2) : ℂ) * (𝓕 p) ξ =
      -(∑ k : Index, (↑(ξ k.1 * ξ k.2) : ℂ) * (𝓕 S) ξ k)) :
    p = affinePressureL2 D hc hD S := by
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  change 𝓕 p = 𝓕 (affinePressureL2 D hc hD S)
  have hne : ∀ᵐ ξ ∂(volume : Measure V), ξ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, setOf_eq_eq_singleton] using measure_singleton (0 : V)
  apply Lp.ext
  filter_upwards [hp, affinePressureL2_fourier_poisson D hc hD S, hne] with ξ hpξ hrec hξ
  have hpos : 0 < ‖D ξ‖ ^ 2 := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hξ))).trans_le (hD ξ)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') (hpξ.trans hrec.symm)

local notation "ComplexVector" => EuclideanSpace ℂ (Fin 3)

/-- The pointwise stress (u otimes v) in the Euclidean tensor norm. -/
noncomputable def velocityPressureStress (u v : ComplexVector) : ComplexPressureStress :=
  WithLp.toLp 2 fun k : Index => u k.1 * v k.2

theorem norm_velocityPressureStress (u v : ComplexVector) :
    ‖velocityPressureStress u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq (velocityPressureStress u v), Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ j : Fin 3, ‖u i * v j‖ ^ 2) = (‖u‖ * ‖v‖) ^ 2
  simp only [norm_mul, mul_pow]
  rw [EuclideanSpace.norm_sq_eq u, EuclideanSpace.norm_sq_eq v, Finset.sum_mul_sum]

private theorem continuous_velocityPressureStress :
    Continuous (fun z : ComplexVector × ComplexVector => velocityPressureStress z.1 z.2) := by
  let P := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Index => ℂ)).symm
  have h : Continuous (fun (z : ComplexVector × ComplexVector) (k : Index) => z.1 k.1 * z.2 k.2) :=
    continuous_pi fun k => ((EuclideanSpace.proj k.1).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj k.2).continuous.comp continuous_snd)
  exact P.continuous.comp h

/-- Two square-integrable factors define a canonical integrable stress. -/
noncomputable def velocityPressureStressL1 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ComplexVector 2 μ) : Lp ComplexPressureStress 1 μ := by
  have h : Integrable (fun x => velocityPressureStress (u x) (v x)) μ :=
    ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).mono'
      (continuous_velocityPressureStress.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u).prodMk (Lp.aestronglyMeasurable v)))
      (Eventually.of_forall fun x => (norm_velocityPressureStress (u x) (v x)).le)
  exact (memLp_one_iff_integrable.mpr h).toLp _

theorem coeFn_velocityPressureStressL1 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ComplexVector 2 μ) :
    (velocityPressureStressL1 u v : X → ComplexPressureStress) =ᵐ[μ] fun x => velocityPressureStress (u x) (v x) := by
  unfold velocityPressureStressL1
  exact MemLp.coeFn_toLp _

theorem velocityPressureStressL1_add_left {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u w v : Lp ComplexVector 2 μ) :
    velocityPressureStressL1 (u + w) v = velocityPressureStressL1 u v + velocityPressureStressL1 w v := by
  apply Lp.ext
  filter_upwards [coeFn_velocityPressureStressL1 (u + w) v, coeFn_velocityPressureStressL1 u v,
    coeFn_velocityPressureStressL1 w v, Lp.coeFn_add u w,
    Lp.coeFn_add (velocityPressureStressL1 u v) (velocityPressureStressL1 w v)]
    with x hsum hu hw hadd hsum'
  rw [hsum, hsum', Pi.add_apply, hu, hw, hadd, Pi.add_apply]
  apply PiLp.ext
  intro i
  change (u x i.1 + w x i.1) * v x i.2 = u x i.1 * v x i.2 + w x i.1 * v x i.2
  exact add_mul _ _ _

theorem velocityPressureStressL1_add_right {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v z : Lp ComplexVector 2 μ) :
    velocityPressureStressL1 u (v + z) = velocityPressureStressL1 u v + velocityPressureStressL1 u z := by
  apply Lp.ext
  filter_upwards [coeFn_velocityPressureStressL1 u (v + z), coeFn_velocityPressureStressL1 u v,
    coeFn_velocityPressureStressL1 u z, Lp.coeFn_add v z,
    Lp.coeFn_add (velocityPressureStressL1 u v) (velocityPressureStressL1 u z)]
    with x hsum hv hz hadd hsum'
  rw [hsum, hsum', Pi.add_apply, hv, hz, hadd, Pi.add_apply]
  apply PiLp.ext
  intro i
  change u x i.1 * (v x i.2 + z x i.2) = u x i.1 * v x i.2 + u x i.1 * z x i.2
  exact mul_add _ _ _

theorem norm_velocityPressureStressL1_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ComplexVector 2 μ) :
    ‖velocityPressureStressL1 u v‖ ≤ ‖u‖ * ‖v‖ := by
  let S := velocityPressureStressL1 u v
  have hnorm : ∫ x, ‖S x‖ ∂μ = ∫ x, ‖u x‖ * ‖v x‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [coeFn_velocityPressureStressL1 u v] with x hx
    rw [show S x = _ from hx, norm_velocityPressureStress]
  have h : eLpNorm (fun x => ‖u x‖ * ‖v x‖) 1 μ ≤ eLpNorm u 2 μ * eLpNorm v 2 μ := by
    simpa only [Pi.smul_apply, smul_eq_mul, eLpNorm_norm] using
      eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
        (Lp.aestronglyMeasurable v).norm (Lp.aestronglyMeasurable u).norm
  change ‖S‖ ≤ _
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable S), hnorm]
  have hp := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp u).eLpNorm_lt_top.ne (Lp.memLp v).eLpNorm_lt_top.ne) h
  rw [eLpNorm_one_eq_lintegral_enorm, ENNReal.toReal_mul] at hp
  have ha : AEStronglyMeasurable (fun x => ‖u x‖ * ‖v x‖) μ :=
    (Lp.aestronglyMeasurable u).norm.mul (Lp.aestronglyMeasurable v).norm
  rw [show (∫ x, ‖u x‖ * ‖v x‖ ∂μ) = ∫ x, ‖‖u x‖ * ‖v x‖‖ ∂μ from
      integral_congr_ae (Eventually.of_forall fun x => (Real.norm_of_nonneg (by positivity)).symm),
    integral_norm_eq_lintegral_enorm ha]
  simpa only [Lp.norm_def] using hp

/-- The integrable stress is jointly continuous in its two velocity fields. -/
theorem continuous_velocityPressureStressL1 {X : Type*} [MeasurableSpace X] {μ : Measure X} :
    Continuous (fun z : Lp ComplexVector 2 μ × Lp ComplexVector 2 μ => velocityPressureStressL1 z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have heq (z : Lp ComplexVector 2 μ × Lp ComplexVector 2 μ) :
      velocityPressureStressL1 z.1 z.2 - velocityPressureStressL1 a.1 a.2 =
        velocityPressureStressL1 (z.1 - a.1) z.2 + velocityPressureStressL1 a.1 (z.2 - a.2) := by
    apply Lp.ext
    filter_upwards [coeFn_velocityPressureStressL1 z.1 z.2, coeFn_velocityPressureStressL1 a.1 a.2,
      coeFn_velocityPressureStressL1 (z.1 - a.1) z.2, coeFn_velocityPressureStressL1 a.1 (z.2 - a.2),
      Lp.coeFn_sub z.1 a.1, Lp.coeFn_sub z.2 a.2,
      Lp.coeFn_sub (velocityPressureStressL1 z.1 z.2) (velocityPressureStressL1 a.1 a.2),
      Lp.coeFn_add (velocityPressureStressL1 (z.1 - a.1) z.2) (velocityPressureStressL1 a.1 (z.2 - a.2))]
      with x hZ hA hU hV hu hv hsub hadd
    rw [hsub, hadd, Pi.sub_apply, Pi.add_apply, hZ, hA, hU, hV, hu, hv, Pi.sub_apply, Pi.sub_apply]
    apply PiLp.ext
    intro i
    change z.1 x i.1 * z.2 x i.2 - a.1 x i.1 * a.2 x i.2 =
      (z.1 x i.1 - a.1 x i.1) * z.2 x i.2 + a.1 x i.1 * (z.2 x i.2 - a.2 x i.2)
    ring
  have hlim : Tendsto (fun z : Lp ComplexVector 2 μ × Lp ComplexVector 2 μ =>
      ‖z.1 - a.1‖ * ‖z.2‖ + ‖a.1‖ * ‖z.2 - a.2‖) (𝓝 a) (𝓝 0) := by
    have h₁ := (continuous_fst.tendsto a).sub (tendsto_const_nhds (x := a.1))
    have h₂ := (continuous_snd.tendsto a).sub (tendsto_const_nhds (x := a.2))
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using
      (h₁.norm.mul (continuous_snd.tendsto a).norm).add (h₂.norm.const_mul ‖a.1‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun z => ?_) hlim
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (norm_velocityPressureStressL1_le _ _)
    (norm_velocityPressureStressL1_le _ _))

/-- An essentially bounded velocity factor and a square-integrable
    factor give square-integrable stresses in both orders. -/
theorem exists_velocityPressureStress_of_bounded_factor {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : X → ComplexVector} (hu : AEStronglyMeasurable u μ)
    (v : Lp ComplexVector 2 μ) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ᵐ x ∂μ, ‖u x‖ ≤ B) :
    ∃ S T : Lp ComplexPressureStress 2 μ,
      (S : X → ComplexPressureStress) =ᵐ[μ] (fun x => velocityPressureStress (u x) (v x)) ∧
      (T : X → ComplexPressureStress) =ᵐ[μ] (fun x => velocityPressureStress (v x) (u x)) ∧
      ‖S‖ ≤ B * ‖v‖ ∧ ‖T‖ ≤ B * ‖v‖ := by
  let f (x : X) := velocityPressureStress (u x) (v x)
  let g (x : X) := velocityPressureStress (v x) (u x)
  let w := (B : ℂ) • v
  have hmaj : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖w x‖ := by
    filter_upwards [hbound, Lp.coeFn_smul (B : ℂ) v] with x hx hw
    change ‖velocityPressureStress (u x) (v x)‖ ≤ ‖w x‖
    rw [hw, Pi.smul_apply, norm_smul, Complex.norm_of_nonneg hB, norm_velocityPressureStress]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have heq (x : X) : ‖g x‖ = ‖f x‖ := by
    simp only [g, f, norm_velocityPressureStress, mul_comm]
  have hmaj' : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖w x‖ := hmaj.mono fun x hx => (heq x).trans_le hx
  have hf : MemLp f 2 μ := (Lp.memLp w).norm.mono'
    (continuous_velocityPressureStress.comp_aestronglyMeasurable (hu.prodMk (Lp.aestronglyMeasurable v))) hmaj
  have hg : MemLp g 2 μ := (Lp.memLp w).norm.mono'
    (continuous_velocityPressureStress.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable v).prodMk hu)) hmaj'
  have hw : ‖w‖ = B * ‖v‖ := by rw [norm_smul, Complex.norm_of_nonneg hB]
  refine ⟨hf.toLp f, hg.toLp g, hf.coeFn_toLp, hg.coeFn_toLp, ?_, ?_⟩
  · apply (Lp.norm_le_norm_of_ae_le (g := w) ?_).trans_eq hw
    filter_upwards [hf.coeFn_toLp, hmaj] with x hx h
    exact (congrArg norm hx).trans_le h
  · apply (Lp.norm_le_norm_of_ae_le (g := w) ?_).trans_eq hw
    filter_upwards [hg.coeFn_toLp, hmaj'] with x hx h
    exact (congrArg norm hx).trans_le h

private theorem normProduct_four_memLp_two_and_le {u v : V → ComplexVector}
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) :
    MemLp (fun x => ‖u x‖ * ‖v x‖) 2 volume ∧
      eLpNorm (fun x => ‖u x‖ * ‖v x‖) 2 volume ≤ eLpNorm u 4 volume * eLpNorm v 4 volume := by
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  refine ⟨hv.norm.mul' hu.norm, ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, eLpNorm_norm] using
    eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hv.norm.aestronglyMeasurable hu.norm.aestronglyMeasurable

private theorem memLp_velocityPressureStress {u v : V → ComplexVector}
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) :
    MemLp (fun x => velocityPressureStress (u x) (v x)) 2 volume := by
  have h := (normProduct_four_memLp_two_and_le hu hv).1
  refine h.mono' (continuous_velocityPressureStress.comp_aestronglyMeasurable
    (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun x => (norm_velocityPressureStress (u x) (v x)).le

/-- The pressure due to a quadratic stress is globally in `L²` for
    two velocity factors in `L⁴`. -/
noncomputable def affineVelocityPressureL2 (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) {u v : V → ComplexVector}
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) : PressureL2 :=
  affinePressureL2 D hc hD ((memLp_velocityPressureStress hu hv).toLp fun x => velocityPressureStress (u x) (v x))

theorem norm_affineVelocityPressureL2_le (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) {u v : V → ComplexVector}
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) :
    ‖affineVelocityPressureL2 D hc hD hu hv‖ ≤
      c⁻¹ * ((eLpNorm u 4 volume).toReal * (eLpNorm v 4 volume).toReal) := by
  let stress (x : V) := velocityPressureStress (u x) (v x)
  let S : StressL2 := (memLp_velocityPressureStress hu hv).toLp stress
  have hs : ‖S‖ ≤ (eLpNorm u 4 volume).toReal * (eLpNorm v 4 volume).toReal := by
    have h := (normProduct_four_memLp_two_and_le hu hv).2
    change ‖(memLp_velocityPressureStress hu hv).toLp stress‖ ≤ _
    rw [Lp.norm_toLp, ← ENNReal.toReal_mul, ← eLpNorm_norm stress]
    simp only [stress, norm_velocityPressureStress]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_lt_top.ne hv.eLpNorm_lt_top.ne) h
  exact (norm_affinePressureL2_apply_le D hc hD S).trans (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hc.le))

private theorem norm_affinePressureDirection_le (D : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (ξ : V) :
    ‖affinePressureDirection D ξ‖ ≤ (Real.sqrt c)⁻¹ := by
  apply (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp
  rw [inv_pow, Real.sq_sqrt hc.le, ← norm_affinePressureSymbol]
  exact norm_affinePressureSymbol_le D hc hD ξ

private theorem norm_affinePressureDirection_sub_le (D E : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (hE : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖E ξ‖ ^ 2) (ξ : V) :
    ‖affinePressureDirection D ξ - affinePressureDirection E ξ‖ ≤ ‖D - E‖ * c⁻¹ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa only [affinePressureDirection, smul_zero, sub_self, norm_zero] using
      mul_nonneg (norm_nonneg (D - E)) (inv_nonneg.mpr hc.le)
  let a := ‖D ξ‖
  let b := ‖E ξ‖
  have hlower (T : V →L[ℝ] V) (hT : c * ‖ξ‖ ^ 2 ≤ ‖T ξ‖ ^ 2) : Real.sqrt c * ‖ξ‖ ≤ ‖T ξ‖ := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact hT
  have ha : 0 < a := (mul_pos (Real.sqrt_pos.2 hc) (norm_pos_iff.2 hξ)).trans_le (hlower D (hD ξ))
  have hb : 0 < b := (mul_pos (Real.sqrt_pos.2 hc) (norm_pos_iff.2 hξ)).trans_le (hlower E (hE ξ))
  have hlo : c * ‖ξ‖ ^ 2 ≤ a * b := by
    have h := mul_le_mul (hlower D (hD ξ)) (hlower E (hE ξ)) (by positivity) (norm_nonneg _)
    rwa [← pow_two, mul_pow, Real.sq_sqrt hc.le] at h
  have hinv : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp [ha.ne', hb.ne']
  have hdiff : |b - a| ≤ ‖D - E‖ * ‖ξ‖ :=
    (abs_sub_comm b a ▸ abs_norm_sub_norm_le (D ξ) (E ξ)).trans ((D - E).le_opNorm ξ)
  change ‖a⁻¹ • ξ - b⁻¹ • ξ‖ ≤ _
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, hinv, abs_div, abs_of_nonneg (mul_nonneg ha.le hb.le)]
  calc
    _ = (|b - a| * ‖ξ‖) / (a * b) := by ring
    _ ≤ (‖D - E‖ * ‖ξ‖ ^ 2) / (a * b) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg ha.le hb.le)
      simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hdiff (norm_nonneg ξ)
    _ ≤ ‖D - E‖ * c⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ (mul_pos ha hb) hc).mpr
      calc
        _ = ‖D - E‖ * (c * ‖ξ‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (norm_nonneg _)

private noncomputable def pressureComplexVector (v : V) : ComplexVector :=
  WithLp.toLp 2 fun i => (v i : ℂ)

private theorem norm_pressureComplexVector (v : V) : ‖pressureComplexVector v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq (pressureComplexVector v), EuclideanSpace.norm_sq_eq v]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ (2 : ℕ)) (Complex.norm_real (v i))

private theorem pressureComplexVector_sub (u v : V) :
    pressureComplexVector (u - v) = pressureComplexVector u - pressureComplexVector v := by
  apply WithLp.ofLp_injective 2
  funext i
  exact Complex.ofReal_sub (u i) (v i)

private theorem affinePressureSymbol_eq_neg_stress (D : V →L[ℝ] V) (ξ : V) :
    affinePressureSymbol D ξ =
      -velocityPressureStress (pressureComplexVector (affinePressureDirection D ξ))
        (pressureComplexVector (affinePressureDirection D ξ)) := by
  apply WithLp.ofLp_injective 2
  funext k
  let a := affinePressureDirection D ξ
  change (↑(-(a k.1 * a k.2) : ℝ) : ℂ) = -((a k.1 : ℂ) * (a k.2 : ℂ))
  push_cast
  rfl

private theorem norm_affinePressureSymbol_sub_le (D E : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (hE : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖E ξ‖ ^ 2) (ξ : V) :
    ‖affinePressureSymbol D ξ - affinePressureSymbol E ξ‖ ≤ (2 * c⁻¹ * (Real.sqrt c)⁻¹) * ‖D - E‖ := by
  let a := pressureComplexVector (affinePressureDirection D ξ)
  let b := pressureComplexVector (affinePressureDirection E ξ)
  have ha : ‖a‖ ≤ (Real.sqrt c)⁻¹ := (norm_pressureComplexVector _).trans_le
    (norm_affinePressureDirection_le D hc hD ξ)
  have hb : ‖b‖ ≤ (Real.sqrt c)⁻¹ := (norm_pressureComplexVector _).trans_le
    (norm_affinePressureDirection_le E hc hE ξ)
  have hab : ‖a - b‖ ≤ ‖D - E‖ * c⁻¹ := by
    dsimp only [a, b]
    rw [← pressureComplexVector_sub, norm_pressureComplexVector]
    exact norm_affinePressureDirection_sub_le D E hc hD hE ξ
  rw [affinePressureSymbol_eq_neg_stress D ξ, affinePressureSymbol_eq_neg_stress E ξ]
  have hdiff : velocityPressureStress a a - velocityPressureStress b b =
      velocityPressureStress (a - b) a + velocityPressureStress b (a - b) := by
    apply WithLp.ofLp_injective 2
    funext k
    change a k.1 * a k.2 - b k.1 * b k.2 = (a k.1 - b k.1) * a k.2 + b k.1 * (a k.2 - b k.2)
    ring
  change ‖-velocityPressureStress a a - -velocityPressureStress b b‖ ≤ _
  rw [show -velocityPressureStress a a - -velocityPressureStress b b =
    -(velocityPressureStress a a - velocityPressureStress b b) by abel, norm_neg, hdiff]
  calc
    _ ≤ ‖velocityPressureStress (a - b) a‖ + ‖velocityPressureStress b (a - b)‖ := norm_add_le _ _
    _ = ‖a - b‖ * (‖a‖ + ‖b‖) := by rw [norm_velocityPressureStress, norm_velocityPressureStress]; ring
    _ ≤ (‖D - E‖ * c⁻¹) * ((Real.sqrt c)⁻¹ + (Real.sqrt c)⁻¹) :=
      mul_le_mul hab (add_le_add ha hb) (by positivity) (by positivity)
    _ = _ := by ring

/-- The recovered pressure depends Lipschitz-continuously on the affine
    coefficient in operator norm at a common ellipticity lower bound. -/
theorem norm_affinePressureL2_sub_le (D E : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hD : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2) (hE : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖E ξ‖ ^ 2) :
    ‖affinePressureL2 D hc hD - affinePressureL2 E hc hE‖ ≤ (2 * c⁻¹ * (Real.sqrt c)⁻¹) * ‖D - E‖ := by
  let K := (2 * c⁻¹ * (Real.sqrt c)⁻¹) * ‖D - E‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro S
  let P := Lp.fourierTransformₗᵢ V ℂ
  let T := 𝓕 S
  let p := affinePressureFourierMap D hc hD T
  let q := affinePressureFourierMap E hc hE T
  change ‖P.symm p - P.symm q‖ ≤ K * ‖S‖
  rw [← P.symm.map_sub, P.symm.norm_map, ← Lp.norm_fourier_eq S]
  have hp : (fun ξ => p ξ) =ᵐ[volume] fun ξ => affinePressureSymbolMap D ξ (T ξ) :=
    (memLp_affinePressureFourier D hc hD T).coeFn_toLp
  have hq : (fun ξ => q ξ) =ᵐ[volume] fun ξ => affinePressureSymbolMap E ξ (T ξ) :=
    (memLp_affinePressureFourier E hc hE T).coeFn_toLp
  have h : ‖p - q‖ ≤ ‖(K : ℂ) • T‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub p q, hp, hq, Lp.coeFn_smul (K : ℂ) T] with ξ hsub hpξ hqξ hKξ
    rw [hsub, Pi.sub_apply, hpξ, hqξ, hKξ, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hK]
    change ‖⟪affinePressureSymbol D ξ, T ξ⟫_ℂ - ⟪affinePressureSymbol E ξ, T ξ⟫_ℂ‖ ≤ _
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_affinePressureSymbol_sub_le D E hc hD hE ξ) (norm_nonneg _))
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK] using h

private abbrev EllipticPressureFrames (c : ℝ) :=
  {D : V →L[ℝ] V // ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2}

private theorem continuous_affinePressureL2 {c : ℝ} (hc : 0 < c) :
    Continuous (fun D : EllipticPressureFrames c => affinePressureL2 D.val hc D.property) := by
  let K : ℝ≥0 := ⟨2 * c⁻¹ * (Real.sqrt c)⁻¹, by positivity⟩
  apply (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
  intro D E
  change dist (affinePressureL2 D.val hc D.property) (affinePressureL2 E.val hc E.property) ≤
    (K : ℝ) * dist D.val E.val
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_affinePressureL2_sub_le D.val E.val hc D.property E.property

set_option maxHeartbeats 500000 in
/-- Strong convergence of the stress and operator-norm convergence of the
    affine coefficients give strong convergence of the recovered pressure. -/
theorem tendsto_affinePressureL2_of_metric_and_stress {X : Type*} {l : Filter X}
    {c : ℝ} (hc : 0 < c) {D : X → V →L[ℝ] V} {E : V →L[ℝ] V}
    (hD : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ ‖D x ξ‖ ^ 2) (hE : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖E ξ‖ ^ 2)
    (hlimD : Tendsto D l (𝓝 E)) {S : X → StressL2} {T : StressL2} (hlimS : Tendsto S l (𝓝 T)) :
    Tendsto (fun x => affinePressureL2 (D x) hc (hD x) (S x)) l (𝓝 (affinePressureL2 E hc hE T)) := by
  let A (x : X) : EllipticPressureFrames c := ⟨D x, hD x⟩
  let B : EllipticPressureFrames c := ⟨E, hE⟩
  let P (R : EllipticPressureFrames c) : StressL2 →L[ℂ] PressureL2 :=
    affinePressureL2 R.val hc R.property
  have hA : Tendsto A l (𝓝 B) := tendsto_subtype_rng.2 hlimD
  have hPcont : Continuous P := continuous_affinePressureL2 hc
  have hP : Tendsto (P ∘ A) l (𝓝 (P B)) := (hPcont.tendsto B).comp hA
  let applyPressure (z : (StressL2 →L[ℂ] PressureL2) × StressL2) := z.1 z.2
  have hApply : Continuous applyPressure := continuous_fst.clm_apply continuous_snd
  have h := (hApply.tendsto (P B, T)).comp (hP.prodMk_nhds hlimS)
  exact h

set_option maxHeartbeats 600000 in
/-- A measurable, uniformly elliptic moving frame preserves the mixed
    `Lᵖ` time norm of the spatial stress up to the Poisson multiplier bound. -/
theorem memLp_and_eLpNorm_affinePressureL2_of_moving_frame
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    {D : X → V →L[ℝ] V} (hDmeas : Measurable D)
    (hD : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ ‖D x ξ‖ ^ 2)
    {S : X → StressL2} (hS : MemLp S p μ) :
    MemLp (fun x => affinePressureL2 (D x) hc (hD x) (S x)) p μ ∧
      eLpNorm (fun x => affinePressureL2 (D x) hc (hD x) (S x)) p μ ≤
        ENNReal.ofReal c⁻¹ * eLpNorm S p μ := by
  let A (x : X) : EllipticPressureFrames c := ⟨D x, hD x⟩
  let P (R : EllipticPressureFrames c) : StressL2 →L[ℂ] PressureL2 :=
    affinePressureL2 R.val hc R.property
  have hA : Measurable A := hDmeas.subtype_mk
  have hPcont : Continuous P := continuous_affinePressureL2 hc
  have hP : AEStronglyMeasurable (P ∘ A) μ := hPcont.comp_aestronglyMeasurable hA.aestronglyMeasurable
  let applyPressure (z : (StressL2 →L[ℂ] PressureL2) × StressL2) := z.1 z.2
  have hApply : Continuous applyPressure := continuous_fst.clm_apply continuous_snd
  have hmeas := hApply.comp_aestronglyMeasurable (hP.prodMk hS.aestronglyMeasurable)
  have hbound : ∀ᵐ x ∂μ, ‖affinePressureL2 (D x) hc (hD x) (S x)‖ ≤ ‖((↑(c⁻¹) : ℂ) • S) x‖ := by
    refine Eventually.of_forall fun x => ?_
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    exact norm_affinePressureL2_apply_le (D x) hc (hD x) (S x)
  refine ⟨(hS.const_smul (↑(c⁻¹) : ℂ)).mono hmeas hbound, ?_⟩
  have h := eLpNorm_mono_ae (p := p) hbound
  rwa [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at h

set_option maxHeartbeats 600000 in
/-- The mixed estimate bounds the joint spacetime `L²` norm of a
    measurable pressure representative, including the real part of the
    recovered complex pressure. -/
theorem memLp_spacetime_pressure_of_affine_slices
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] {μ : Measure X} [SFinite μ]
    {c : ℝ} (hc : 0 < c) {D : X → V →L[ℝ] V} (hDmeas : Measurable D)
    (hD : ∀ t ξ, c * ‖ξ‖ ^ 2 ≤ ‖D t ξ‖ ^ 2)
    {S : X → StressL2} (hS : MemLp S 2 μ)
    {p : V × X → G} (hp : AEStronglyMeasurable p (volume.prod μ))
    (hslice : ∀ᵐ t ∂μ, ∀ᵐ y ∂(volume : Measure V), ‖p (y, t)‖ ≤ ‖affinePressureL2 (D t) hc (hD t) (S t) y‖) :
    MemLp p 2 (volume.prod μ) ∧ eLpNorm p 2 (volume.prod μ) ≤ ENNReal.ofReal c⁻¹ * eLpNorm S 2 μ := by
  let P (t : X) : PressureL2 := affinePressureL2 (D t) hc (hD t) (S t)
  have hP := memLp_and_eLpNorm_affinePressureL2_of_moving_frame hc hDmeas hD hS
  have hI : (∫⁻ z, ‖p z‖ₑ ^ (2 : ℝ) ∂volume.prod μ) ≤ ∫⁻ t, ‖P t‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [lintegral_prod_symm _ (hp.enorm.pow_const _)]
    apply lintegral_mono_ae
    filter_upwards [hslice] with t ht
    calc
      _ ≤ ∫⁻ y, ‖P t y‖ₑ ^ (2 : ℝ) := by
        apply lintegral_mono_ae
        filter_upwards [ht] with y hy
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hy
      _ = _ := by
        rw [Lp.enorm_def]
        exact (eLpNorm_nnreal_pow_eq_lintegral (f := (P t : V → ℂ)) (p := (2 : ℝ≥0)) (by norm_num)).symm
  have htotal : eLpNorm p 2 (volume.prod μ) ≤ eLpNorm P 2 μ := by
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ∞), ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow hI (by norm_num)
  exact ⟨⟨hp, htotal.trans_lt hP.1.eLpNorm_lt_top⟩, htotal.trans hP.2⟩

end NavierStokes
