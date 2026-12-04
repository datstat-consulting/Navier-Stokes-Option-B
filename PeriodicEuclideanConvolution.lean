import PeriodicTorus
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Euclidean convolutions of periodic fields

An integrable kernel on Euclidean space acts on a periodic field by
multiplying each torus Fourier coefficient by its Euclidean character
integral. The proof uses translation of the integration cell.
-/

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private def periodIntegrationCell (a : Space) : Set Space :=
  {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}

private theorem measurableSet_periodIntegrationCell (a : Space) : MeasurableSet (periodIntegrationCell a) := by
  have h : periodIntegrationCell a = ⋂ i, (fun x : Space => x i) ⁻¹' Ioc (a i) (a i + 1) := by
    ext x
    simp [periodIntegrationCell]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc

private theorem modeCharacter_add_space (k : WaveVector) (x y : Space) :
    modeCharacter k (x + y) = modeCharacter k x * modeCharacter k y := by
  simp only [modeCharacter, map_add, Complex.exp_add]

private theorem integral_periodicFourierCoeff_translate {f : Space → ℂ} (hf : Continuous f)
    (hper : ∀ x i, f (x + basis i) = f x) (k : WaveVector) (y : Space) :
    (∫ x in periodIntegrationCell 0, modeCharacter (-k) x * f (x - y)) =
      modeCharacter (-k) y * periodicFourierCoeff f k := by
  let G (x : Space) := modeCharacter (-k) x * f (x - y)
  have hG : Continuous G := (smooth_modeCharacter (-k)).continuous.mul (hf.comp (continuous_id.sub continuous_const))
  have he : (fun x : Space => x + y) ⁻¹' periodIntegrationCell 0 = periodIntegrationCell (-y) := by
    ext x
    change (∀ i, x i + y i ∈ Ioc (0 : ℝ) (0 + 1)) ↔ ∀ i, x i ∈ Ioc (-y i) (-y i + 1)
    simp only [zero_add, mem_Ioc]
    constructor <;> intro h i <;> specialize h i <;> constructor <;> linarith [h.1, h.2]
  have hshift : MeasurePreserving (fun x : Space => x + y) volume volume := measurePreserving_add_right _ _
  have hmap := setIntegral_map (μ := (volume : Measure Space)) (f := G)
    (s := periodIntegrationCell 0) (measurableSet_periodIntegrationCell 0)
    (by rw [hshift.map_eq]; exact hG.aestronglyMeasurable) hshift.measurable.aemeasurable
  rw [hshift.map_eq, he] at hmap
  calc
    _ = ∫ x in periodIntegrationCell (-y), G (x + y) := hmap
    _ = ∫ x in periodIntegrationCell (-y), modeCharacter (-k) y * (modeCharacter (-k) x * f x) := by
      apply integral_congr_ae
      exact .of_forall fun x => by simp only [G, modeCharacter_add_space, add_sub_cancel_right]; ring
    _ = modeCharacter (-k) y * ∫ x in periodIntegrationCell (-y), modeCharacter (-k) x * f x :=
      integral_const_mul _ _
    _ = _ := by rw [periodicFourierCoeff_eq_cellIntegral hper k (-y)]; rfl

/-- Convolution with a Euclidean kernel whose shifts enter the periodic field through `L`. -/
noncomputable def euclideanConvolutionOfPeriodic (L : V →L[ℝ] V) (K : V → ℂ) (f : Space → ℂ) (x : Space) : ℂ :=
  ∫ y : V, K y * f (x - chart (L y))

/-- The periodic Fourier coefficient of a Euclidean convolution is the character integral
    of the kernel at that mode times the original Fourier coefficient. -/
theorem periodicFourierCoeff_euclideanConvolutionOfPeriodic (L : V →L[ℝ] V) {K : V → ℂ} (hK : Integrable K)
    (hKm : Measurable K) {f : Space → ℂ} (hf : Continuous f)
    (hper : ∀ x i, f (x + basis i) = f x) (k : WaveVector) :
    periodicFourierCoeff (euclideanConvolutionOfPeriodic L K f) k =
      (∫ y : V, K y * modeCharacter (-k) (chart (L y))) * periodicFourierCoeff f k := by
  let F (x : Space) (y : V) := modeCharacter (-k) x * (K y * f (x - chart (L y)))
  let μ := (volume : Measure Space).restrict (periodIntegrationCell 0)
  have hsub : periodIntegrationCell 0 ⊆ unitCell := by
    intro x hx
    exact ⟨fun i => (hx i).1.le, fun i => by simpa only [Pi.zero_apply, zero_add] using (hx i).2⟩
  have hfin : μ Set.univ < ⊤ := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt (isCompact_Icc.measure_lt_top : volume unitCell < ⊤)
  letI : IsFiniteMeasure μ := ⟨hfin⟩
  have hT := continuous_periodicTorusLift hper hf
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hT.continuousOn
  have hMf (x : Space) : ‖f x‖ ≤ M := by
    simpa only [periodicTorusLift_torusPoint hper] using hM (torusPoint x) (mem_univ _)
  have hFmeas : Measurable (Function.uncurry F) := by
    exact ((smooth_modeCharacter (-k)).continuous.measurable.comp measurable_fst).mul
      ((hKm.comp measurable_snd).mul (hf.measurable.comp
        (measurable_fst.sub ((chart.continuous.comp L.continuous).measurable.comp measurable_snd))))
  have hFint : Integrable (Function.uncurry F) (μ.prod volume) := by
    have hmajor : Integrable (fun z : Space × V => M * ‖K z.2‖) (μ.prod volume) :=
      (hK.norm.const_mul M).comp_snd μ
    refine hmajor.mono' hFmeas.aestronglyMeasurable (.of_forall fun z => ?_)
    change ‖modeCharacter (-k) z.1 * (K z.2 * f (z.1 - chart (L z.2)))‖ ≤ M * ‖K z.2‖
    rw [norm_mul, norm_modeCharacter, one_mul, norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hMf _) (norm_nonneg _)
  have hperiodic (x : Space) (i : Fin 3) :
      euclideanConvolutionOfPeriodic L K f (x + basis i) = euclideanConvolutionOfPeriodic L K f x := by
    unfold euclideanConvolutionOfPeriodic
    apply integral_congr_ae
    exact .of_forall fun y => by
      change K y * f (x + basis i - chart (L y)) = K y * f (x - chart (L y))
      rw [show x + basis i - chart (L y) = x - chart (L y) + basis i by abel, hper]
  rw [periodicFourierCoeff_eq_cellIntegral hperiodic k (0 : Space)]
  change (∫ x, modeCharacter (-k) x * euclideanConvolutionOfPeriodic L K f x ∂μ) = _
  calc
    _ = ∫ x, ∫ y, F x y ∂(volume : Measure V) ∂μ := by
      apply integral_congr_ae
      exact .of_forall fun x => (integral_const_mul (modeCharacter (-k) x)
        (fun y : V => K y * f (x - chart (L y)))).symm
    _ = ∫ y : V, ∫ x, F x y ∂μ := integral_integral_swap hFint
    _ = ∫ y : V, (K y * modeCharacter (-k) (chart (L y))) * periodicFourierCoeff f k := by
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      calc
        _ = ∫ x, K y * (modeCharacter (-k) x * f (x - chart (L y))) ∂μ := by
          apply integral_congr_ae
          exact .of_forall fun x => by dsimp only [F]; ring
        _ = K y * ∫ x, modeCharacter (-k) x * f (x - chart (L y)) ∂μ := integral_const_mul _ _
        _ = _ := by
          change K y * (∫ x in periodIntegrationCell 0, modeCharacter (-k) x * f (x - chart (L y))) = _
          rw [integral_periodicFourierCoeff_translate hf hper]
          ring
    _ = _ := integral_mul_const _ _

/-- The Euclidean frequency of an integer torus mode on the unit cell. -/
def euclideanWaveVector (k : WaveVector) : V := WithLp.toLp 2 fun i => (k i : ℝ)

private theorem modeCharacter_neg_eq_euclidean_fourierChar (k : WaveVector) (y : V) :
    modeCharacter (-k) (chart y) = (↑(𝐞 (-⟪y, euclideanWaveVector k⟫_ℝ)) : ℂ) := by
  have hinner : ⟪y, euclideanWaveVector k⟫_ℝ = ∑ i : Fin 3, y.ofLp i * (k i : ℝ) := by
    simp only [PiLp.inner_apply, euclideanWaveVector]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [modeCharacter, Real.fourierChar_apply, modePhase_apply, hinner]
  congr 1
  change (∑ i : Fin 3, (y.ofLp i : ℂ) * (frequencyUnit * ((-k) i : ℂ))) = _
  simp only [frequencyUnit, Pi.neg_apply, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sum, Complex.ofReal_intCast, Complex.ofReal_ofNat, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The physical lattice character and the Euclidean Fourier character
    agree at the coordinate embedding of that lattice frequency. -/
theorem modeCharacter_neg_euclideanWaveVector (k : WaveVector) (y : V) :
    modeCharacter (-k) (chart y) = (↑(𝐞 (-⟪y, euclideanWaveVector k⟫_ℝ)) : ℂ) :=
  modeCharacter_neg_eq_euclidean_fourierChar k y

/-- Euclidean convolution on the periodic lift samples the Fourier transform of the kernel
    at the adjoint image of the torus frequency. -/
theorem periodicFourierCoeff_euclideanConvolutionOfPeriodic_eq_fourier (L : V →L[ℝ] V) {K : V → ℂ} (hK : Integrable K)
    (hKm : Measurable K) {f : Space → ℂ} (hf : Continuous f)
    (hper : ∀ x i, f (x + basis i) = f x) (k : WaveVector) :
    periodicFourierCoeff (euclideanConvolutionOfPeriodic L K f) k =
      (𝓕 K (L.adjoint (euclideanWaveVector k))) * periodicFourierCoeff f k := by
  rw [periodicFourierCoeff_euclideanConvolutionOfPeriodic L hK hKm hf hper, Real.fourier_eq]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun y => by
    change K y * modeCharacter (-k) (chart (L y)) = 𝐞 (-⟪y, L.adjoint (euclideanWaveVector k)⟫_ℝ) • K y
    rw [modeCharacter_neg_eq_euclidean_fourierChar, ContinuousLinearMap.adjoint_inner_right]
    simp only [Circle.smul_def, smul_eq_mul, mul_comm]

end NavierStokes
