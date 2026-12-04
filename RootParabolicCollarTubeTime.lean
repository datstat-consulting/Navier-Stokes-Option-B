import RootParabolicCollarTubeMass
import DissipationScaling
import PeriodicDyadicBands

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (vol).prod vol

private theorem intervalIntegrable_comp_childClock {q origin r s : ℝ} (hq : 0 < q)
    {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (normalizedTime q origin r) (normalizedTime q origin s)) :
    IntervalIntegrable (fun t => f (normalizedTime q origin t)) volume r s := by
  have h := (hf.comp_add_right (-(q ^ 2 * origin))).comp_mul_left (c := q ^ 2)
  have he (t : ℝ) : (normalizedTime q origin t - -(q ^ 2 * origin)) / q ^ 2 = t := by
    rw [normalizedTime, mul_sub, sub_neg_eq_add, sub_add_cancel, mul_div_cancel_left₀ _ (pow_ne_zero _ hq.ne')]
  rw [he r, he s] at h
  convert h using 1
  funext t
  congr 1
  dsimp only [normalizedTime]
  ring

private theorem intervalIntegral_comp_childClock {q : ℝ} (hq : 0 < q) (origin r s : ℝ) (f : ℝ → ℝ) :
    (∫ t in r..s, f (normalizedTime q origin t)) =
      (q ^ 2)⁻¹ * ∫ σ in normalizedTime q origin r..normalizedTime q origin s, f σ := by
  simpa only [normalizedTime, ← sub_eq_add_neg, mul_sub, smul_eq_mul] using
    (intervalIntegral.integral_comp_mul_add (a := r) (b := s) (c := q ^ 2)
      f (pow_ne_zero _ hq.ne') (-(q ^ 2 * origin)))

private theorem intervalIntegral_weighted_tube_le
    {q C r s : ℝ} (hq : 0 < q) (hrs : r ≤ s) (origin ω : ℝ)
    (root child : ℝ → ℝ) (hRoot₀ : ∀ t, 0 ≤ root t)
    (hRoot : AEStronglyMeasurable root ((volume : Measure ℝ).restrict (Ioc r s)))
    (hChild : IntervalIntegrable child volume (normalizedTime q origin r) (normalizedTime q origin s))
    (hPoint : ∀ t ∈ Icc r s, root t ≤ q⁻¹ * C ^ 2 * child (normalizedTime q origin t)) :
    (∫ t in r..s, ω ^ 2 * root t) ≤
      q⁻¹ * C ^ 2 * ∫ σ in normalizedTime q origin r..normalizedTime q origin s, (ω / q) ^ 2 * child σ := by
  let J (t : ℝ) := child (normalizedTime q origin t)
  let B := q⁻¹ * C ^ 2
  have hJ : IntervalIntegrable J volume r s := intervalIntegrable_comp_childClock hq hChild
  have hBJ : IntervalIntegrable (fun t => B * J t) volume r s := hJ.const_mul B
  have hRootI : IntervalIntegrable root volume r s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mp hBJ).mono' hRoot
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := r) (b := s))] with t ht
    rw [Real.norm_of_nonneg (hRoot₀ t)]
    exact hPoint t (Ioc_subset_Icc_self ht)
  calc
    _ ≤ ∫ t in r..s, ω ^ 2 * (B * J t) := by
      apply intervalIntegral.integral_mono_on hrs (hRootI.const_mul _) (hBJ.const_mul _)
      exact fun t ht => mul_le_mul_of_nonneg_left (hPoint t ht) (sq_nonneg _)
    _ = _ := by
      simp only [intervalIntegral.integral_const_mul, J, intervalIntegral_comp_childClock hq, B]
      field_simp [hq.ne']

set_option maxHeartbeats 1900000 in
/-- Time integration of the dyadic root tube weight uses the same child
    interval and the normalized frequency (2^k/q) on the inverse tube. -/
theorem intervalIntegral_weighted_rootParabolicCollarTubeMass_le
    {q C r s : ℝ} (hq : 0 < q) (hrs : r ≤ s) (origin : ℝ) (k : ℤ)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (b : ℝ → V) (D : ℝ → C³ →L[ℂ] C³) (hD : ∀ t ∈ Icc r s, ‖D t‖ ≤ C)
    (pRoot : V → ℝ) (hpRoot : Measurable pRoot) (hbRoot : ∀ ξ, |pRoot ξ| ≤ 1)
    (ψRoot : 𝓢(V, ℂ)) (hψRoot : (∫⁻ y : V, ‖ψRoot y‖ₑ ^ (2 : ℕ)) = 1)
    (T : ℝ → Set (V × V)) (hT : ∀ t, MeasurableSet (T t)) (u : ℝ → Packet) :
    let Q (t : ℝ) := normalizedTime q origin t
    let U (t : ℝ) := rootParabolicSignalTransport q hq (A t) (hdet t) (b t)
    let L (t : ℝ) := ((q : ℂ) / (Real.sqrt (q ^ 3) : ℂ)) • D t
    let uRoot (t : ℝ) := (L t).compLpL 2 vol (rootVectorSignalTransport (U t) (u (Q t)))
    let root (t : ℝ) := ∫ z in T t, ‖rootVelocityPacketAnalysis pRoot hpRoot hbRoot ψRoot hψRoot (uRoot t) z‖ ^ 2
      ∂phaseVolume
    let child (σ : ℝ) :=
      let t := physicalTime q origin σ
      let p := pRoot ∘ rootParabolicChildFrequency q (A t)
      let hp : Measurable p := hpRoot.comp ((A t).toContinuousLinearMap.adjoint.continuous.const_smul q).measurable
      let hb (ξ : V) := hbRoot (rootParabolicChildFrequency q (A t) ξ)
      let ψ := rootParabolicChildWindow q hq (A t) ψRoot
      let hψ := rootParabolicChildWindow_normalized q hq (A t) (hdet t) ψRoot hψRoot
      let Tchild := rootParabolicChildPhase q (A t) (b t) ⁻¹' T t
      ∫ z in Tchild, ‖rootVelocityPacketAnalysis p hp hb ψ hψ (u σ) z‖ ^ 2 ∂phaseVolume
    AEStronglyMeasurable root ((volume : Measure ℝ).restrict (Ioc r s)) →
    IntervalIntegrable child volume (Q r) (Q s) →
    (∫ t in r..s, periodicDyadicScale k ^ 2 * root t) ≤
      q⁻¹ * C ^ 2 * ∫ σ in Q r..Q s, (periodicDyadicScale k / q) ^ 2 * child σ := by
  intro Q U L uRoot root child hRoot hChild
  have hRoot₀ (t : ℝ) : 0 ≤ root t := integral_nonneg fun _ => sq_nonneg _
  have hChild₀ (σ : ℝ) : 0 ≤ child σ := integral_nonneg fun _ => sq_nonneg _
  apply intervalIntegral_weighted_tube_le hq hrs origin (periodicDyadicScale k) root child hRoot₀ hRoot hChild
  intro t ht
  have hMass : root t ≤ q⁻¹ * ‖D t‖ ^ 2 * child (Q t) := by
    have hClock : physicalTime q origin (Q t) = t := physicalTime_normalizedTime hq.ne' origin t
    dsimp only [child]
    rw [hClock]
    exact integral_sq_rootParabolicCovectorCollarTubeMass_le q hq (A t) (hdet t) (b t)
      pRoot hpRoot hbRoot ψRoot hψRoot (hT t) (D t) (u (Q t))
  refine hMass.trans (mul_le_mul_of_nonneg_right ?_ (hChild₀ _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD t ht) _) (inv_nonneg.mpr hq.le)

#print axioms intervalIntegral_weighted_rootParabolicCollarTubeMass_le

end NavierStokes
