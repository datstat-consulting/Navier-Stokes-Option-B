import ShortTimeFourierAtoms
import AntiWick

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
private noncomputable abbrev phaseVol := (volume : Measure V).prod (volume : Measure V)

/-- A square-integrable phase coefficient is integrable on a compact phase set. -/
theorem integrableOn_shortTimeFourierPhaseCoefficient {K : Set (V × V)}
    (hK : IsCompact K) (g : Lp ℂ 2 phaseVol) : IntegrableOn g K phaseVol := by
  letI : IsFiniteMeasure (phaseVol.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact ((Lp.memLp g).mono_measure Measure.restrict_le_self).integrable (by norm_num)

/-- Coherent atoms weighted by square-integrable coefficients have a Bochner
integral on each compact phase set. -/
theorem integrableOn_shortTimeFourierSynthesis (ψ : 𝓢(V, ℂ)) {K : Set (V × V)}
    (hK : IsCompact K) (g : Lp ℂ 2 phaseVol) :
    IntegrableOn (fun z => g z • shortTimeFourierAtom ψ z) K phaseVol := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_shortTimeFourierAtom ψ).continuousOn
  have hg := integrableOn_shortTimeFourierPhaseCoefficient hK g
  refine (hg.norm.const_mul M).mono'
    (hg.aestronglyMeasurable.smul (continuous_shortTimeFourierAtom ψ).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Pairing with the short-time Fourier analysis identifies its Hilbert
adjoint with the integral of the coherent atoms on the phase support. -/
theorem shortTimeFourierAdjoint_eq_integral_of_compact_phase_support
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (V × V)} (hK : IsCompact K) (g : Lp ℂ 2 phaseVol)
    (hSupport : ∀ᵐ z ∂phaseVol, z ∉ K → g z = 0) :
    (shortTimeFourierIsometry ψ hψ).toContinuousLinearMap.adjoint g =
      ∫ z in K, g z • shortTimeFourierAtom ψ z ∂phaseVol := by
  let A := shortTimeFourierIsometry ψ hψ
  let atom := shortTimeFourierAtom ψ
  apply ext_inner_left ℂ
  intro f
  change ⟪f, A.toContinuousLinearMap.adjoint g⟫_ℂ =
    innerSL ℂ f (∫ z in K, g z • atom z ∂phaseVol)
  rw [A.toContinuousLinearMap.adjoint_inner_right, L2.inner_def,
    ← (innerSL ℂ f).integral_comp_comm (integrableOn_shortTimeFourierSynthesis ψ hK g)]
  calc
    (∫ z, ⟪(A f) z, g z⟫_ℂ ∂phaseVol) =
        ∫ z in K, ⟪(A f) z, g z⟫_ℂ ∂phaseVol := by
      rw [← integral_indicator hK.isClosed.measurableSet]
      apply integral_congr_ae
      filter_upwards [hSupport] with z hz
      by_cases hMem : z ∈ K
      · rw [indicator_of_mem hMem]
      · rw [indicator_of_notMem hMem, hz hMem, inner_zero_right]
    _ = ∫ z in K, innerSL ℂ f (g z • atom z) ∂phaseVol := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (ae_shortTimeFourierIsometry_eq_inner_atom ψ hψ f)] with z hz
      change ⟪(A f) z, g z⟫_ℂ = ⟪f, g z • atom z⟫_ℂ
      rw [show (A f) z = ⟪atom z, f⟫_ℂ from hz, inner_smul_right, RCLike.inner_apply',
        inner_conj_symm]
      exact mul_comm _ _

/-- For a compactly supported mask, anti-Wick synthesis uses the masked
coherent coefficients of the input signal. -/
theorem shortTimeAntiWick_eq_integral_of_compact_phase_support
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (V × V)} (hK : IsCompact K)
    (a : V × V → ℝ) (ha : Measurable a) (hb : ∀ z, |a z| ≤ 1)
    (hSupport : ∀ z ∉ K, a z = 0) (f : Signal) :
    shortTimeAntiWick ψ hψ a ha hb f =
      ∫ z in K, ((a z : ℂ) * ⟪shortTimeFourierAtom ψ z, f⟫_ℂ) •
        shortTimeFourierAtom ψ z ∂phaseVol := by
  let A := shortTimeFourierIsometry ψ hψ
  let g := realL2Multiplier a ha hb (A f)
  have hg : ∀ᵐ z ∂phaseVol, g z = (a z : ℂ) * ⟪shortTimeFourierAtom ψ z, f⟫_ℂ := by
    filter_upwards [coeFn_realL2Multiplier ha hb (A f),
      ae_shortTimeFourierIsometry_eq_inner_atom ψ hψ f] with z h₁ h₂
    exact h₁.trans (congrArg ((a z : ℂ) * ·) h₂)
  have hgSupport : ∀ᵐ z ∂phaseVol, z ∉ K → g z = 0 := by
    filter_upwards [hg] with z hz hzK
    rw [hz, hSupport z hzK, Complex.ofReal_zero, zero_mul]
  change A.toContinuousLinearMap.adjoint g = _
  rw [shortTimeFourierAdjoint_eq_integral_of_compact_phase_support ψ hψ hK g hgSupport]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hg] with z hz
  rw [hz]

set_option maxHeartbeats 1150000 in
/-- Spatial localization may make the synthesis integral converge on an
    unbounded phase set. Its value is the localized Hilbert adjoint. -/
theorem map_shortTimeFourierAdjoint_eq_integral
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (V × V)} (hK : MeasurableSet K) (g : Lp ℂ 2 phaseVol) (L : Signal →L[ℂ] Signal)
    (hSupport : ∀ᵐ z ∂phaseVol, z ∉ K → g z = 0)
    (hInt : IntegrableOn (fun z => g z • L (shortTimeFourierAtom ψ z)) K phaseVol) :
    L ((shortTimeFourierIsometry ψ hψ).toContinuousLinearMap.adjoint g) =
      ∫ z in K, g z • L (shortTimeFourierAtom ψ z) ∂phaseVol := by
  let A := shortTimeFourierIsometry ψ hψ
  let atom := shortTimeFourierAtom ψ
  apply ext_inner_left ℂ
  intro f
  change ⟪f, L (A.toContinuousLinearMap.adjoint g)⟫_ℂ =
    innerSL ℂ f (∫ z in K, g z • L (atom z) ∂phaseVol)
  rw [← L.adjoint_inner_left, A.toContinuousLinearMap.adjoint_inner_right, L2.inner_def,
    ← (innerSL ℂ f).integral_comp_comm hInt]
  calc
    _ = ∫ z in K, ⟪(A (L.adjoint f)) z, g z⟫_ℂ ∂phaseVol := by
      rw [← integral_indicator hK]
      apply integral_congr_ae
      filter_upwards [hSupport] with z hz
      by_cases hMem : z ∈ K
      · simp only [indicator_of_mem hMem, LinearIsometry.coe_toContinuousLinearMap]
      · rw [indicator_of_notMem hMem, hz hMem, inner_zero_right]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (ae_shortTimeFourierIsometry_eq_inner_atom ψ hψ (L.adjoint f))]
        with z hz
      change ⟪(A (L.adjoint f)) z, g z⟫_ℂ = ⟪f, g z • L (atom z)⟫_ℂ
      have hL : ⟪L.adjoint f, atom z⟫_ℂ = ⟪f, L (atom z)⟫_ℂ := L.adjoint_inner_left (atom z) f
      rw [show (A (L.adjoint f)) z = ⟪atom z, L.adjoint f⟫_ℂ from hz, inner_smul_right,
        RCLike.inner_apply', inner_conj_symm, hL]
      exact mul_comm _ _

set_option maxHeartbeats 950000 in
/-- A phase coefficient frontier controls the spatially localized
    velocity whenever the localized atom norms are integrable. -/
theorem norm_localized_shortTimeFourierVelocity_le_of_phaseFrontier
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (V × V)} (hK : MeasurableSet K) (L : Signal →L[ℂ] Signal) (u : Signal) {M : ℝ}
    (hSupport : ∀ᵐ z ∂phaseVol, z ∉ K → (shortTimeFourierIsometry ψ hψ u) z = 0)
    (hCap : ∀ᵐ z ∂phaseVol.restrict K, ‖(shortTimeFourierIsometry ψ hψ u) z‖ ≤ M)
    (hAtom : IntegrableOn (fun z => ‖L (shortTimeFourierAtom ψ z)‖) K phaseVol) :
    ‖L u‖ ≤ M * ∫ z in K, ‖L (shortTimeFourierAtom ψ z)‖ ∂phaseVol := by
  let A := shortTimeFourierIsometry ψ hψ
  let g := A u
  let H (z : V × V) := g z • L (shortTimeFourierAtom ψ z)
  have hMeas : AEStronglyMeasurable H (phaseVol.restrict K) :=
    ((Lp.aestronglyMeasurable g).mono_measure Measure.restrict_le_self).smul
      (L.continuous.comp (continuous_shortTimeFourierAtom ψ)).aestronglyMeasurable
  have hPoint : ∀ᵐ z ∂phaseVol.restrict K, ‖H z‖ ≤ M * ‖L (shortTimeFourierAtom ψ z)‖ :=
    hCap.mono fun z hz => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hInt : IntegrableOn H K phaseVol := (hAtom.const_mul M).mono' hMeas hPoint
  have hRecover : A.toContinuousLinearMap.adjoint (A u) = u :=
    DFunLike.congr_fun A.adjoint_comp_self u
  have hEq := map_shortTimeFourierAdjoint_eq_integral ψ hψ hK g L hSupport hInt
  rw [show A.toContinuousLinearMap.adjoint g = u from hRecover] at hEq
  change L u = ∫ z in K, H z ∂phaseVol at hEq
  rw [hEq, ← integral_const_mul]
  exact (norm_integral_le_integral_norm H).trans (integral_mono_ae hInt.norm (hAtom.const_mul M) hPoint)

end NavierStokes
