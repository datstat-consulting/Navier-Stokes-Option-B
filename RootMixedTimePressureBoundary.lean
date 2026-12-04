import AffineBoundaryFluxLp
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "PressurePacket" => Lp ℂ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

theorem rootHolderConjugate_four_fourThirds : ENNReal.HolderConjugate 4 (4 / 3) := by
  rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv]
  calc
    _ = (1 + 3 : ℝ≥0∞) * 4⁻¹ := by rw [add_mul, one_mul]
    _ = 1 := by rw [show (1 + 3 : ℝ≥0∞) = 4 by norm_num, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private theorem norm_le_complexAffineVelocity (w : Space) : ‖w‖ ≤ ‖complexAffineVelocity w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := PiLp.norm_apply_le (complexAffineVelocity w) i
  change ‖(w i : ℂ)‖ ≤ ‖complexAffineVelocity w‖ at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

/-- Split the pressure work into spatial Cauchy–Schwarz and temporal
    Hölder bounds. The pressure representative is real-read from its
    spatial packet, and no joint spacetime pressure exponent is needed. -/
theorem integrable_and_integral_rootPressureVelocityProduct_le
    {τ : Measure ℝ} [SigmaFinite τ] {q r : ℝ≥0∞} [ENNReal.HolderConjugate q r]
    {W : Velocity} {p : Pressure} {U : ℝ → Packet} {P : ℝ → PressurePacket}
    (hU : MemLp U q τ) (hP : MemLp P r τ)
    (hW : AEStronglyMeasurable W ((volume : Measure Space).prod τ))
    (hp : AEStronglyMeasurable p ((volume : Measure Space).prod τ))
    (hWrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, U t x = complexAffineVelocity (W (chart x, t)))
    (hPrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) :
    let μ := (volume : Measure Space).prod τ
    let f (z : Spacetime) := ‖W z‖ * |p z|
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ (eLpNorm U q τ).toReal * (eLpNorm P r τ).toReal := by
  intro μ f
  have hchart : MeasurePreserving (chart : V → Space) vol (volume : Measure Space) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hf : AEStronglyMeasurable f μ := by
    simpa only [f, Real.norm_eq_abs] using hW.norm.mul hp.norm
  have hnonneg (z : Spacetime) : 0 ≤ f z := mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have hSlice : ∀ᵐ t ∂τ, Integrable (fun x => f (x, t)) (volume : Measure Space) ∧
      (∫ x, f (x, t)) ≤ ‖U t‖ * ‖P t‖ := by
    filter_upwards [hf.prod_swap.prodMk_left, hWrep, hPrep] with t hMt hWt hPt
    let g (x : Space) := f (x, t)
    let a (x : V) := ‖U t x‖ * ‖P t x‖
    have hMeas : AEStronglyMeasurable (g ∘ chart) vol :=
      hMt.comp_quasiMeasurePreserving hchart.quasiMeasurePreserving
    have hPoint : ∀ᵐ x ∂vol, (g ∘ chart) x ≤ a x := by
      filter_upwards [hWt, hPt] with x hx hy
      change ‖W (chart x, t)‖ * |p (chart x, t)| ≤ ‖U t x‖ * ‖P t x‖
      rw [hx, hy]
      exact mul_le_mul (norm_le_complexAffineVelocity _) (Complex.abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _)
    obtain ⟨hi, hbound⟩ := integrable_and_integral_normProduct_le (Lp.memLp (U t)) (Lp.memLp (P t))
    have hg : Integrable (g ∘ chart) vol := hi.mono' hMeas (hPoint.mono fun x hx => by
      change ‖f (chart x, t)‖ ≤ a x
      rw [Real.norm_of_nonneg (hnonneg (chart x, t))]
      exact hx)
    refine ⟨(hchart.integrable_comp_emb chart.toHomeomorph.measurableEmbedding).mp hg, ?_⟩
    change (∫ x : Space, g x) ≤ ‖U t‖ * ‖P t‖
    rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding g, Lp.norm_def, Lp.norm_def]
    exact (integral_mono_ae hg hi hPoint).trans hbound
  let I (t : ℝ) := ∫ x : Space, f (x, t)
  have hI : AEStronglyMeasurable I τ := hf.prod_swap.integral_prod_right'
  have hI₀ (t : ℝ) : 0 ≤ I t := integral_nonneg fun x => hnonneg (x, t)
  obtain ⟨hTime, hTimeBound⟩ := integrable_and_integral_normProduct_le hU hP
  have hIInt : Integrable I τ := hTime.mono' hI (hSlice.mono fun t ht => by
    rw [Real.norm_of_nonneg (hI₀ t)]
    exact ht.2)
  have hNorm : (fun t => ∫ x : Space, ‖f (x, t)‖) = I := by
    funext t
    exact integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (hnonneg (x, t)))
  have hfInt : Integrable f μ := (integrable_prod_iff' hf).mpr
    ⟨hSlice.mono fun _ h => h.1, by rwa [hNorm]⟩
  refine ⟨hfInt, ?_⟩
  rw [integral_prod_symm _ hfInt]
  exact (integral_mono_ae hIInt hTime (hSlice.mono fun _ ht => ht.2)).trans hTimeBound

/-- Only the pressure term uses the mixed-time estimate. Transport
    and diffusion use the existing spacetime flux bound. -/
theorem integrable_and_integral_affineBoundaryFluxMagnitude_le_of_mixedTimePressure
    {τ : Measure ℝ} [SigmaFinite τ] {q r : ℝ≥0∞} [ENNReal.HolderConjugate q r]
    {F : ℝ → Space ≃L[ℝ] Space} {W v : Velocity} {p : Pressure} {ν γ M : ℝ}
    {U : ℝ → Packet} {P : ℝ → PressurePacket}
    (hM : 0 ≤ M) (hU : MemLp U q τ) (hP : MemLp P r τ)
    (hWrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, U t x = complexAffineVelocity (W (chart x, t)))
    (hPrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) :
    let μ := (volume : Measure Space).prod τ
    let C := max 1 ‖spatialTranspose‖ * M
    AEStronglyMeasurable (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) μ →
    (∀ᵐ z : Spacetime ∂μ, ‖(F z.2).symm.toContinuousLinearMap‖ ≤ M) →
    MemLp W 3 μ → MemLp v 3 μ → MemLp W 2 μ → MemLp (spatialFDeriv W) 2 μ →
    AEStronglyMeasurable p μ →
    Integrable (affineBoundaryFluxMagnitude F W v p ν γ) μ ∧
      (∫ z, affineBoundaryFluxMagnitude F W v p ν γ z ∂μ) ≤
        ((3 / 2 : ℝ) * C ^ 2) * ((eLpNorm v 3 μ).toReal * (eLpNorm W 3 μ).toReal ^ 2) +
        (|γ| * C ^ 2) * ((eLpNorm U q τ).toReal * (eLpNorm P r τ).toReal) +
        (9 * |ν| * C ^ 4) * ((eLpNorm W 2 μ).toReal * (eLpNorm (spatialFDeriv W) 2 μ).toReal) := by
  intro μ C hA hInv hW₃ hv hW₂ hG hp
  let f (z : Spacetime) := ‖W z‖ * |p z|
  let pressure (z : Spacetime) := |γ| * (‖affineSharp (F z.2) (W z)‖ * |p z|)
  let zeroPressure := affineBoundaryFluxMagnitude F W v 0 ν γ
  obtain ⟨hf, hfBound⟩ := integrable_and_integral_rootPressureVelocityProduct_le hU hP
    hW₃.aestronglyMeasurable hp hWrep hPrep
  obtain ⟨hzero, hzeroBound⟩ := integrable_and_integral_affineBoundaryFluxMagnitude_le
    (p := (0 : Pressure)) (q := 2) (r := 2) (γ := γ) (ν := ν) hM hA hInv hW₃ hv hW₂ MemLp.zero hW₂ hG
  obtain ⟨hSharp, _⟩ := memLp_and_eLpNorm_affineSharp_le_of_frame_bound hM hA hInv hW₂
  have hPressMeas : AEStronglyMeasurable pressure μ := by
    simpa only [pressure, Real.norm_eq_abs] using
      (hSharp.aestronglyMeasurable.norm.mul hp.norm).const_mul |γ|
  have hPress₀ (z : Spacetime) : 0 ≤ pressure z := by dsimp [pressure]; positivity
  have hPoint : ∀ᵐ z ∂μ, pressure z ≤ (|γ| * C ^ 2) * f z := by
    filter_upwards [hInv] with z hz
    let D := (F z.2).symm.toContinuousLinearMap
    let T := spatialTranspose D
    have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hM
    have hD : ‖D‖ ≤ C := hz.trans (le_mul_of_one_le_left hM (le_max_left _ _))
    have hT : ‖T‖ ≤ C := (spatialTranspose.le_opNorm D).trans
      (mul_le_mul (le_max_right _ _) hz (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
    have h : ‖affineSharp (F z.2) (W z)‖ ≤ C ^ 2 * ‖W z‖ := by
      change ‖D (T (W z))‖ ≤ _
      calc
        _ ≤ C * ‖T (W z)‖ := D.le_of_opNorm_le hD _
        _ ≤ C * (C * ‖W z‖) := mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT _) hC
        _ = _ := by ring
    calc
      pressure z ≤ |γ| * ((C ^ 2 * ‖W z‖) * |p z|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (abs_nonneg γ)
      _ = (|γ| * C ^ 2) * f z := by dsimp [f]; ring
  have hMajor : Integrable (fun z => (|γ| * C ^ 2) * f z) μ := hf.const_mul _
  have hPress : Integrable pressure μ := hMajor.mono' hPressMeas
    (hPoint.mono fun z hz => by rwa [Real.norm_of_nonneg (hPress₀ z)])
  have hEq : affineBoundaryFluxMagnitude F W v p ν γ = zeroPressure + pressure := by
    funext z
    simp only [zeroPressure, pressure, affineBoundaryFluxMagnitude, Pi.add_apply, Pi.zero_apply,
      abs_zero, mul_zero, add_zero]
    ring
  rw [hEq]
  refine ⟨hzero.add hPress, ?_⟩
  have hpBound : (∫ z, pressure z ∂μ) ≤ (|γ| * C ^ 2) * ∫ z, f z ∂μ := by
    rw [← integral_const_mul (|γ| * C ^ 2)]
    exact integral_mono_ae hPress hMajor hPoint
  have hzeroBound' : (∫ z, zeroPressure z ∂μ) ≤
      ((3 / 2 : ℝ) * C ^ 2) * ((eLpNorm v 3 μ).toReal * (eLpNorm W 3 μ).toReal ^ 2) +
      (9 * |ν| * C ^ 4) * ((eLpNorm W 2 μ).toReal * (eLpNorm (spatialFDeriv W) 2 μ).toReal) := by
    simpa only [zeroPressure, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] using hzeroBound
  change (∫ z, zeroPressure z + pressure z ∂μ) ≤ _
  have hzero' : Integrable zeroPressure μ := hzero
  rw [integral_add hzero' hPress]
  exact (add_le_add hzeroBound' (hpBound.trans (mul_le_mul_of_nonneg_left hfBound (by positivity)))).trans_eq
    (by ring)

/-- The mixed-time pressure budget gives the inverse-radius bound on the
    full signed boundary work of a fixed energy cutoff. -/
theorem affineCutoffBoundaryWork_interval_le_of_mixedTimePressure
    {a b ν γ : ℝ} (hab : a ≤ b)
    {χ : Space → ℝ} (hχ : Differentiable ℝ χ) (hχb : ∀ x, |χ x| ≤ 1)
    {D R M : ℝ} (hD : 0 ≤ D) (hR : 0 < R) (hgrad : ∀ x, ‖fderiv ℝ χ x‖ ≤ D)
    {q r : ℝ≥0∞} [ENNReal.HolderConjugate q r]
    {F : ℝ → Space ≃L[ℝ] Space} {W v : Velocity} {p : Pressure}
    {U : ℝ → Packet} {P : ℝ → PressurePacket} (hM : 0 ≤ M) :
    let τ := (volume : Measure ℝ).restrict (Ioc a b)
    let μ := (volume : Measure Space).prod τ
    let C := max 1 ‖spatialTranspose‖ * M
    MemLp U q τ → MemLp P r τ →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂vol, U t x = complexAffineVelocity (W (chart x, t))) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) →
    AEStronglyMeasurable (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) μ →
    (∀ᵐ z : Spacetime ∂μ, ‖(F z.2).symm.toContinuousLinearMap‖ ≤ M) →
    MemLp W 3 μ → MemLp v 3 μ → MemLp W 2 μ → MemLp (spatialFDeriv W) 2 μ →
    AEStronglyMeasurable p μ →
    AEStronglyMeasurable (affineCutoffBoundaryWork (scaledCutoff R χ) F W v p ν γ) μ →
    |∫ t in a..b, ∫ x, affineCutoffBoundaryWork (scaledCutoff R χ) F W v p ν γ (x, t)| ≤
      (2 * (R⁻¹ * D)) *
        (((3 / 2 : ℝ) * C ^ 2) * ((eLpNorm v 3 μ).toReal * (eLpNorm W 3 μ).toReal ^ 2) +
          (|γ| * C ^ 2) * ((eLpNorm U q τ).toReal * (eLpNorm P r τ).toReal) +
          (9 * |ν| * C ^ 4) * ((eLpNorm W 2 μ).toReal * (eLpNorm (spatialFDeriv W) 2 μ).toReal)) := by
  intro τ μ C hU hP hWrep hPrep hA hInv hW₃ hv hW₂ hG hp hMeas
  obtain ⟨hflux, hbudget⟩ := integrable_and_integral_affineBoundaryFluxMagnitude_le_of_mixedTimePressure
    (ν := ν) (γ := γ) hM hU hP hWrep hPrep hA hInv hW₃ hv hW₂ hG hp
  exact affineCutoffBoundaryWork_interval_le_of_flux_budget hab hχ hχb hD hR hgrad hMeas hflux hbudget

end NavierStokes
