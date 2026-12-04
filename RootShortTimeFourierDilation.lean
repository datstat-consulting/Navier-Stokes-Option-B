import AntiWick
import LacunaryCompactness

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "phaseVol" => (Measure.prod (volume : Measure V) volume)
local notation "Signal" => SignalL2 V

/-- Scalar dilation on Schwartz signals with its (L^2) amplitude. -/
noncomputable def rootSchwartzDilation (q : ℝ) (hq : 0 < q) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  (Real.sqrt (q ^ 3) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ((Units.mk0 q hq.ne') • ContinuousLinearEquiv.refl ℝ V)

theorem rootSchwartzDilation_apply (q : ℝ) (hq : 0 < q) (f : 𝓢(V, ℂ)) (x : V) :
    rootSchwartzDilation q hq f x = (Real.sqrt (q ^ 3) : ℂ) • f (q • x) := by
  simp only [rootSchwartzDilation, ContinuousLinearMap.smul_apply, SchwartzMap.smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, ContinuousLinearEquiv.smul_apply,
    ContinuousLinearEquiv.refl_apply, Units.val_mk0]

private theorem rootSchwartz_norm_sq (f : 𝓢(V, ℂ)) :
    ‖f.toLp 2 vol‖ ^ 2 = ∫ x : V, ‖f x‖ ^ 2 := by
  rw [← integral_sq_norm_lp_eq]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 vol] with x hx
  rw [hx]

private theorem norm_rootSchwartzDilation_toLp (q : ℝ) (hq : 0 < q) (f : 𝓢(V, ℂ)) :
    ‖(rootSchwartzDilation q hq f).toLp 2 vol‖ = ‖f.toLp 2 vol‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rootSchwartz_norm_sq, rootSchwartz_norm_sq]
  simp only [rootSchwartzDilation_apply, norm_smul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (pow_nonneg hq.le _)]
  rw [integral_const_mul, (volume : Measure V).integral_comp_smul_of_nonneg
    (fun x : V => ‖f x‖ ^ 2) q (hR := hq.le), show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace],
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'), one_mul]

private theorem rootSchwartz_denseRange : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 vol) :=
  SchwartzMap.denseRange_toLpCLM (by simp)

private noncomputable def rootScalarDilationL2Map (q : ℝ) (hq : 0 < q) : Signal →L[ℂ] Signal :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 vol).comp (rootSchwartzDilation q hq)).toLinearMap.extendOfNorm
    (SchwartzMap.toLpCLM ℂ ℂ 2 vol).toLinearMap

private theorem rootScalarDilationL2Map_toLp (q : ℝ) (hq : 0 < q) (f : 𝓢(V, ℂ)) :
    rootScalarDilationL2Map q hq (f.toLp 2 vol) = (rootSchwartzDilation q hq f).toLp 2 vol := by
  exact LinearMap.extendOfNorm_eq rootSchwartz_denseRange
    ⟨1, fun g => by simpa only [one_mul] using (norm_rootSchwartzDilation_toLp q hq g).le⟩ f

/-- The (L^2)-normalized spatial dilation on the entire signal space. -/
noncomputable def rootScalarDilationL2 (q : ℝ) (hq : 0 < q) : Signal →ₗᵢ[ℂ] Signal where
  toLinearMap := (rootScalarDilationL2Map q hq).toLinearMap
  norm_map' f := rootSchwartz_denseRange.induction_on f
    (isClosed_eq (rootScalarDilationL2Map q hq).continuous.norm continuous_norm) fun g => by
      change ‖rootScalarDilationL2Map q hq (g.toLp 2 vol)‖ = _
      rw [rootScalarDilationL2Map_toLp, norm_rootSchwartzDilation_toLp]
      rfl

theorem rootScalarDilationL2_toLp (q : ℝ) (hq : 0 < q) (f : 𝓢(V, ℂ)) :
    rootScalarDilationL2 q hq (f.toLp 2 vol) = (rootSchwartzDilation q hq f).toLp 2 vol :=
  rootScalarDilationL2Map_toLp q hq f

theorem lintegral_sq_rootSchwartzDilation (q : ℝ) (hq : 0 < q) (f : 𝓢(V, ℂ)) :
    (∫⁻ x : V, ‖rootSchwartzDilation q hq f x‖ₑ ^ (2 : ℕ)) =
      ∫⁻ x : V, ‖f x‖ₑ ^ (2 : ℕ) := by
  have hI (g : 𝓢(V, ℂ)) := (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).1
    (g.memLp 2 vol)
  have h := congrArg (fun r : ℝ => ENNReal.ofReal (r ^ (2 : ℕ))) (norm_rootSchwartzDilation_toLp q hq f)
  change ENNReal.ofReal (‖(rootSchwartzDilation q hq f).toLp 2 vol‖ ^ 2) =
    ENNReal.ofReal (‖f.toLp 2 vol‖ ^ 2) at h
  rw [rootSchwartz_norm_sq, rootSchwartz_norm_sq,
    ofReal_integral_eq_lintegral_ofReal (hI _) (Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (hI _) (Eventually.of_forall fun _ => sq_nonneg _)] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm] using h

/-- The phase change accompanying spatial dilation. Its determinant on
    position and frequency together is one. -/
noncomputable def rootPhaseDilation (q : ℝ) (z : V × V) : V × V := (q • z.1, q⁻¹ • z.2)

theorem measurePreserving_rootPhaseDilation (q : ℝ) (hq : 0 < q) :
    MeasurePreserving (rootPhaseDilation q) phaseVol phaseVol := by
  let L : V × V →ₗ[ℝ] V × V :=
    (q • (LinearMap.id : V →ₗ[ℝ] V)).prodMap (q⁻¹ • (LinearMap.id : V →ₗ[ℝ] V))
  have hdet : LinearMap.det L = 1 := by
    calc
      _ = q ^ 3 * (q⁻¹) ^ 3 := by simp [L, LinearMap.det_prodMap, LinearMap.det_smul, finrank_euclideanSpace]
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow]
  refine ⟨((continuous_const.smul continuous_fst).prodMk
    (continuous_const.smul continuous_snd)).measurable, ?_⟩
  change Measure.map L phaseVol = phaseVol
  have h := (phaseVol).map_linearMap_addHaar_eq_smul_addHaar (hdet.trans_ne one_ne_zero)
  simpa only [hdet, abs_one, inv_one, ENNReal.ofReal_one, one_smul] using h

set_option maxHeartbeats 1600000 in
/-- Normalizing the window and the signal cancels the spatial Jacobian
    in the short-time Fourier integral. -/
theorem shortTimeFourier_rootSchwartzDilation
    (q : ℝ) (hq : 0 < q) (ψ f : 𝓢(V, ℂ)) (z : V × V) :
    shortTimeFourier (rootSchwartzDilation q hq ψ) (rootSchwartzDilation q hq f) z =
      shortTimeFourier ψ f (rootPhaseDilation q z) := by
  let J (x : V) := (𝐞 (-⟪x, q⁻¹ • z.2⟫_ℝ) : ℂ) *
    ((starRingEnd ℂ) (ψ (x - q • z.1)) * f x)
  rw [shortTimeFourier_char_integral, shortTimeFourier_char_integral]
  change _ = ∫ x : V, J x
  have hAmp : (Real.sqrt (q ^ 3) : ℂ) * (Real.sqrt (q ^ 3) : ℂ) = ((q ^ 3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity)]
  have hpoint (x : V) :
      (𝐞 (-⟪x, z.2⟫_ℝ) : ℂ) *
        ((starRingEnd ℂ) (rootSchwartzDilation q hq ψ (x - z.1)) * rootSchwartzDilation q hq f x) =
        ((q ^ 3 : ℝ) : ℂ) * J (q • x) := by
    have hphase : ⟪q • x, q⁻¹ • z.2⟫_ℝ = ⟪x, z.2⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    simp only [J, rootSchwartzDilation_apply, smul_sub, smul_eq_mul, map_mul, Complex.conj_ofReal, hphase]
    rw [← hAmp]
    ring
  simp_rw [hpoint]
  calc
    _ = ((q ^ 3 : ℝ) : ℂ) * ∫ x : V, J (q • x) := integral_const_mul (μ := vol) _ _
    _ = _ := by
      rw [(volume : Measure V).integral_comp_smul_of_nonneg J q (hR := hq.le),
        show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace]]
      have hm : (q ^ 3)⁻¹ • (∫ x : V, J x) =
          (((q ^ 3)⁻¹ : ℝ) : ℂ) * (∫ x : V, J x) := Complex.real_smul
      exact (congrArg (fun z : ℂ => ((q ^ 3 : ℝ) : ℂ) * z) hm).trans (by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'),
          Complex.ofReal_one, one_mul])

/-- Transporting the window by normalized dilation gives exact
    covariance of the Hilbert-space phase analysis. -/
theorem shortTimeFourierIsometry_rootScalarDilation
    (q : ℝ) (hq : 0 < q) (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1) (f : Signal) :
    let ψq := rootSchwartzDilation q hq ψ
    let hψq := (lintegral_sq_rootSchwartzDilation q hq ψ).trans hψ
    shortTimeFourierIsometry ψq hψq (rootScalarDilationL2 q hq f) =
      Lp.compMeasurePreserving (rootPhaseDilation q) (measurePreserving_rootPhaseDilation q hq)
        (shortTimeFourierIsometry ψ hψ f) := by
  intro ψq hψq
  let U := rootScalarDilationL2 q hq
  let P : PhaseL2 V →ₗᵢ[ℂ] PhaseL2 V :=
    Lp.compMeasurePreservingₗᵢ ℂ (rootPhaseDilation q) (measurePreserving_rootPhaseDilation q hq)
  let Vψ := shortTimeFourierIsometry ψ hψ
  let Vq := shortTimeFourierIsometry ψq hψq
  change Vq (U f) = P (Vψ f)
  refine rootSchwartz_denseRange.induction_on f
    (isClosed_eq (Vq.continuous.comp U.continuous) (P.continuous.comp Vψ.continuous)) ?_
  intro g
  change Vq (U (g.toLp 2 vol)) = P (Vψ (g.toLp 2 vol))
  rw [show U (g.toLp 2 vol) = (rootSchwartzDilation q hq g).toLp 2 vol from rootScalarDilationL2_toLp q hq g]
  apply Lp.ext
  have h1 := shortTimeFourierIsometry_toLp ψq hψq (rootSchwartzDilation q hq g)
  have h2 := Lp.coeFn_compMeasurePreserving (Vψ (g.toLp 2 vol)) (measurePreserving_rootPhaseDilation q hq)
  have h3 := (shortTimeFourierIsometry_toLp ψ hψ g).comp_tendsto
    (measurePreserving_rootPhaseDilation q hq).quasiMeasurePreserving.tendsto_ae
  have he : shortTimeFourier ψq (rootSchwartzDilation q hq g) =ᵐ[phaseVol]
      shortTimeFourier ψ g ∘ rootPhaseDilation q :=
    Eventually.of_forall (shortTimeFourier_rootSchwartzDilation q hq ψ g)
  exact h1.trans (he.trans (h3.symm.trans h2.symm))

/-- Anti-Wick matrix elements agree exactly when the signal, window,
    and phase-space mask are all transported by the scalar dilation. -/
theorem shortTimeAntiWick_rootScalarDilation_inner
    (q : ℝ) (hq : 0 < q) (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {a : V × V → ℝ} (ha : Measurable a) (hb : ∀ z, |a z| ≤ 1) (f g : Signal) :
    let ψq := rootSchwartzDilation q hq ψ
    let hψq := (lintegral_sq_rootSchwartzDilation q hq ψ).trans hψ
    let hκ := measurePreserving_rootPhaseDilation q hq
    ⟪shortTimeAntiWick ψq hψq (a ∘ rootPhaseDilation q) (ha.comp hκ.measurable)
      (fun z => hb (rootPhaseDilation q z)) (rootScalarDilationL2 q hq f),
      rootScalarDilationL2 q hq g⟫_ℂ = ⟪shortTimeAntiWick ψ hψ a ha hb f, g⟫_ℂ := by
  intro ψq hψq hκ
  let U := rootScalarDilationL2 q hq
  let P : PhaseL2 V →ₗᵢ[ℂ] PhaseL2 V := Lp.compMeasurePreservingₗᵢ ℂ (rootPhaseDilation q) hκ
  let Vψ := shortTimeFourierIsometry ψ hψ
  let Vq := shortTimeFourierIsometry ψq hψq
  let T : PhaseL2 V →L[ℂ] PhaseL2 V := realL2Multiplier a ha hb
  let Tq : PhaseL2 V →L[ℂ] PhaseL2 V := realL2Multiplier (a ∘ rootPhaseDilation q) (ha.comp hκ.measurable)
    (fun z => hb (rootPhaseDilation q z))
  have hcov (w : Signal) : Vq (U w) = P (Vψ w) :=
    shortTimeFourierIsometry_rootScalarDilation q hq ψ hψ w
  have hmul (w : PhaseL2 V) : Tq (P w) = P (T w) := by
    apply Lp.ext
    have h1 := coeFn_realL2Multiplier (ha.comp hκ.measurable) (fun z => hb (rootPhaseDilation q z)) (P w)
    have h2 := Lp.coeFn_compMeasurePreserving w hκ
    have h3 := (coeFn_realL2Multiplier ha hb w).comp_tendsto hκ.quasiMeasurePreserving.tendsto_ae
    have h4 := Lp.coeFn_compMeasurePreserving (T w) hκ
    filter_upwards [h1, h2, h3, h4] with z hz hP hT hPT
    change Tq (P w) z = _ at hz
    change P w z = _ at hP
    change T w (rootPhaseDilation q z) = _ at hT
    change P (T w) z = _ at hPT
    rw [hz, hP, hPT]
    exact hT.symm
  simp only [shortTimeAntiWick, antiWick, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  change ⟪Tq (Vq (U f)), Vq (U g)⟫_ℂ = ⟪T (Vψ f), Vψ g⟫_ℂ
  rw [hcov f, hcov g, hmul]
  exact P.inner_map_map _ _

end NavierStokes
