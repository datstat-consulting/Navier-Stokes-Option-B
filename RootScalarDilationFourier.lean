import RootShortTimeFourierDilation
import RootForceHomogeneousScaling

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => SignalL2 V

theorem quasiMeasurePreserving_rootScalarDilation (q : ℝ) (hq : 0 < q) :
    Measure.QuasiMeasurePreserving (fun x : V => q • x) vol vol := by
  let L := q • (LinearMap.id : V →ₗ[ℝ] V)
  have hdet : LinearMap.det L ≠ 0 := by
    simp [L, LinearMap.det_smul, hq.ne']
  refine ⟨(continuous_const.smul continuous_id).measurable, ?_⟩
  change Measure.map L vol ≪ vol
  rw [(volume : Measure V).map_linearMap_addHaar_eq_smul_addHaar hdet]
  intro s hs
  simp only [Measure.smul_apply, hs, smul_zero]

private theorem memLp_rootScalarDilation (q : ℝ) (hq : 0 < q) (u : Signal) :
    MemLp (fun x : V => (Real.sqrt (q ^ 3) : ℂ) • u (q • x)) 2 vol := by
  have hm := ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
    (quasiMeasurePreserving_rootScalarDilation q hq)).const_smul (Real.sqrt (q ^ 3) : ℂ)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  change Integrable (fun x : V => ‖(Real.sqrt (q ^ 3) : ℂ) • u (q • x)‖ ^ 2) vol
  simp only [norm_smul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (pow_nonneg hq.le _)]
  have hI := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  exact (hI.comp_smul hq.ne').const_mul _

private noncomputable def rootScalarDilationRaw (q : ℝ) (hq : 0 < q) (u : Signal) : Signal :=
  (memLp_rootScalarDilation q hq u).toLp (fun x : V => (Real.sqrt (q ^ 3) : ℂ) • u (q • x))

private theorem coeFn_rootScalarDilationRaw (q : ℝ) (hq : 0 < q) (u : Signal) :
    (rootScalarDilationRaw q hq u : V → ℂ) =ᵐ[vol]
      fun x => (Real.sqrt (q ^ 3) : ℂ) • u (q • x) :=
  (memLp_rootScalarDilation q hq u).coeFn_toLp

private theorem norm_rootScalarDilationRaw (q : ℝ) (hq : 0 < q) (u : Signal) :
    ‖rootScalarDilationRaw q hq u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← integral_sq_norm_lp_eq, ← integral_sq_norm_lp_eq]
  calc
    _ = ∫ x : V, ‖(Real.sqrt (q ^ 3) : ℂ) • u (q • x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [coeFn_rootScalarDilationRaw q hq u] with x hx
      rw [hx]
    _ = _ := by
      simp only [norm_smul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (pow_nonneg hq.le _)]
      rw [integral_const_mul, (volume : Measure V).integral_comp_smul_of_nonneg
        (fun x : V => ‖u x‖ ^ 2) q (hR := hq.le),
        show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace], smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hq.ne'), one_mul]

private theorem rootScalarDilationRaw_sub (q : ℝ) (hq : 0 < q) (u v : Signal) :
    rootScalarDilationRaw q hq (u - v) = rootScalarDilationRaw q hq u - rootScalarDilationRaw q hq v := by
  apply Lp.ext
  have hs := (Lp.coeFn_sub u v).comp_tendsto (quasiMeasurePreserving_rootScalarDilation q hq).tendsto_ae
  filter_upwards [coeFn_rootScalarDilationRaw q hq (u - v), coeFn_rootScalarDilationRaw q hq u,
    coeFn_rootScalarDilationRaw q hq v,
    Lp.coeFn_sub (rootScalarDilationRaw q hq u) (rootScalarDilationRaw q hq v), hs] with x hsub hu hv hsum hx
  change (u - v) (q • x) = u (q • x) - v (q • x) at hx
  rw [hsub, hsum, Pi.sub_apply, hu, hv, hx, smul_sub]

/-- On an arbitrary (L^2) signal the normalized dilation is the usual
    pointwise scaled pullback almost everywhere. -/
theorem coeFn_rootScalarDilationL2 (q : ℝ) (hq : 0 < q) (u : Signal) :
    (rootScalarDilationL2 q hq u : V → ℂ) =ᵐ[vol]
      fun x => (Real.sqrt (q ^ 3) : ℂ) • u (q • x) := by
  have hcont : Continuous (rootScalarDilationRaw q hq) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← rootScalarDilationRaw_sub,
        norm_rootScalarDilationRaw]).continuous
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 vol) := SchwartzMap.denseRange_toLpCLM (by simp)
  have he : rootScalarDilationL2 q hq u = rootScalarDilationRaw q hq u := by
    refine hd.induction_on u (isClosed_eq (rootScalarDilationL2 q hq).continuous hcont) ?_
    intro f
    change rootScalarDilationL2 q hq (f.toLp 2 vol) = _
    rw [rootScalarDilationL2_toLp]
    apply Lp.ext
    have h := (f.coeFn_toLp 2 vol).comp_tendsto (quasiMeasurePreserving_rootScalarDilation q hq).tendsto_ae
    filter_upwards [(rootSchwartzDilation q hq f).coeFn_toLp 2 vol,
      coeFn_rootScalarDilationRaw q hq (f.toLp 2 vol), h] with x h₁ h₂ h₃
    change (f.toLp 2 vol) (q • x) = f (q • x) at h₃
    change ((rootSchwartzDilation q hq f).toLp 2 vol) x = rootScalarDilationRaw q hq (f.toLp 2 vol) x
    rw [h₁, h₂, h₃, rootSchwartzDilation_apply]
  rw [he]
  exact coeFn_rootScalarDilationRaw q hq u

private theorem rootScalarDilation_amplitude_mul_inv (q : ℝ) (hq : 0 < q) :
    (Real.sqrt (q ^ 3) : ℂ) * (Real.sqrt ((q⁻¹) ^ 3) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, inv_pow, Real.sqrt_inv,
    mul_inv_cancel₀ (Real.sqrt_pos.2 (pow_pos hq _)).ne', Complex.ofReal_one]

theorem rootScalarDilationL2_inv_right (q : ℝ) (hq : 0 < q) (u : Signal) :
    rootScalarDilationL2 q hq (rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) u) = u := by
  apply Lp.ext
  have h := (coeFn_rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) u).comp_tendsto
    (quasiMeasurePreserving_rootScalarDilation q hq).tendsto_ae
  filter_upwards [coeFn_rootScalarDilationL2 q hq (rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) u),
    h] with x h₁ h₂
  change rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) u (q • x) =
    (Real.sqrt ((q⁻¹) ^ 3) : ℂ) • u (q⁻¹ • (q • x)) at h₂
  rw [h₁, h₂, smul_smul, rootScalarDilation_amplitude_mul_inv q hq, one_smul,
    smul_smul, inv_mul_cancel₀ hq.ne', one_smul]

private theorem fourier_rootSchwartzDilation (q : ℝ) (hq : 0 < q) (f : 𝓢(V, ℂ)) :
    (𝓕 (rootSchwartzDilation q hq f) : 𝓢(V, ℂ)) =
      rootSchwartzDilation q⁻¹ (inv_pos.mpr hq) (𝓕 f) := by
  let c : ℂ := Real.sqrt ((q⁻¹) ^ 3)
  have hAmp : c * ((q ^ 3 : ℝ) : ℂ) = (Real.sqrt (q ^ 3) : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, inv_pow, Real.sqrt_inv]
    have h := Real.sq_sqrt (pow_nonneg hq.le 3)
    apply congrArg Complex.ofReal
    calc
      _ = (Real.sqrt (q ^ 3))⁻¹ * (Real.sqrt (q ^ 3)) ^ 2 :=
        congrArg (fun x : ℝ => (Real.sqrt (q ^ 3))⁻¹ * x) h.symm
      _ = _ := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (pow_pos hq 3)).ne', one_mul]
  have hEq : (rootSchwartzDilation q hq f : V → ℂ) = c • rootForceSpatialScale q (f : V → ℂ) := by
    funext x
    rw [rootSchwartzDilation_apply, Pi.smul_apply, rootForceSpatialScale, smul_smul, hAmp]
  ext ξ
  have hF := congrFun
    (VectorFourier.fourierIntegral_const_smul Real.fourierChar vol (innerₗ V)
      (rootForceSpatialScale q (f : V → ℂ)) c) ξ
  change (𝓕 (c • rootForceSpatialScale q (f : V → ℂ))) ξ =
    (c • (𝓕 (rootForceSpatialScale q (f : V → ℂ)))) ξ at hF
  rw [rootSchwartzDilation_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    hEq, hF, Pi.smul_apply, fourier_rootForceSpatialScale hq]

/-- Fourier transformation turns spatial dilation into inverse dilation. -/
theorem fourier_rootScalarDilationL2 (q : ℝ) (hq : 0 < q) (u : Signal) :
    (𝓕 (rootScalarDilationL2 q hq u) : Signal) =
      rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) (𝓕 u) := by
  let A := Lp.fourierTransformₗᵢ V ℂ
  let D := rootScalarDilationL2 q hq
  let D' := rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq)
  change A (D u) = D' (A u)
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 vol) := SchwartzMap.denseRange_toLpCLM (by simp)
  refine hd.induction_on u (isClosed_eq (A.continuous.comp D.continuous)
    (D'.continuous.comp A.continuous)) ?_
  intro f
  change (𝓕 (rootScalarDilationL2 q hq (f.toLp 2 vol)) : Signal) =
    rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) (𝓕 (f.toLp 2 vol))
  rw [rootScalarDilationL2_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
    rootScalarDilationL2_toLp, fourier_rootSchwartzDilation]

/-- The normalized spatial dilation intertwines the transported anti-Wick operator. -/
theorem shortTimeAntiWick_rootScalarDilation_apply
    (q : ℝ) (hq : 0 < q) (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {a : V × V → ℝ} (ha : Measurable a) (hb : ∀ z, |a z| ≤ 1) (f : Signal) :
    let ψq := rootSchwartzDilation q hq ψ
    let hψq := (lintegral_sq_rootSchwartzDilation q hq ψ).trans hψ
    let hκ := measurePreserving_rootPhaseDilation q hq
    shortTimeAntiWick ψq hψq (a ∘ rootPhaseDilation q) (ha.comp hκ.measurable)
      (fun z => hb (rootPhaseDilation q z)) (rootScalarDilationL2 q hq f) =
      rootScalarDilationL2 q hq (shortTimeAntiWick ψ hψ a ha hb f) := by
  intro ψq hψq hκ
  let A := shortTimeAntiWick ψq hψq (a ∘ rootPhaseDilation q) (ha.comp hκ.measurable)
    (fun z => hb (rootPhaseDilation q z)) (rootScalarDilationL2 q hq f)
  let B := rootScalarDilationL2 q hq (shortTimeAntiWick ψ hψ a ha hb f)
  have hp (g : Signal) : ⟪A, g⟫_ℂ = ⟪B, g⟫_ℂ := by
    rw [← rootScalarDilationL2_inv_right q hq g]
    exact (shortTimeAntiWick_rootScalarDilation_inner q hq ψ hψ ha hb f
      (rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) g)).trans ((rootScalarDilationL2 q hq).inner_map_map _ _).symm
  have hz : ⟪A - B, A - B⟫_ℂ = 0 := by rw [inner_sub_left, hp, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end NavierStokes
