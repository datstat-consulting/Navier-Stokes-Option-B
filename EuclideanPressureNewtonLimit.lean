import EuclideanPressureHeatDerivative

/-!
# Newton pressure as an integral of heat derivatives

Away from the origin the Gaussian derivatives have an integrable majorant
uniform on a spatial neighbourhood. Differentiation under the heat-time
integral then identifies the regularized pressure kernel's limit.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

private noncomputable def heatTimeMajorant (m : ℕ) (ρ t : ℝ) : ℝ :=
  t ^ (-((3 + m : ℕ) : ℝ) / 2) * Real.exp (-(ρ ^ 2 / 8) * t⁻¹)

private theorem inv_image_pos : (fun t : ℝ => t⁻¹) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    change 0 < s⁻¹
    exact inv_pos.mpr hs
  · intro ht
    refine ⟨t⁻¹, ?_, inv_inv t⟩
    change 0 < t⁻¹
    exact inv_pos.mpr ht

private theorem hasDerivWithinAt_inv_on_pos (t : ℝ) (ht : t ∈ Ioi 0) :
    HasDerivWithinAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) (Ioi 0) t :=
  (hasDerivAt_inv (ne_of_gt ht)).hasDerivWithinAt

private theorem inverse_heatTimeMajorant (m : ℕ) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    |-(t ^ 2)⁻¹| • heatTimeMajorant m ρ t⁻¹ =
      t ^ (((3 + m : ℕ) : ℝ) / 2 - 2) * Real.exp (-(ρ ^ 2 / 8) * t) := by
  rw [heatTimeMajorant, inv_inv, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)),
    smul_eq_mul, neg_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg,
    ← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le, ← mul_assoc, ← Real.rpow_add ht]
  congr 2
  norm_num
  ring

private theorem integrableOn_heatTimeMajorant (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (heatTimeMajorant m ρ) (Ioi 0) := by
  let a : ℝ := ((3 + m : ℕ) : ℝ) / 2
  let b : ℝ := ρ ^ 2 / 8
  have ha : 1 < a := by
    dsimp only [a]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb : 0 < b := by dsimp only [b]; positivity
  have hc := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hasDerivWithinAt_inv_on_pos inv_injective.injOn (heatTimeMajorant m ρ)
  rw [inv_image_pos] at hc
  apply hc.mpr
  have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (show -1 < a - 2 by linarith)
    (le_rfl : (1 : ℝ) ≤ 1) hb
  apply hg.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  rw [Real.rpow_one, inverse_heatTimeMajorant m ρ ht]

private theorem integral_heatTimeMajorant (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    let q : ℝ := ((1 + m : ℕ) : ℝ) / 2
    (∫ t in Ioi 0, heatTimeMajorant m ρ t) = 8 ^ q * Real.Gamma q * ρ⁻¹ ^ (1 + m) := by
  intro q
  let a : ℝ := ((3 + m : ℕ) : ℝ) / 2
  let b : ℝ := ρ ^ 2 / 8
  have haq : a - 2 + 1 = q := by dsimp only [a, q]; push_cast; ring
  have hq : 0 < q := by dsimp only [q]; positivity
  have ha : -1 < a - 2 := by linarith
  have hb : 0 < b := by dsimp only [b]; positivity
  have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hasDerivWithinAt_inv_on_pos inv_injective.injOn (heatTimeMajorant m ρ)
  rw [inv_image_pos] at hc
  have hpow : b ^ (-q) = (8 : ℝ) ^ q * ρ⁻¹ ^ (1 + m) := by
    dsimp only [b]
    rw [Real.div_rpow (sq_nonneg _) (by norm_num), ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]
    have hExponent : (↑(2 : ℕ) : ℝ) * -q = -((1 + m : ℕ) : ℝ) := by dsimp only [q]; norm_num; ring
    rw [hExponent, Real.rpow_neg hρ.le, Real.rpow_natCast, ← inv_pow,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul, mul_comm]
  calc
    _ = ∫ t in Ioi 0, t ^ (a - 2) * Real.exp (-b * t ^ (1 : ℝ)) := by
      refine hc.trans (integral_congr_ae ?_)
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        simpa only [Real.rpow_one] using inverse_heatTimeMajorant m ρ ht
    _ = b ^ (-q) * Real.Gamma q := by
      simpa only [haq, div_one, one_mul, mul_one] using
        integral_rpow_mul_exp_neg_mul_rpow (p := 1) (by norm_num) ha hb
    _ = _ := by rw [hpow]; ring

private theorem exists_heatKernel_time_majorant (ds : List V) :
    ∃ C ≥ 0, ∀ ρ : ℝ, 0 ≤ ρ → ∀ t : ℝ, 0 < t → ∀ x : V, ρ ≤ ‖x‖ →
      ‖euclideanHeatKernelDirectionalDerivatives t ds x‖ ≤ C * heatTimeMajorant ds.length ρ t := by
  obtain ⟨C, hC, hb⟩ := exists_norm_euclideanHeatKernelDirectionalDerivatives_le ds
  refine ⟨C, hC, fun ρ hρ t ht x hx => (hb t ht x).trans ?_⟩
  rw [heatTimeMajorant]
  apply mul_le_mul_of_nonneg_left _ hC
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ hx 2) (by norm_num)) (inv_nonneg.mpr ht.le))

/-- The time-integrated Gaussian derivative of order `m` is bounded by the
    inverse `1 + m` power of the displacement, uniformly in the cutoff. -/
theorem exists_norm_integral_heatKernelDirectionalDerivatives_time_le (ds : List V) :
    ∃ C ≥ 0, ∀ ε ≥ 0, ∀ x : V, x ≠ 0 →
      ‖∫ t in Ioi ε, euclideanHeatKernelDirectionalDerivatives t ds x‖ ≤
        C * ‖x‖⁻¹ ^ (1 + ds.length) := by
  obtain ⟨C, hC, hb⟩ := exists_heatKernel_time_majorant ds
  let q : ℝ := ((1 + ds.length : ℕ) : ℝ) / 2
  have hq : 0 < q := by dsimp only [q]; positivity
  refine ⟨C * (8 ^ q * Real.Gamma q), mul_nonneg hC
    (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos hq).le), fun ε hε x hx => ?_⟩
  have hnorm := norm_pos_iff.mpr hx
  have hI : IntegrableOn (fun t => C * heatTimeMajorant ds.length ‖x‖ t) (Ioi 0) :=
    (integrableOn_heatTimeMajorant ds.length hnorm).const_mul C
  have hsub : Ioi ε ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hε
  calc
    _ ≤ ∫ t in Ioi ε, C * heatTimeMajorant ds.length ‖x‖ t :=
      norm_integral_le_of_norm_le (hI.mono_set hsub)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb ‖x‖ hnorm.le t (hsub ht) x le_rfl)
    _ ≤ ∫ t in Ioi 0, C * heatTimeMajorant ds.length ‖x‖ t := by
      apply setIntegral_mono_set hI ?_ (.of_forall hsub)
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
      exact mul_nonneg hC (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
    _ = _ := by
      calc
        _ = C * (∫ t in Ioi 0, heatTimeMajorant ds.length ‖x‖ t) := integral_const_mul C _
        _ = _ := by rw [integral_heatTimeMajorant ds.length hnorm]; ring

private theorem continuousOn_heatKernel_time (ds : List V) (x : V) :
    ContinuousOn (fun t : ℝ => euclideanHeatKernelDirectionalDerivatives t ds x) (Ioi 0) :=
  (continuousOn_euclideanHeatKernelDirectionalDerivatives ds).comp
    ((continuous_id.prodMk continuous_const).continuousOn) (fun _ ht => ⟨ht, mem_univ x⟩)

theorem integrableOn_heatKernelDirectionalDerivatives_time (ds : List V) {x : V} (hx : x ≠ 0) :
    IntegrableOn (fun t => euclideanHeatKernelDirectionalDerivatives t ds x) (Ioi 0) := by
  obtain ⟨C, _, hb⟩ := exists_heatKernel_time_majorant ds
  have hnorm := norm_pos_iff.mpr hx
  apply ((integrableOn_heatTimeMajorant ds.length hnorm).const_mul C).mono'
    ((continuousOn_heatKernel_time ds x).aestronglyMeasurable measurableSet_Ioi)
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb ‖x‖ hnorm.le t ht x le_rfl

private theorem exists_fderiv_heatKernel_time_majorant (ds : List V) :
    ∃ C ≥ 0, ∀ ρ : ℝ, 0 ≤ ρ → ∀ t : ℝ, 0 < t → ∀ x : V, ρ ≤ ‖x‖ →
      ‖fderiv ℝ (euclideanHeatKernelDirectionalDerivatives t ds) x‖ ≤ C * heatTimeMajorant (ds.length + 1) ρ t := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  choose C hC hb using fun i : Fin 3 => exists_heatKernel_time_majorant (e i :: ds)
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun ρ hρ t ht x hx => ?_⟩
  calc
    _ ≤ ∑ i, ‖(fderiv ℝ (euclideanHeatKernelDirectionalDerivatives t ds) x) (e i)‖ :=
      euclidean_norm_clm_le_basis_sum _
    _ ≤ ∑ i, C i * heatTimeMajorant (ds.length + 1) ρ t := by
      apply Finset.sum_le_sum
      intro i _
      exact hb i ρ hρ t ht x hx
    _ = _ := (Finset.sum_mul _ _ _).symm

private noncomputable def integratedHeatKernel (ds : List V) (x : V) : ℂ :=
  ∫ t in Ioi 0, euclideanHeatKernelDirectionalDerivatives t ds x

private theorem hasFDerivAt_integratedHeatKernel (ds : List V) {x : V} (hx : x ≠ 0) :
    HasFDerivAt (integratedHeatKernel ds)
      (∫ t in Ioi 0, fderiv ℝ (euclideanHeatKernelDirectionalDerivatives t ds) x) x ∧
    IntegrableOn (fun t => fderiv ℝ (euclideanHeatKernelDirectionalDerivatives t ds) x) (Ioi 0) := by
  let ρ := ‖x‖ / 2
  let O := Metric.ball x ρ
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F' (y : V) (t : ℝ) := fderiv ℝ (euclideanHeatKernelDirectionalDerivatives t ds) y
  have hρ : 0 < ρ := half_pos (norm_pos_iff.mpr hx)
  have hO : O ∈ 𝓝 x := Metric.ball_mem_nhds _ hρ
  have hdist (y : V) (hy : y ∈ O) : ρ ≤ ‖y‖ := by
    have h₁ : ‖x - y‖ < ρ := by
      simpa only [O, Metric.mem_ball, dist_eq_norm, norm_sub_rev x y] using hy
    have h₂ := norm_sub_norm_le x y
    dsimp only [ρ] at *
    linarith
  obtain ⟨C, _, hb⟩ := exists_fderiv_heatKernel_time_majorant ds
  have hbound : ∀ᵐ t ∂μ, ∀ y ∈ O, ‖F' y t‖ ≤ C * heatTimeMajorant (ds.length + 1) ρ t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht y hy => hb ρ hρ.le t ht y (hdist y hy)
  have hmajor := (integrableOn_heatTimeMajorant (ds.length + 1) hρ).const_mul C
  have hF'meas : AEStronglyMeasurable (F' x) μ :=
    (continuousOn_fderiv_euclideanHeatKernelDirectionalDerivatives_time ds x).aestronglyMeasurable
      measurableSet_Ioi
  have hFmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun t => euclideanHeatKernelDirectionalDerivatives t ds y) μ :=
    .of_forall fun y => (continuousOn_heatKernel_time ds y).aestronglyMeasurable measurableSet_Ioi
  have hdiff : ∀ᵐ t ∂μ, ∀ y ∈ O,
      HasFDerivAt (euclideanHeatKernelDirectionalDerivatives t ds) (F' y t) y :=
    .of_forall fun t y _ =>
      ((contDiff_euclideanHeatKernelDirectionalDerivatives t ds).differentiable (by simp) y).hasFDerivAt
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le hO hFmeas
    (integrableOn_heatKernelDirectionalDerivatives_time ds hx) hF'meas hbound hmajor hdiff, ?_⟩
  exact hmajor.mono' hF'meas (hbound.mono fun t ht => ht x (Metric.mem_ball_self hρ))

private theorem directionalDerivative_integratedHeatKernel (d : V) (ds : List V) {x : V} (hx : x ≠ 0) :
    fderiv ℝ (integratedHeatKernel ds) x d = integratedHeatKernel (d :: ds) x := by
  obtain ⟨h, hI⟩ := hasFDerivAt_integratedHeatKernel ds hx
  rw [h.fderiv]
  exact ((ContinuousLinearMap.apply ℝ ℂ d).integral_comp_comm hI).symm

private noncomputable def newtonPotentialDirectionalDerivatives : List V → V → ℝ
  | [] => newtonPotential
  | d :: ds => fun x => fderiv ℝ (newtonPotentialDirectionalDerivatives ds) x d

private theorem contDiffAt_newtonPotentialDirectionalDerivatives (ds : List V) {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (newtonPotentialDirectionalDerivatives ds) x := by
  induction ds with
  | nil =>
    have hnorm : ContDiffAt ℝ ∞ (fun y : V => ‖y‖) x := contDiffAt_id.norm ℝ hx
    exact (contDiffAt_const.mul hnorm).inv
      (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hx))
  | cons d ds ih =>
    exact (ih.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const

private theorem integratedHeatKernel_eq_newtonPotentialDirectionalDerivatives (ds : List V)
    {x : V} (hx : x ≠ 0) :
    integratedHeatKernel ds x = (newtonPotentialDirectionalDerivatives ds x : ℂ) := by
  induction ds generalizing x with
  | nil =>
    calc
      _ = Complex.ofRealCLM (∫ t in Ioi 0, euclideanPressureHeatKernel t x) :=
        Complex.ofRealCLM.integral_comp_comm (integrableOn_euclideanPressureHeatKernel hx)
      _ = _ := by rw [integral_euclideanPressureHeatKernel_eq_newtonPotential hx]; rfl
  | cons d ds ih =>
    have hne : ∀ᶠ y : V in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
    have hnear : integratedHeatKernel ds =ᶠ[𝓝 x] (fun y => (newtonPotentialDirectionalDerivatives ds y : ℂ)) :=
      hne.mono fun y hy => ih hy
    have hdiff : DifferentiableAt ℝ (newtonPotentialDirectionalDerivatives ds) x :=
      (contDiffAt_newtonPotentialDirectionalDerivatives ds hx).differentiableAt (by simp)
    have h := Complex.ofRealCLM.hasFDerivAt.comp x hdiff.hasFDerivAt
    rw [← directionalDerivative_integratedHeatKernel d ds hx, hnear.fderiv_eq]
    exact congrArg (fun A : V →L[ℝ] ℂ => A d) h.fderiv

/-- The integral of three spatial derivatives of the heat kernel agrees with
    the Newton pressure-gradient kernel at every nonzero displacement. -/
theorem integral_heatKernelDirectionalDerivatives_eq_newtonPressureGradientKernel
    (i j k : Fin 3) {x : V} (hx : x ≠ 0) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    (∫ t in Ioi 0, euclideanHeatKernelDirectionalDerivatives t [e k, e i, e j] x) =
      (newtonPressureGradientKernel i j k x : ℂ) :=
  integratedHeatKernel_eq_newtonPotentialDirectionalDerivatives
    [EuclideanSpace.basisFun (Fin 3) ℝ k, EuclideanSpace.basisFun (Fin 3) ℝ i,
      EuclideanSpace.basisFun (Fin 3) ℝ j] hx

/-- Removing the positive heat-time cutoff recovers the Newton kernel at
    each displacement away from the singularity. -/
theorem tendsto_regularizedEuclideanPressureGradientKernel (i j k : Fin 3) {x : V} (hx : x ≠ 0) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    Tendsto (fun ε : ℝ => regularizedEuclideanPressureGradientKernel ε (e k) (e i) (e j) x)
      (𝓝[>] 0) (𝓝 (newtonPressureGradientKernel i j k x : ℂ)) := by
  intro e
  let K (t : ℝ) := euclideanHeatKernelDirectionalDerivatives t [e k, e i, e j] x
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hI : Integrable K μ := integrableOn_heatKernelDirectionalDerivatives_time _ hx
  have hlim : Tendsto (fun ε : ℝ => ∫ t, (Ioi ε).indicator K t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, K t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖K t‖)
    · exact .of_forall fun ε => hI.aestronglyMeasurable.indicator measurableSet_Ioi
    · refine .of_forall fun ε => .of_forall fun t => ?_
      by_cases ht : t ∈ Ioi ε
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, norm_zero]
        exact norm_nonneg _
    · exact hI.norm
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
      apply tendsto_const_nhds.congr'
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds ht)] with ε hε
      exact (indicator_of_mem hε _).symm
  have heq : (∫ t, K t ∂μ) = (newtonPressureGradientKernel i j k x : ℂ) :=
    integral_heatKernelDirectionalDerivatives_eq_newtonPressureGradientKernel i j k hx
  rw [← heq]
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  rw [integral_indicator measurableSet_Ioi]
  change (∫ t in Ioi ε, K t ∂μ) = ∫ t in Ioi ε, K t
  rw [show μ.restrict (Ioi ε) = (volume : Measure ℝ).restrict (Ioi ε) by
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hε.le)]]

theorem measurable_regularizedEuclideanPressureGradientKernel {ε : ℝ} (hε : 0 ≤ ε)
    (d₁ d₂ d₃ : V) : Measurable (regularizedEuclideanPressureGradientKernel ε d₁ d₂ d₃) := by
  classical
  let U := Ioi (0 : ℝ) ×ˢ (univ : Set V)
  let H (t : ℝ) (x : V) := U.piecewise
    (fun z => euclideanHeatKernelDirectionalDerivatives z.1 [d₁, d₂, d₃] z.2) (fun _ => 0) (t, x)
  have hH : Measurable (Function.uncurry H) :=
    (continuousOn_euclideanHeatKernelDirectionalDerivatives [d₁, d₂, d₃]).measurable_piecewise
      continuousOn_const (measurableSet_Ioi.prod MeasurableSet.univ)
  have heq : (fun x => ∫ t in Ioi ε, H t x) = regularizedEuclideanPressureGradientKernel ε d₁ d₂ d₃ := by
    funext x
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi ε))] with t ht
    exact Set.piecewise_eq_of_mem U _ _ ⟨lt_of_le_of_lt hε ht, mem_univ x⟩
  rw [← heq]
  exact (hH.stronglyMeasurable.integral_prod_left).measurable

/-- The cutoff can be removed inside the exterior stress integral. The
    inverse fourth power of the separation dominates the third derivative. -/
theorem tendsto_exterior_regularizedEuclideanPressureGradientKernel
    (i j k : Fin 3) {A : Set V} (hA : MeasurableSet A) {x : V} {S : V → ℂ}
    (hsep : ∀ y ∈ A, x - y ≠ 0) (hS : AEStronglyMeasurable S ((volume : Measure V).restrict A))
    (hweight : IntegrableOn (fun y => ‖x - y‖⁻¹ ^ 4 * ‖S y‖) A) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    Tendsto (fun ε : ℝ => ∫ y in A,
      regularizedEuclideanPressureGradientKernel ε (e k) (e i) (e j) (x - y) * S y)
      (𝓝[>] 0) (𝓝 (∫ y in A, (newtonPressureGradientKernel i j k (x - y) : ℂ) * S y)) := by
  intro e
  obtain ⟨C, _, hC⟩ := exists_norm_integral_heatKernelDirectionalDerivatives_time_le [e k, e i, e j]
  let B (y : V) := C * (‖x - y‖⁻¹ ^ 4 * ‖S y‖)
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence B
  · filter_upwards [hεpos] with ε hε
    exact ((measurable_regularizedEuclideanPressureGradientKernel hε.le (e k) (e i) (e j)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hS
  · filter_upwards [hεpos] with ε hε
    filter_upwards [ae_restrict_mem hA] with y hy
    unfold B
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC ε hε.le (x - y) (hsep y hy)) (norm_nonneg _)
  · exact hweight.const_mul C
  · filter_upwards [ae_restrict_mem hA] with y hy
    exact (tendsto_regularizedEuclideanPressureGradientKernel i j k (hsep y hy)).mul tendsto_const_nhds

end NavierStokes
