import EuclideanPressureNewtonLimit

/-!
# Periodic pressure reconstruction from the stress

The Euclidean kernel with a positive heat-time cutoff gives the
heat-regularized pressure gradient when convolved with the periodic stress.
Fourier inversion identifies the two continuous fields.
-/

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev pressureEuclideanChart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem exists_norm_le_of_continuous_periodic {f : Space → ℂ} (hf : Continuous f)
    (hp : ∀ x i, f (x + basis i) = f x) :
    ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_periodicTorusLift hp hf).continuousOn
  exact ⟨M, fun x => by simpa only [periodicTorusLift_torusPoint hp] using hM (torusPoint x) (mem_univ _)⟩

private theorem continuous_euclideanConvolutionOfPeriodic (L : V →L[ℝ] V) {K : V → ℂ}
    (hK : Integrable K) {f : Space → ℂ} (hf : Continuous f) (hp : ∀ x i, f (x + basis i) = f x) :
    Continuous (euclideanConvolutionOfPeriodic L K f) := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_continuous_periodic hf hp
  refine continuous_iff_continuousAt.mpr fun x => ?_
  unfold ContinuousAt euclideanConvolutionOfPeriodic
  apply tendsto_integral_filter_of_dominated_convergence (fun y : V => M * ‖K y‖)
  · exact .of_forall fun z => hK.aestronglyMeasurable.mul
      (hf.comp (continuous_const.sub (pressureEuclideanChart.continuous.comp L.continuous))).aestronglyMeasurable
  · refine .of_forall fun z => .of_forall fun y => ?_
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · exact hK.norm.const_mul M
  · exact .of_forall fun y => ((continuous_const.mul (hf.comp (continuous_id.sub
      continuous_const))).continuousAt : ContinuousAt (fun z => K y * f (z - pressureEuclideanChart (L y))) x)

private theorem euclideanConvolutionOfPeriodic_add_basis (L : V →L[ℝ] V) (K : V → ℂ)
    {f : Space → ℂ} (hp : ∀ x i, f (x + basis i) = f x) (x : Space) (i : Fin 3) :
    euclideanConvolutionOfPeriodic L K f (x + basis i) = euclideanConvolutionOfPeriodic L K f x := by
  unfold euclideanConvolutionOfPeriodic
  apply integral_congr_ae
  exact .of_forall fun y => by
    change K y * f (x + basis i - pressureEuclideanChart (L y)) =
      K y * f (x - pressureEuclideanChart (L y))
    rw [show x + basis i - pressureEuclideanChart (L y) = x - pressureEuclideanChart (L y) + basis i by abel, hp]

private theorem periodicFourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Space → ℂ)
    (hf : ∀ l, Continuous (f l)) (hp : ∀ l x i, f l (x + basis i) = f l x) (k : WaveVector) :
    periodicFourierCoeff (fun x => ∑ l ∈ s, f l x) k = ∑ l ∈ s, periodicFourierCoeff (f l) k := by
  have hpsum (x : Space) (i : Fin 3) : (∑ l ∈ s, f l (x + basis i)) = ∑ l ∈ s, f l x :=
    Finset.sum_congr rfl fun l _ => hp l x i
  rw [periodicFourierCoeff_eq_unitCell hpsum]
  simp only [periodicFourierCoeff_eq_unitCell (hp _), smul_eq_mul, Finset.mul_sum]
  exact integral_finset_sum s fun l _ =>
    ((smooth_modeCharacter (-k)).continuous.mul (hf l)).continuousOn.integrableOn_compact isCompact_Icc

private noncomputable abbrev coordinateDirection := EuclideanSpace.basisFun (Fin 3) ℝ

/-- The stress convolved with the regularized Euclidean pressure-gradient kernel,
    using the periodic lift in the physical chart. -/
noncomputable def regularizedPeriodicStressGradient (ε : ℝ) (S : Fin 3 → Fin 3 → Space → ℂ)
    (i : Fin 3) (x : Space) : ℂ :=
  ∑ a : Fin 3 × Fin 3, euclideanConvolutionOfPeriodic (ContinuousLinearMap.id ℝ V)
    (regularizedEuclideanPressureGradientKernel ε (coordinateDirection i)
      (coordinateDirection a.1) (coordinateDirection a.2)) (S a.1 a.2) x

theorem continuous_regularizedPeriodicStressGradient {ε : ℝ} (hε : 0 < ε)
    {S : Fin 3 → Fin 3 → Space → ℂ} (hS : ∀ j l, Continuous (S j l))
    (hper : ∀ j l x a, S j l (x + basis a) = S j l x) (i : Fin 3) :
    Continuous (regularizedPeriodicStressGradient ε S i) :=
  continuous_finset_sum _ fun a _ => continuous_euclideanConvolutionOfPeriodic _
    (integrable_regularizedEuclideanPressureGradientKernel hε _ _ _) (hS a.1 a.2) (hper a.1 a.2)

theorem regularizedPeriodicStressGradient_add_basis (ε : ℝ)
    {S : Fin 3 → Fin 3 → Space → ℂ} (hper : ∀ j l x a, S j l (x + basis a) = S j l x)
    (i : Fin 3) (x : Space) (j : Fin 3) :
    regularizedPeriodicStressGradient ε S i (x + basis j) = regularizedPeriodicStressGradient ε S i x :=
  Finset.sum_congr rfl fun a _ => euclideanConvolutionOfPeriodic_add_basis _ _ (hper a.1 a.2) x j

private theorem inner_euclideanWaveVector_coordinateDirection (k : WaveVector) (j : Fin 3) :
    ⟪euclideanWaveVector k, coordinateDirection j⟫_ℝ = (k j : ℝ) := by
  calc
    _ = ⟪coordinateDirection j, euclideanWaveVector k⟫_ℝ := real_inner_comm _ _
    _ = (coordinateDirection.repr (euclideanWaveVector k)).ofLp j :=
      (coordinateDirection.repr_apply_apply _ _).symm
    _ = _ := EuclideanSpace.basisFun_repr _ _ _ _

/-- Modewise equality between the regularized Euclidean convolution of the periodic
    stress and the time-integrated heat evolution of the stress source. -/
theorem periodicFourierCoeff_regularizedPeriodicStressGradient {ε : ℝ} (hε : 0 < ε)
    {S : Fin 3 → Fin 3 → Space → ℂ} (hS : ∀ j l, Continuous (S j l))
    (hper : ∀ j l x a, S j l (x + basis a) = S j l x) (i : Fin 3) (k : WaveVector) :
    periodicFourierCoeff (regularizedPeriodicStressGradient ε S i) k =
      ∫ t in Ioi ε, Complex.exp (-((4 * Real.pi ^ 2 * waveLengthSq k * t : ℝ) : ℂ)) *
        periodicPressureHeatSourceMode (fun j l => periodicFourierCoeff (S j l)) i k := by
  let F (a : Fin 3 × Fin 3) := euclideanConvolutionOfPeriodic (ContinuousLinearMap.id ℝ V)
    (regularizedEuclideanPressureGradientKernel ε (coordinateDirection i)
      (coordinateDirection a.1) (coordinateDirection a.2)) (S a.1 a.2)
  let D (j : Fin 3) := frequencyUnit * (k j : ℂ)
  let E (t : ℝ) := Complex.exp (-((4 * Real.pi ^ 2 * waveLengthSq k * t : ℝ) : ℂ))
  let C (a : Fin 3 × Fin 3) := D i * (D a.1 * D a.2 * periodicFourierCoeff (S a.1 a.2) k)
  have hI (a : Fin 3 × Fin 3) : IntegrableOn (fun t => E t * C a) (Ioi ε) := by
    by_cases hk : k = 0
    · subst k
      simp [C, D]
    · let α : ℝ := 4 * Real.pi ^ 2 * waveLengthSq k
      have ha : 0 < α := mul_pos (by positivity) (waveLengthSq_pos hk)
      have hn : (-(α : ℂ)).re < 0 := by simpa only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero] using ha
      have heq (t : ℝ) : E t = Complex.exp (-(α : ℂ) * (t : ℂ)) := by
        dsimp only [E, α]
        congr 1
        push_cast
        ring
      simpa only [heq] using (integrableOn_exp_mul_complex_Ioi hn ε).mul_const (C a)
  have hF (a : Fin 3 × Fin 3) : periodicFourierCoeff (F a) k = ∫ t in Ioi ε, E t * C a := by
    dsimp only [F]
    rw [periodicFourierCoeff_euclideanConvolutionOfPeriodic_eq_fourier _
      (integrable_regularizedEuclideanPressureGradientKernel hε _ _ _)
      (measurable_regularizedEuclideanPressureGradientKernel hε.le _ _ _)
      (hS a.1 a.2) (hper a.1 a.2), ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      fourier_regularizedEuclideanPressureGradientKernel hε]
    calc
      _ = ∫ t in Ioi ε,
          (([coordinateDirection i, coordinateDirection a.1, coordinateDirection a.2].map (fun d =>
            2 * (Real.pi : ℂ) * Complex.I * (⟪euclideanWaveVector k, d⟫_ℝ : ℂ))).prod *
            Complex.exp (-((4 * Real.pi ^ 2 * t * ‖euclideanWaveVector k‖ ^ 2 : ℝ) : ℂ))) *
              periodicFourierCoeff (S a.1 a.2) k := (integral_mul_const _ _).symm
      _ = _ := by
        apply integral_congr_ae
        exact .of_forall fun t => by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            inner_euclideanWaveVector_coordinateDirection, Complex.ofReal_intCast, norm_euclideanWaveVector_sq,
            C, D, E, frequencyUnit]
          rw [show 4 * Real.pi ^ 2 * t * waveLengthSq k = 4 * Real.pi ^ 2 * waveLengthSq k * t by ring]
          ring
  calc
    _ = ∑ a, periodicFourierCoeff (F a) k :=
      periodicFourierCoeff_finset_sum Finset.univ F
        (fun a => continuous_euclideanConvolutionOfPeriodic _
          (integrable_regularizedEuclideanPressureGradientKernel hε _ _ _) (hS a.1 a.2) (hper a.1 a.2))
        (fun a => euclideanConvolutionOfPeriodic_add_basis _ _ (hper a.1 a.2)) k
    _ = ∑ a : Fin 3 × Fin 3, ∫ t in Ioi ε, E t * C a := Finset.sum_congr rfl fun a _ => hF a
    _ = ∫ t in Ioi ε, ∑ a : Fin 3 × Fin 3, E t * C a :=
      (integral_finset_sum Finset.univ (fun a _ => hI a)).symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun t => by
        simp only [Fintype.sum_prod_type, C, ← Finset.mul_sum, E, D, periodicPressureHeatSourceMode]

private theorem summable_norm_periodicFourierCoeff_heatConvolution {ε : ℝ} (hε : 0 < ε)
    {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hper : ∀ x i, f (x + basis i) = f x) :
    Summable (fun k => ‖periodicFourierCoeff
      (euclideanConvolutionOfPeriodic (ContinuousLinearMap.id ℝ V)
        (fun y => (euclideanPressureHeatKernel ε y : ℂ)) f) k‖) := by
  have hsum : Summable (fun k => ‖periodicFourierCoeff f k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weighted_periodicFourierCoeff hf hper 0
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [periodicFourierCoeff_euclideanPressureHeatKernel _ hε hf.continuous hper, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by positivity))

/-- The heat-regularized gradient of the solution pressure is the convolution
    of its velocity stress with the regularized Euclidean Newton kernel. -/
theorem SolvesOn.heatRegularizedPressureGradient_eq_regularizedPeriodicStressGradient
    {T τ ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hτ : τ ∈ Ico 0 T)
    {ε : ℝ} (hε : 0 < ε) (i : Fin 3) :
    let g (x : Space) : ℂ := (spatialGradient (fun y => p (y, τ)) x i : ℂ)
    let S (j l : Fin 3) (x : Space) : ℂ := (u (x, τ) l * u (x, τ) j : ℝ)
    euclideanConvolutionOfPeriodic (ContinuousLinearMap.id ℝ V)
      (fun y => (euclideanPressureHeatKernel ε y : ℂ)) g = regularizedPeriodicStressGradient ε S i := by
  intro g S
  let G := euclideanConvolutionOfPeriodic (ContinuousLinearMap.id ℝ V)
    (fun y => (euclideanPressureHeatKernel ε y : ℂ)) g
  let Q := regularizedPeriodicStressGradient ε S i
  have hp := smooth_space_slice hu.pressureSmooth hτ
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (smooth_coordinateDerivative hp i)
  have hgper (x : Space) (j : Fin 3) : g (x + basis j) = g x :=
    congrArg Complex.ofReal (periodic_fderiv_basis (hp.differentiable (by simp))
      (fun y l => hu.pressurePeriodic (y, τ) ((mem_before (y, τ) T).mpr hτ) l) i x j)
  have hucont := (smooth_space_slice hu.velocitySmooth hτ).continuous
  have hS (j l : Fin 3) : Continuous (S j l) := Complex.ofRealCLM.continuous.comp
    (((continuous_apply l).comp hucont).mul ((continuous_apply j).comp hucont))
  have hSper (j l : Fin 3) (x : Space) (a : Fin 3) : S j l (x + basis a) = S j l x :=
    congrArg (fun z : Space => (z l * z j : ℝ))
      (hu.velocityPeriodic (x, τ) ((mem_before (x, τ) T).mpr hτ) a) |> congrArg Complex.ofReal
  have hG : Continuous G := continuous_euclideanConvolutionOfPeriodic _
    (integrable_euclideanPressureHeatKernel_complex hε) hg.continuous hgper
  have hGper := euclideanConvolutionOfPeriodic_add_basis (ContinuousLinearMap.id ℝ V)
    (fun y => (euclideanPressureHeatKernel ε y : ℂ)) hgper
  have hQ := continuous_regularizedPeriodicStressGradient hε hS hSper i
  have hQper := regularizedPeriodicStressGradient_add_basis ε hSper i
  have hcoeff : periodicFourierCoeff G = periodicFourierCoeff Q := by
    funext k
    exact (hu.periodicFourierCoeff_heatRegularizedPressureGradient_eq_integral hν hτ hε i k).trans
      (periodicFourierCoeff_regularizedPeriodicStressGradient hε hS hSper i k).symm
  have hsum : Summable (periodicFourierCoeff G) :=
    Summable.of_norm (summable_norm_periodicFourierCoeff_heatConvolution hε hg hgper)
  have hsumQ : Summable (periodicFourierCoeff Q) := hcoeff ▸ hsum
  change G = Q
  funext x
  calc
    G x = ∑' k, periodicFourierCoeff G k * modeCharacter k x :=
      (tsum_periodicFourierCoeff_eq hGper hG hsum x).symm
    _ = ∑' k, periodicFourierCoeff Q k * modeCharacter k x := by rw [hcoeff]
    _ = Q x := tsum_periodicFourierCoeff_eq hQper hQ hsumQ x

private theorem integral_euclideanPressureHeatKernel_one :
    (∫ y, (euclideanPressureHeatKernel 1 y : ℂ)) = 1 := by
  have h := fourier_euclideanPressureHeatKernel (t := 1) (by norm_num) (0 : V)
  rw [Real.fourier_eq] at h
  simpa using h

private theorem euclideanPressureHeatConvolution_sq_scale (r : ℝ) (hr : 0 < r) (f : Space → ℂ) (x : Space) :
    euclideanConvolutionOfPeriodic (ContinuousLinearMap.id ℝ V)
      (fun y => (euclideanPressureHeatKernel (r ^ 2) y : ℂ)) f x =
      ∫ y, (euclideanPressureHeatKernel 1 y : ℂ) * f (x - r • pressureEuclideanChart y) := by
  let F (y : V) := (euclideanPressureHeatKernel 1 y : ℂ) * f (x - r • pressureEuclideanChart y)
  change (∫ y, (euclideanPressureHeatKernel (r ^ 2) y : ℂ) * f (x - pressureEuclideanChart y)) = ∫ y, F y
  calc
    _ = ∫ y, (↑(r⁻¹ ^ 3) : ℂ) * F (r⁻¹ • y) := by
      apply integral_congr_ae
      exact .of_forall fun y => by
        have hs : (euclideanPressureHeatKernel (r ^ 2) y : ℂ) =
            r⁻¹ ^ 3 • (euclideanPressureHeatKernel 1 (r⁻¹ • y) : ℂ) :=
          euclideanHeatKernelDirectionalDerivatives_sq_scale r hr [] y
        have hshift : r • pressureEuclideanChart (r⁻¹ • y) = pressureEuclideanChart y := by
          rw [map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        simp only [hs, Complex.real_smul, F, hshift, mul_assoc]
    _ = (↑(r⁻¹ ^ 3) : ℂ) * ∫ y, F (r⁻¹ • y) := integral_const_mul _ _
    _ = _ := by
      rw [(volume : Measure V).integral_comp_smul_of_nonneg F r⁻¹ (hR := inv_nonneg.mpr hr.le),
        show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace]]
      change (↑(r⁻¹ ^ 3) : ℂ) * ((↑((r⁻¹ ^ 3)⁻¹) : ℂ) * (∫ y, F y)) = _
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hr.ne')),
        Complex.ofReal_one, one_mul]

theorem tendsto_euclideanPressureHeatConvolution {f : Space → ℂ} (hf : Continuous f)
    (hper : ∀ x i, f (x + basis i) = f x) (x : Space) :
    Tendsto (fun ε : ℝ => euclideanConvolutionOfPeriodic (ContinuousLinearMap.id ℝ V)
      (fun y => (euclideanPressureHeatKernel ε y : ℂ)) f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_continuous_periodic hf hper
  let K (y : V) : ℂ := euclideanPressureHeatKernel 1 y
  let G (ε : ℝ) (y : V) := K y * f (x - Real.sqrt ε • pressureEuclideanChart y)
  have hlim : Tendsto (fun ε : ℝ => ∫ y, G ε y) (𝓝[>] 0) (𝓝 (∫ y, K y * f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y : V => M * ‖K y‖)
    · exact .of_forall fun ε => ((Complex.ofRealCLM.continuous.comp
        (continuous_euclideanPressureHeatKernel 1)).mul (hf.comp (continuous_const.sub
          (continuous_const.smul pressureEuclideanChart.continuous)))).aestronglyMeasurable
    · refine .of_forall fun ε => .of_forall fun y => ?_
      change ‖K y * f (x - Real.sqrt ε • pressureEuclideanChart y)‖ ≤ M * ‖K y‖
      rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · exact (integrable_euclideanPressureHeatKernel_complex (t := 1) (by norm_num)).norm.const_mul M
    · refine .of_forall fun y => ?_
      have h : ContinuousAt (fun ε : ℝ => G ε y) 0 :=
        (continuous_const.mul (hf.comp (continuous_const.sub
          (Real.continuous_sqrt.smul continuous_const)))).continuousAt
      simpa only [ContinuousAt, G, Real.sqrt_zero, zero_smul, sub_zero] using h.mono_left nhdsWithin_le_nhds
  have hmass : (∫ y, K y * f x) = f x := by
    calc
      _ = (∫ y, K y) * f x := integral_mul_const _ _
      _ = _ := by rw [show (∫ y, K y) = 1 from integral_euclideanPressureHeatKernel_one, one_mul]
  rw [hmass] at hlim
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  have h := euclideanPressureHeatConvolution_sq_scale (Real.sqrt ε) (Real.sqrt_pos.2 hε) f x
  rw [Real.sq_sqrt hε.le] at h
  exact h.symm

/-- Removing the heat cutoff in the periodic stress convolution recovers
    the actual pressure gradient of the solution. -/
theorem SolvesOn.tendsto_regularizedPeriodicStressGradient
    {T τ ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hτ : τ ∈ Ico 0 T) (i : Fin 3) (x : Space) :
    let S (j l : Fin 3) (y : Space) : ℂ := (u (y, τ) l * u (y, τ) j : ℝ)
    Tendsto (fun ε : ℝ => regularizedPeriodicStressGradient ε S i x) (𝓝[>] 0)
      (𝓝 (spatialGradient (fun y => p (y, τ)) x i : ℂ)) := by
  intro S
  let g (y : Space) : ℂ := (spatialGradient (fun z => p (z, τ)) y i : ℂ)
  have hp := smooth_space_slice hu.pressureSmooth hτ
  have hg : Continuous g := Complex.ofRealCLM.continuous.comp (smooth_coordinateDerivative hp i).continuous
  have hgper (y : Space) (j : Fin 3) : g (y + basis j) = g y :=
    congrArg Complex.ofReal (periodic_fderiv_basis (hp.differentiable (by simp))
      (fun z l => hu.pressurePeriodic (z, τ) ((mem_before (z, τ) T).mpr hτ) l) i y j)
  apply (tendsto_euclideanPressureHeatConvolution hg hgper x).congr'
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  exact congrFun (hu.heatRegularizedPressureGradient_eq_regularizedPeriodicStressGradient hν hτ hε i) x

/-- The regularized stress integral restricted to source positions in `A`. -/
noncomputable def regularizedPeriodicStressGradientOn (ε : ℝ) (A : Set V)
    (S : Fin 3 → Fin 3 → Space → ℂ) (i : Fin 3) (x : V) : ℂ :=
  ∑ a : Fin 3 × Fin 3, ∫ y in A,
    regularizedEuclideanPressureGradientKernel ε (coordinateDirection i)
      (coordinateDirection a.1) (coordinateDirection a.2) (x - y) * S a.1 a.2 (pressureEuclideanChart y)

/-- The Newton stress integral over source positions separated from the observation point. -/
noncomputable def newtonPeriodicStressGradientOn (A : Set V)
    (S : Fin 3 → Fin 3 → Space → ℂ) (i : Fin 3) (x : V) : ℂ :=
  ∑ a : Fin 3 × Fin 3, ∫ y in A,
    (newtonPressureGradientKernel a.1 a.2 i (x - y) : ℂ) * S a.1 a.2 (pressureEuclideanChart y)

private theorem regularizedPeriodicStressGradient_eq_add_compl {ε : ℝ} (hε : 0 < ε)
    {A : Set V} (hA : MeasurableSet A) {S : Fin 3 → Fin 3 → Space → ℂ}
    (hS : ∀ j l, Continuous (S j l)) (hper : ∀ j l x a, S j l (x + basis a) = S j l x)
    (i : Fin 3) (x : V) :
    regularizedPeriodicStressGradient ε S i (pressureEuclideanChart x) =
      regularizedPeriodicStressGradientOn ε A S i x +
        regularizedPeriodicStressGradientOn ε Aᶜ S i x := by
  unfold regularizedPeriodicStressGradient regularizedPeriodicStressGradientOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  let K := regularizedEuclideanPressureGradientKernel ε (coordinateDirection i)
    (coordinateDirection a.1) (coordinateDirection a.2)
  let s := S a.1 a.2
  let F (y : V) := K y * s (pressureEuclideanChart (x - y))
  let W (y : V) := K (x - y) * s (pressureEuclideanChart y)
  have heq (y : V) : F (x - y) = W y := by simp only [F, W, sub_sub_cancel]
  have hK : Integrable K := integrable_regularizedEuclideanPressureGradientKernel hε _ _ _
  obtain ⟨M, hM⟩ := exists_norm_le_of_continuous_periodic (hS a.1 a.2) (hper a.1 a.2)
  have hc : Continuous (fun y : V => s (pressureEuclideanChart (x - y))) :=
    (hS a.1 a.2).comp (pressureEuclideanChart.continuous.comp (continuous_const.sub continuous_id))
  have hF : Integrable F := by
    apply (hK.norm.const_mul M).mono' (hK.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    exact .of_forall fun y => by
      change ‖K y * s (pressureEuclideanChart (x - y))‖ ≤ M * ‖K y‖
      rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hW : Integrable W := (hF.comp_sub_left x).congr (.of_forall heq)
  calc
    _ = ∫ y, F y := by
      apply integral_congr_ae
      exact .of_forall fun y => by
        change K y * s (pressureEuclideanChart x - pressureEuclideanChart y) =
          K y * s (pressureEuclideanChart (x - y))
        rw [map_sub]
    _ = ∫ y, F (x - y) := (integral_sub_left_eq_self F volume x).symm
    _ = ∫ y, W y := integral_congr_ae (.of_forall heq)
    _ = _ := (integral_add_compl hA hW).symm

private theorem integrableOn_inverseFourth_periodic {A : Set V} {x : V} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y ∈ A, δ ≤ ‖x - y‖) (hA : MeasurableSet A) {f : Space → ℂ} (hf : Continuous f)
    (hper : ∀ z j, f (z + basis j) = f z) :
    IntegrableOn (fun y => ‖x - y‖⁻¹ ^ 4 * ‖f (pressureEuclideanChart y)‖) A := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_continuous_periodic hf hper
  let C := (1 + δ⁻¹) ^ 4 * M
  have hi : Integrable (fun y : V => (1 + ‖y‖)⁻¹ ^ 4) := by
    have h := integrable_one_add_norm (E := V) (μ := volume) (r := 4)
      (show (Module.finrank ℝ V : ℝ) < 4 by norm_num [finrank_euclideanSpace])
    have hEq (y : V) : (1 + ‖y‖) ^ (-(4 : ℝ)) = (1 + ‖y‖)⁻¹ ^ 4 := by
      rw [Real.rpow_neg (by positivity), inv_pow]
      congr 1
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖y‖) 4
    simpa only [hEq] using h
  apply (((hi.comp_sub_left x).const_mul C).integrableOn (s := A)).mono'
    (((continuous_const.sub continuous_id).norm.measurable.inv.pow_const 4).mul
      (hf.comp pressureEuclideanChart.continuous).norm.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hA] with y hy
  have hd : 0 < ‖x - y‖ := hδ.trans_le (hsep y hy)
  have hInv : ‖x - y‖⁻¹ ≤ (1 + δ⁻¹) * (1 + ‖x - y‖)⁻¹ := by
    apply (le_mul_inv_iff₀ (by positivity : (0 : ℝ) < 1 + ‖x - y‖)).mpr
    rw [mul_add, mul_one, inv_mul_cancel₀ hd.ne', add_comm ‖x - y‖⁻¹]
    exact add_le_add_right ((inv_le_inv₀ hd hδ).mpr (hsep y hy)) _
  have hn : 0 ≤ ‖x - y‖⁻¹ ^ 4 * ‖f (pressureEuclideanChart y)‖ := by positivity
  change ‖‖x - y‖⁻¹ ^ 4 * ‖f (pressureEuclideanChart y)‖‖ ≤ C * (1 + ‖x - y‖)⁻¹ ^ 4
  rw [Real.norm_of_nonneg hn]
  calc
    _ ≤ ‖x - y‖⁻¹ ^ 4 * M :=
      mul_le_mul_of_nonneg_left (hM _) (by positivity)
    _ ≤ ((1 + δ⁻¹) * (1 + ‖x - y‖)⁻¹) ^ 4 * M :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hInv 4) ((norm_nonneg _).trans (hM 0))
    _ = _ := by dsimp only [C]; rw [mul_pow]; ring

/-- For a spatially separated exterior set, the pressure gradient minus its
    exterior Newton contribution is the limit of the complementary stress integral. -/
theorem SolvesOn.tendsto_regularizedPeriodicStressGradientOn_compl
    {T τ ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hτ : τ ∈ Ico 0 T) (i : Fin 3)
    {A : Set V} (hA : MeasurableSet A) {x : V} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y ∈ A, δ ≤ ‖x - y‖) :
    let S (j l : Fin 3) (y : Space) : ℂ := (u (y, τ) l * u (y, τ) j : ℝ)
    Tendsto (fun ε : ℝ => regularizedPeriodicStressGradientOn ε Aᶜ S i x) (𝓝[>] 0)
      (𝓝 ((spatialGradient (fun y => p (y, τ)) (pressureEuclideanChart x) i : ℂ) -
        newtonPeriodicStressGradientOn A S i x)) := by
  intro S
  have hucont := (smooth_space_slice hu.velocitySmooth hτ).continuous
  have hS (j l : Fin 3) : Continuous (S j l) := Complex.ofRealCLM.continuous.comp
    (((continuous_apply l).comp hucont).mul ((continuous_apply j).comp hucont))
  have hSper (j l : Fin 3) (y : Space) (a : Fin 3) : S j l (y + basis a) = S j l y :=
    congrArg Complex.ofReal (congrArg (fun z : Space => z l * z j)
      (hu.velocityPeriodic (y, τ) ((mem_before (y, τ) T).mpr hτ) a))
  have hfar : Tendsto (fun ε : ℝ => regularizedPeriodicStressGradientOn ε A S i x) (𝓝[>] 0)
      (𝓝 (newtonPeriodicStressGradientOn A S i x)) := by
    refine tendsto_finset_sum Finset.univ fun a _ => ?_
    exact tendsto_exterior_regularizedEuclideanPressureGradientKernel a.1 a.2 i hA
      (fun y hy => norm_pos_iff.mp (hδ.trans_le (hsep y hy)))
      ((hS a.1 a.2).comp pressureEuclideanChart.continuous).aestronglyMeasurable
      (integrableOn_inverseFourth_periodic hδ hsep hA (hS a.1 a.2) (hSper a.1 a.2))
  apply ((hu.tendsto_regularizedPeriodicStressGradient hν hτ i (pressureEuclideanChart x)).sub hfar).congr'
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  change regularizedPeriodicStressGradient ε S i (pressureEuclideanChart x) -
      regularizedPeriodicStressGradientOn ε A S i x = regularizedPeriodicStressGradientOn ε Aᶜ S i x
  rw [regularizedPeriodicStressGradient_eq_add_compl hε hA hS hSper]
  abel

/-- Inside `B_R`, the stress outside `B_(2R)` enters the pressure gradient
    through its Newton convolution. -/
theorem SolvesOn.tendsto_regularizedPeriodicStressGradientOn_ball
    {T τ ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hτ : τ ∈ Ico 0 T) (i : Fin 3)
    {R : ℝ} (hR : 0 < R) {x : V} (hx : ‖x‖ ≤ R) :
    let S (j l : Fin 3) (y : Space) : ℂ := (u (y, τ) l * u (y, τ) j : ℝ)
    Tendsto (fun ε : ℝ => regularizedPeriodicStressGradientOn ε (Metric.ball 0 (2 * R)) S i x)
      (𝓝[>] 0) (𝓝 ((spatialGradient (fun y => p (y, τ)) (pressureEuclideanChart x) i : ℂ) -
        newtonPeriodicStressGradientOn (Metric.ball 0 (2 * R))ᶜ S i x)) := by
  have hsep (y : V) (hy : y ∈ (Metric.ball 0 (2 * R))ᶜ) : R ≤ ‖x - y‖ := by
    have houter : 2 * R ≤ ‖y‖ := le_of_not_gt (by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy)
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at h
    linarith
  simpa only [compl_compl] using hu.tendsto_regularizedPeriodicStressGradientOn_compl hν hτ i
    (A := (Metric.ball 0 (2 * R))ᶜ) Metric.isOpen_ball.measurableSet.compl hR hsep

end NavierStokes
