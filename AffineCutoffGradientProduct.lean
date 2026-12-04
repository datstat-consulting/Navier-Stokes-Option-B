import AffineAncientEnergy
import AffineCutoffEnergyBalance
import AffineGradientExhaustion
import AffineGradientLimit
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Cutoff gradient rows in the Fourier cylinder

The localized energy inequality stores a real gradient tensor on the
support of the cutoff. Extension by zero and a measure-preserving change
of coordinates put its rows in the time-first product space.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

section ExtendByZero

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ ν : Measure X} {S : Set X}

omit [NormedSpace ℝ E] in
private theorem memLp_indicator_of_restrict (hS : MeasurableSet S) (hν : ν = μ.restrict S)
    (u : Lp E 2 ν) : MemLp (S.indicator (u : X → E)) 2 μ := by
  apply (memLp_indicator_iff_restrict hS).2
  rw [← hν]
  exact Lp.memLp u

private noncomputable def extendL2ByZero (hS : MeasurableSet S) (hν : ν = μ.restrict S) :
    Lp E 2 ν →L[ℝ] Lp E 2 μ := by
  let ex (u : Lp E 2 ν) := (memLp_indicator_of_restrict hS hν u).toLp _
  have hex (u : Lp E 2 ν) : (ex u : X → E) =ᵐ[μ] S.indicator (u : X → E) :=
    (memLp_indicator_of_restrict hS hν u).coeFn_toLp
  refine ({ toFun := ex, map_add' := ?_, map_smul' := ?_ } : Lp E 2 ν →ₗ[ℝ] Lp E 2 μ).mkContinuous 1 ?_
  · intro u v
    have hadd : ∀ᵐ x ∂μ, x ∈ S → (u + v) x = u x + v x := by
      apply (ae_restrict_iff' hS).mp
      rw [← hν]
      exact Lp.coeFn_add u v
    apply Lp.ext
    filter_upwards [hex (u + v), hex u, hex v, Lp.coeFn_add (ex u) (ex v), hadd]
      with x h huv hv hsum ha
    change ex (u + v) x = (ex u + ex v) x
    rw [h, hsum]
    change S.indicator (u + v : Lp E 2 ν) x = ex u x + ex v x
    rw [huv, hv]
    by_cases hx : x ∈ S
    · simpa only [indicator_of_mem hx] using ha hx
    · simp [hx]
  · intro c u
    have hsmul : ∀ᵐ x ∂μ, x ∈ S → (c • u) x = c • u x := by
      apply (ae_restrict_iff' hS).mp
      rw [← hν]
      exact Lp.coeFn_smul c u
    apply Lp.ext
    filter_upwards [hex (c • u), hex u, Lp.coeFn_smul c (ex u), hsmul] with x h hu hs hcu
    change ex (c • u) x = (c • ex u) x
    rw [h, hs]
    change S.indicator (c • u : Lp E 2 ν) x = c • ex u x
    rw [hu]
    by_cases hx : x ∈ S
    · simpa only [indicator_of_mem hx] using hcu hx
    · simp [hx]
  · intro u
    change ‖ex u‖ ≤ 1 * ‖u‖
    rw [one_mul, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hS, ← hν, Lp.norm_def]

private theorem ae_extendL2ByZero (hS : MeasurableSet S) (hν : ν = μ.restrict S)
    (u : Lp E 2 ν) : (extendL2ByZero hS hν u : X → E) =ᵐ[μ] S.indicator (u : X → E) :=
  (memLp_indicator_of_restrict hS hν u).coeFn_toLp

end ExtendByZero

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private noncomputable abbrev timeVolume (a b : ℝ) := (volume : Measure ℝ).restrict (Ioc a b)
private noncomputable abbrev stripVolume (a b : ℝ) := (volume : Measure Space).prod (timeVolume a b)
private noncomputable abbrev rootVolume (a b : ℝ) := (timeVolume a b).prod (volume : Measure V)

private theorem affineCutoffCylinderMeasure_eq_restrict (χ : Space → ℝ) (a b : ℝ) :
    affineCutoffCylinderMeasure χ a b = (stripVolume a b).restrict (tsupport χ ×ˢ (univ : Set ℝ)) := by
  have h := Measure.prod_restrict (μ := (volume : Measure Space)) (ν := timeVolume a b)
    (s := tsupport χ) (t := (univ : Set ℝ))
  simpa only [Measure.restrict_univ, affineCutoffCylinderMeasure] using h

private theorem measurableSet_cutoffSupport (χ : Space → ℝ) :
    MeasurableSet (tsupport χ ×ˢ (univ : Set ℝ)) :=
  (isClosed_closure : IsClosed (tsupport χ)).measurableSet.prod MeasurableSet.univ

private noncomputable def cutoffChart (z : ℝ × V) : Spacetime := (chart z.2, z.1)

private theorem measurePreserving_cutoffChart (a b : ℝ) :
    MeasurePreserving cutoffChart (rootVolume a b) (stripVolume a b) := by
  have hchart : MeasurePreserving (chart : V → Space) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  exact (Measure.measurePreserving_swap (μ := timeVolume a b) (ν := (volume : Measure Space))).comp
    ((MeasurePreserving.id (timeVolume a b)).prod hchart)

/-- A weak cutoff-gradient tensor gives a row in the time-first Fourier
    cylinder by extension by zero and the Euclidean coordinate chart. -/
noncomputable def affineCutoffGradientRowProductLp (χ : Space → ℝ) (a b : ℝ) (i : Fin 3) :
    Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b) →L[ℝ] Lp C³ 2 (rootVolume a b) :=
  (Lp.compMeasurePreservingₗᵢ ℝ cutoffChart (measurePreserving_cutoffChart a b)).toContinuousLinearMap.comp
    (((affineGradientRowCLM i).compLpL 2 (stripVolume a b)).comp
      (extendL2ByZero (measurableSet_cutoffSupport χ) (affineCutoffCylinderMeasure_eq_restrict χ a b)))

set_option maxHeartbeats 700000 in
/-- A cutoff tensor that represents a given gradient field has rows
    equal to the same cutoff of that field in the time-first chart. -/
theorem ae_affineCutoffGradientRowProductLp_eq_of_ae {χ : Space → ℝ} {a b : ℝ}
    {u : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    {g : Spacetime → SpatialGradientTensor}
    (hG : ∀ᵐ z ∂affineCutoffCylinderMeasure χ a b, u z = χ z.1 • g z) (i : Fin 3) :
    (fun z => affineCutoffGradientRowProductLp χ a b i u z) =ᵐ[rootVolume a b]
      fun z => χ (chart z.2) • affineGradientRow i (g (chart z.2, z.1)) := by
  let S := tsupport χ ×ˢ (univ : Set ℝ)
  let ext := extendL2ByZero (E := SpatialGradientTensor) (measurableSet_cutoffSupport χ)
    (affineCutoffCylinderMeasure_eq_restrict χ a b)
  let row := (affineGradientRowCLM i).compLpL 2 (stripVolume a b)
  let P := measurePreserving_cutoffChart a b
  have hgradient : ∀ᵐ z ∂stripVolume a b, z ∈ S → u z = χ z.1 • g z := by
    apply (ae_restrict_iff' (measurableSet_cutoffSupport χ)).mp
    rw [← affineCutoffCylinderMeasure_eq_restrict χ a b]
    exact hG
  have hrow : ∀ᵐ z ∂stripVolume a b,
      row (ext u) z = χ z.1 • affineGradientRow i (g z) := by
    filter_upwards [(affineGradientRowCLM i).coeFn_compLpL (ext u),
      ae_extendL2ByZero (measurableSet_cutoffSupport χ) (affineCutoffCylinderMeasure_eq_restrict χ a b) u,
      hgradient] with z hr he hg
    rw [hr, he]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, hg hz, map_smul]
      rfl
    · have hx : z.1 ∉ tsupport χ := fun hx => hz ⟨hx, mem_univ _⟩
      rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hx, map_zero]
      exact (zero_smul ℝ _).symm
  filter_upwards [Lp.coeFn_compMeasurePreserving (row (ext u)) P,
    P.quasiMeasurePreserving.tendsto_ae.eventually hrow] with z h hz
  exact h.trans hz

theorem ae_affineCutoffGradientRowProductLp_eq {χ : Space → ℝ} {a b : ℝ} {W : Velocity}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hW : ContDiff ℝ ∞ W) (i : Fin 3) :
    (fun z => affineCutoffGradientRowProductLp χ a b i (affineCutoffGradientLp hχ hχc hW a b) z)
      =ᵐ[rootVolume a b] fun z => χ (chart z.2) • affineGradientRow i
        (spatialGradientTensor (spatialFDeriv W (chart z.2, z.1))) :=
  ae_affineCutoffGradientRowProductLp_eq_of_ae (ae_affineCutoffGradientLp_eq hχ hχc hW a b) i

set_option maxHeartbeats 600000 in
/-- Real weak convergence of the metric-energy gradient tensors gives
    complex weak convergence of their extended Fourier-coordinate rows. -/
theorem tendsto_affineCutoffGradientRowProductLp_inner
    {χ : Space → ℝ} {a b : ℝ} {g : ℕ → Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hg : ∀ z, Tendsto (fun n => ⟪z, g n⟫_ℝ) atTop (𝓝 ⟪z, G⟫_ℝ))
    (i : Fin 3) (z : Lp C³ 2 (rootVolume a b)) :
    Tendsto (fun n => ⟪z, affineCutoffGradientRowProductLp χ a b i (g n)⟫_ℂ)
      atTop (𝓝 ⟪z, affineCutoffGradientRowProductLp χ a b i G⟫_ℂ) := by
  let A := affineCutoffGradientRowProductLp χ a b i
  letI : InnerProductSpace ℝ (Lp C³ 2 (rootVolume a b)) := InnerProductSpace.complexToReal
  let reTest := (innerSL ℝ z).comp A
  let imTest := (innerSL ℝ (Complex.I • z)).comp A
  have hreTest (v : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)) :
      reTest v = (⟪z, A v⟫_ℂ).re := rfl
  have himTest (v : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)) :
      imTest v = (⟪z, A v⟫_ℂ).im := by
    change (⟪Complex.I • z, A v⟫_ℂ).re = _
    rw [inner_smul_left, Complex.conj_I]
    simp [Complex.mul_re]
  have hweak (l : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b) →L[ℝ] ℝ) :
      Tendsto (fun n => l (g n)) atTop (𝓝 (l G)) := by
    simpa only [InnerProductSpace.toDual_symm_apply] using
      hg ((InnerProductSpace.toDual ℝ _).symm l)
  have hre := (Complex.continuous_ofReal.tendsto _).comp (hweak reTest)
  have him := (Complex.continuous_ofReal.tendsto _).comp (hweak imTest)
  have h := hre.add (him.mul_const Complex.I)
  simpa only [Function.comp_apply, hreTest, himTest, Complex.re_add_im, A] using h

private theorem exists_scalarCutoff_bound {s : V → ℝ} (hs : Continuous s) (hsc : HasCompactSupport s) :
    ∃ C ≥ 0, ∀ x, ‖s x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hsc.exists_bound_of_continuous hs
  exact ⟨B, (norm_nonneg (s 0)).trans (hB 0), hB⟩

private noncomputable def scalarCutoffProductLp {s : V → ℝ} (hs : Continuous s)
    (hsc : HasCompactSupport s) (a b : ℝ) : Lp C³ 2 (rootVolume a b) →L[ℝ] Lp C³ 2 (rootVolume a b) := by
  let A (z : ℝ × V) := s z.2 • ContinuousLinearMap.id ℝ C³
  let h := exists_scalarCutoff_bound hs hsc
  have hA : Continuous A := (hs.comp continuous_snd).smul continuous_const
  refine pointwiseL2Operator A hA.aestronglyMeasurable
    (C := h.choose * ‖ContinuousLinearMap.id ℝ C³‖)
    (mul_nonneg h.choose_spec.1 (norm_nonneg _)) (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (h.choose_spec.2 z.2) (norm_nonneg _)

private theorem ae_scalarCutoffProductLp {s : V → ℝ} (hs : Continuous s)
    (hsc : HasCompactSupport s) {a b : ℝ} (u : Lp C³ 2 (rootVolume a b)) :
    (fun z => scalarCutoffProductLp hs hsc a b u z) =ᵐ[rootVolume a b] fun z => s z.2 • u z := by
  unfold scalarCutoffProductLp
  exact coeFn_pointwiseL2Operator _ _ _ u

private noncomputable abbrev chartCutoff (χ : Space → ℝ) : V → ℝ := χ ∘ chart

private theorem contDiff_chartCutoff {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (chartCutoff χ) :=
  hχ.comp chart.toContinuousLinearMap.contDiff

private theorem hasCompactSupport_chartCutoff {χ : Space → ℝ} (hχc : HasCompactSupport χ) :
    HasCompactSupport (chartCutoff χ) :=
  hχc.comp_homeomorph chart.toHomeomorph

/-- Apply the spatial cutoff to the velocity on the time-first cylinder. -/
noncomputable def affineCutoffVelocityProductLp {χ : Space → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (a b : ℝ) :
    Lp C³ 2 (rootVolume a b) →L[ℝ] Lp C³ 2 (rootVolume a b) :=
  scalarCutoffProductLp (hχ.comp chart.continuous) (hasCompactSupport_chartCutoff hχc) a b

theorem ae_affineCutoffVelocityProductLp {χ : Space → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {a b : ℝ} (u : Lp C³ 2 (rootVolume a b)) :
    (fun z => affineCutoffVelocityProductLp hχ hχc a b u z) =ᵐ[rootVolume a b]
      fun z => χ (chart z.2) • u z :=
  ae_scalarCutoffProductLp (hχ.comp chart.continuous) (hasCompactSupport_chartCutoff hχc) u

private noncomputable abbrev chartCutoffDerivative (χ : Space → ℝ) (i : Fin 3) (x : V) :=
  fderiv ℝ (chartCutoff χ) x (EuclideanSpace.basisFun (Fin 3) ℝ i)

private theorem continuous_chartCutoffDerivative {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (i : Fin 3) :
    Continuous (chartCutoffDerivative χ i) :=
  ((contDiff_chartCutoff hχ).continuous_fderiv (by simp)).clm_apply continuous_const

set_option maxHeartbeats 500000 in
private theorem hasCompactSupport_chartCutoffDerivative {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    (i : Fin 3) : HasCompactSupport (chartCutoffDerivative χ i) := by
  let ev (L : V →L[ℝ] ℝ) := L (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have h := (hasCompactSupport_chartCutoff hχc).fderiv ℝ
  exact h.comp_left (g := ev) rfl

/-- Multiply by the derivative of the cutoff in one chart direction. -/
noncomputable def affineCutoffDerivativeProductLp {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (a b : ℝ) (i : Fin 3) :
    Lp C³ 2 (rootVolume a b) →L[ℝ] Lp C³ 2 (rootVolume a b) :=
  scalarCutoffProductLp (continuous_chartCutoffDerivative hχ i)
    (hasCompactSupport_chartCutoffDerivative hχc i) a b

theorem ae_affineCutoffDerivativeProductLp {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {a b : ℝ} (i : Fin 3)
    (u : Lp C³ 2 (rootVolume a b)) :
    (fun z => affineCutoffDerivativeProductLp hχ hχc a b i u z) =ᵐ[rootVolume a b]
      fun z => lineDeriv ℝ (chartCutoff χ) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) • u z := by
  filter_upwards [ae_scalarCutoffProductLp (continuous_chartCutoffDerivative hχ i)
    (hasCompactSupport_chartCutoffDerivative hχc i) u] with z hz
  rw [((contDiff_chartCutoff hχ).differentiable (by simp) z.2).lineDeriv_eq_fderiv]
  exact hz

noncomputable def complexAffineVelocityCLM : Space →L[ℝ] C³ :=
  ({ toFun := complexAffineVelocity
     map_add' := by
       intro u v
       apply PiLp.ext
       intro j
       exact Complex.ofReal_add (u j) (v j)
     map_smul' := by
       intro c u
       apply PiLp.ext
       intro j
       change Complex.ofReal (c * u j) = c • Complex.ofReal (u j)
       rw [Complex.ofReal_mul, Complex.real_smul] } : Space →ₗ[ℝ] C³).toContinuousLinearMap

private noncomputable abbrev chartVelocity (W : Velocity) (t : ℝ) (x : V) :=
  complexAffineVelocity (W (chart x, t))

theorem contDiff_chartVelocity_of_spatial_slice {W : Velocity} (t : ℝ)
    (hW : ContDiff ℝ ∞ (fun x : Space => W (x, t))) :
    ContDiff ℝ ∞ (chartVelocity W t) :=
  complexAffineVelocityCLM.contDiff.comp (hW.comp chart.toContinuousLinearMap.contDiff)

theorem contDiff_chartVelocity {W : Velocity} (hW : ContDiff ℝ ∞ W) (t : ℝ) :
    ContDiff ℝ ∞ (chartVelocity W t) :=
  contDiff_chartVelocity_of_spatial_slice t (hW.comp (contDiff_id.prodMk contDiff_const))

private theorem chart_basisFun (i : Fin 3) : chart (EuclideanSpace.basisFun (Fin 3) ℝ i) = basis i := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

set_option maxHeartbeats 600000 in
theorem lineDeriv_chartVelocity_eq_gradientRow_of_spatial_slice {W : Velocity} (t : ℝ)
    (hW : ContDiff ℝ ∞ (fun y : Space => W (y, t))) (x : V) (i : Fin 3) :
    lineDeriv ℝ (chartVelocity W t) x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      affineGradientRow i (spatialGradientTensor (spatialFDeriv W (chart x, t))) := by
  have hD : HasFDerivAt (chartVelocity W t)
      (complexAffineVelocityCLM.comp
        ((spatialFDeriv W (chart x, t)).comp chart.toContinuousLinearMap)) x :=
    complexAffineVelocityCLM.hasFDerivAt.comp x
      (((hW.differentiable (by simp) (chart x)).hasFDerivAt).comp x chart.hasFDerivAt)
  rw [hD.differentiableAt.lineDeriv_eq_fderiv, hD.fderiv]
  change complexAffineVelocity (spatialFDeriv W (chart x, t)
    (chart (EuclideanSpace.basisFun (Fin 3) ℝ i))) = _
  rw [chart_basisFun]
  apply PiLp.ext
  intro j
  change ((spatialFDeriv W (chart x, t) (basis i)) j : ℂ) =
    ((spatialGradientTensor (spatialFDeriv W (chart x, t))).ofLp (i, j) : ℂ)
  rw [spatialGradientTensor_apply]

theorem lineDeriv_chartVelocity_eq_gradientRow {W : Velocity} (hW : ContDiff ℝ ∞ W)
    (t : ℝ) (x : V) (i : Fin 3) :
    lineDeriv ℝ (chartVelocity W t) x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      affineGradientRow i (spatialGradientTensor (spatialFDeriv W (chart x, t))) :=
  lineDeriv_chartVelocity_eq_gradientRow_of_spatial_slice t
    (hW.comp (contDiff_id.prodMk contDiff_const)) x i

/-- The full derivative of the localized velocity combines the cutoff
    gradient tensor with the term from differentiating the cutoff. -/
noncomputable def affineLocalizedGradientProductLp {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {a b : ℝ} (i : Fin 3)
    (g : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b))
    (u : Lp C³ 2 (rootVolume a b)) : Lp C³ 2 (rootVolume a b) :=
  affineCutoffGradientRowProductLp χ a b i g + affineCutoffDerivativeProductLp hχ hχc a b i u

set_option maxHeartbeats 600000 in
/-- Rewriting the cut gradient tensor against the common field preserves
    the two terms of the cutoff product rule. -/
theorem ae_affineLocalizedGradientProductLp_eq_of_ae {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {a b : ℝ} {g : Spacetime → SpatialGradientTensor}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hG : ∀ᵐ z ∂affineCutoffCylinderMeasure χ a b, G z = χ z.1 • g z)
    (i : Fin 3) (u : Lp C³ 2 (rootVolume a b)) :
    (fun z => affineLocalizedGradientProductLp hχ hχc i G u z) =ᵐ[rootVolume a b]
      fun z => χ (chart z.2) • affineGradientRow i (g (chart z.2, z.1)) +
        lineDeriv ℝ (chartCutoff χ) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) • u z := by
  let r := affineCutoffGradientRowProductLp χ a b i G
  let v := affineCutoffDerivativeProductLp hχ hχc a b i u
  filter_upwards [Lp.coeFn_add r v, ae_affineCutoffGradientRowProductLp_eq_of_ae hG i,
    ae_affineCutoffDerivativeProductLp hχ hχc i u] with z hrv hr hv
  change (r + v) z = _
  exact hrv.trans (congrArg₂ (· + ·) hr hv)

set_option maxHeartbeats 650000 in
/-- Consistent product representatives give the localized velocity and
    gradient identities on almost every spatial slice of the strip. -/
theorem ae_affineLocalizedSlices_eq_of_coherentTensor
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {a b : ℝ}
    {g : Spacetime → SpatialGradientTensor}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hG : ∀ᵐ z ∂affineCutoffCylinderMeasure χ a b, G z = χ z.1 • g z)
    {u : Lp C³ 2 (rootVolume a b)} {U V₀ : Lp AffinePacketVectorL2 2 (timeVolume a b)}
    {V₁ : Fin 3 → Lp AffinePacketVectorL2 2 (timeVolume a b)}
    (hu : RepresentsProductL2 u U)
    (hv : RepresentsProductL2 (affineCutoffVelocityProductLp hχ.continuous hχc a b u) V₀)
    (hw : ∀ i, RepresentsProductL2 (affineLocalizedGradientProductLp hχ hχc i G u) (V₁ i)) :
    (∀ᵐ t ∂timeVolume a b, ∀ᵐ x ∂volume, V₀ t x = χ (chart x) • U t x) ∧
    (∀ᵐ t ∂timeVolume a b, ∀ i, ∀ᵐ x ∂volume,
      V₁ i t x = χ (chart x) • affineGradientRow i (g (chart x, t)) +
        lineDeriv ℝ (chartCutoff χ) x (EuclideanSpace.basisFun (Fin 3) ℝ i) • U t x) := by
  constructor
  · filter_upwards [hu, hv, Measure.ae_ae_of_ae_prod (ae_affineCutoffVelocityProductLp hχ.continuous hχc u)]
      with t hut hvt ht
    filter_upwards [hut, hvt, ht] with x hux hvx hx
    exact hvx.trans (hx.trans (congrArg (fun w : C³ => χ (chart x) • w) hux.symm))
  · apply ae_all_iff.mpr
    intro i
    filter_upwards [hu, hw i, Measure.ae_ae_of_ae_prod (ae_affineLocalizedGradientProductLp_eq_of_ae hχ hχc hG i u)]
      with t hut hwt ht
    filter_upwards [hut, hwt, ht] with x hux hwx hx
    exact hwx.trans (hx.trans (congrArg (fun w : C³ =>
      χ (chart x) • affineGradientRow i (g (chart x, t)) +
        lineDeriv ℝ (chartCutoff χ) x (EuclideanSpace.basisFun (Fin 3) ℝ i) • w) hux.symm))

set_option maxHeartbeats 600000 in
theorem ae_affineLocalizedGradientProductLp_eq_of_spatial_slices {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {a b : ℝ} {W : Velocity}
    (hW : ∀ᵐ t ∂timeVolume a b, ContDiff ℝ ∞ (fun x : Space => W (x, t)))
    {q : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hq : (fun z => q z) =ᵐ[affineCutoffCylinderMeasure χ a b]
      fun z => χ z.1 • spatialGradientTensor (spatialFDeriv W z))
    (i : Fin 3) {u : Lp C³ 2 (rootVolume a b)}
    (hu : ∀ᵐ z ∂rootVolume a b, u z = chartVelocity W z.1 z.2) :
    (fun z => affineLocalizedGradientProductLp hχ hχc i q u z)
      =ᵐ[rootVolume a b] fun z =>
        χ (chart z.2) • lineDeriv ℝ (chartVelocity W z.1) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) +
          lineDeriv ℝ (chartCutoff χ) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) • chartVelocity W z.1 z.2 := by
  have hp : Measure.QuasiMeasurePreserving Prod.fst (rootVolume a b) (timeVolume a b) :=
    Measure.quasiMeasurePreserving_fst
  have hslice : ∀ᵐ z ∂rootVolume a b, ContDiff ℝ ∞ (fun x : Space => W (x, z.1)) :=
    hp.tendsto_ae.eventually hW
  filter_upwards [ae_affineLocalizedGradientProductLp_eq_of_ae hχ hχc hq i u, hu, hslice] with z hg hz hs
  rw [hg, hz, lineDeriv_chartVelocity_eq_gradientRow_of_spatial_slice z.1 hs]

theorem ae_affineLocalizedGradientProductLp_eq {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {a b : ℝ} {W : Velocity} (hW : ContDiff ℝ ∞ W)
    (i : Fin 3) {u : Lp C³ 2 (rootVolume a b)}
    (hu : ∀ᵐ z ∂rootVolume a b, u z = chartVelocity W z.1 z.2) :
    (fun z => affineLocalizedGradientProductLp hχ hχc i (affineCutoffGradientLp hχ.continuous hχc hW a b) u z)
      =ᵐ[rootVolume a b] fun z =>
        χ (chart z.2) • lineDeriv ℝ (chartVelocity W z.1) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) +
          lineDeriv ℝ (chartCutoff χ) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) • chartVelocity W z.1 z.2 := by
  exact ae_affineLocalizedGradientProductLp_eq_of_spatial_slices hχ hχc
    (Eventually.of_forall fun _ => hW.comp (contDiff_id.prodMk contDiff_const))
    (ae_affineCutoffGradientLp_eq hχ.continuous hχc hW a b) i hu

/-- The weighted gradient converges weakly and the cutoff-derivative term
    converges strongly, giving weak convergence of the full product rule. -/
theorem tendsto_affineLocalizedGradientProductLp_inner
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {a b : ℝ} {g : ℕ → Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    {u : ℕ → Lp C³ 2 (rootVolume a b)} {U : Lp C³ 2 (rootVolume a b)}
    (hg : ∀ z, Tendsto (fun n => ⟪z, g n⟫_ℝ) atTop (𝓝 ⟪z, G⟫_ℝ))
    (hu : Tendsto u atTop (𝓝 U)) (i : Fin 3) (z : Lp C³ 2 (rootVolume a b)) :
    Tendsto (fun n => ⟪z, affineLocalizedGradientProductLp hχ hχc i (g n) (u n)⟫_ℂ)
      atTop (𝓝 ⟪z, affineLocalizedGradientProductLp hχ hχc i G U⟫_ℂ) := by
  let D := affineCutoffDerivativeProductLp hχ hχc a b i
  have hD : Tendsto (fun n => D (u n)) atTop (𝓝 (D U)) := (D.continuous.tendsto U).comp hu
  have htest := ((innerSL ℂ z).continuous.tendsto (D U)).comp hD
  simpa only [affineLocalizedGradientProductLp, inner_add_right, Function.comp_apply,
    innerSL_apply_apply, D] using (tendsto_affineCutoffGradientRowProductLp_inner hg i z).add htest

set_option maxHeartbeats 1000000 in
/-- The weak gradient tensor from the energy passage determines the
    distributional derivative of the localized velocity on a time strip.
    The velocity and both terms in the cutoff derivative use the same
    product-space representatives. -/
theorem ae_spatialGradient_eq_of_affineCutoffEnergy_limit_of_spatial_slices
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {a b : ℝ}
    {W : ℕ → Velocity} (hW : ∀ n, ∀ᵐ t ∂timeVolume a b, ContDiff ℝ ∞ (fun x : Space => W n (x, t)))
    {u : ℕ → Lp C³ 2 (rootVolume a b)} {U : Lp C³ 2 (rootVolume a b)}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    {velocity : ℕ → Lp AffinePacketVectorL2 2 (timeVolume a b)}
    {limitVelocity : Lp AffinePacketVectorL2 2 (timeVolume a b)}
    {gradient : ℕ → Fin 3 → Lp AffinePacketVectorL2 2 (timeVolume a b)}
    {limitGradient : Fin 3 → Lp AffinePacketVectorL2 2 (timeVolume a b)}
    {cutoffGrad : ℕ → Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hcutoffGrad : ∀ n, (fun z => cutoffGrad n z) =ᵐ[affineCutoffCylinderMeasure χ a b]
      fun z => χ z.1 • spatialGradientTensor (spatialFDeriv (W n) z))
    (hphysical : ∀ n, ∀ᵐ z ∂rootVolume a b, u n z = chartVelocity (W n) z.1 z.2)
    (hu : Tendsto u atTop (𝓝 U))
    (hG : ∀ z, Tendsto (fun n => ⟪z, cutoffGrad n⟫_ℝ) atTop (𝓝 ⟪z, G⟫_ℝ))
    (hvelocity : ∀ n, RepresentsProductL2 (affineCutoffVelocityProductLp hχ.continuous hχc a b (u n))
      (velocity n))
    (hlimitVelocity : RepresentsProductL2 (affineCutoffVelocityProductLp hχ.continuous hχc a b U) limitVelocity)
    (hgradient : ∀ n i, RepresentsProductL2
      (affineLocalizedGradientProductLp hχ hχc i (cutoffGrad n) (u n)) (gradient n i))
    (hlimitGradient : ∀ i,
      RepresentsProductL2 (affineLocalizedGradientProductLp hχ hχc i G U) (limitGradient i)) :
    ∀ᵐ t ∂timeVolume a b, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (limitVelocity t)) = Lp.toTemperedDistribution (limitGradient i t) := by
  let C := affineCutoffVelocityProductLp hχ.continuous hχc a b
  have hvel (n : ℕ) : ∀ᵐ t ∂timeVolume a b, ∀ᵐ x ∂volume,
      velocity n t x = chartCutoff χ x • chartVelocity (W n) t x := by
    have heq : (fun z => C (u n) z) =ᵐ[rootVolume a b]
        fun z => chartCutoff χ z.2 • chartVelocity (W n) z.1 z.2 :=
      (ae_affineCutoffVelocityProductLp hχ.continuous hχc (u n)).trans
        ((hphysical n).mono fun z hz => congrArg (χ (chart z.2) • ·) hz)
    filter_upwards [hvelocity n, Measure.ae_ae_of_ae_prod heq] with _ h₁ h₂
    exact Filter.EventuallyEq.trans h₁ h₂
  have hgrad (n : ℕ) : ∀ᵐ t ∂timeVolume a b, ∀ i, ∀ᵐ x ∂volume,
      gradient n i t x =
        chartCutoff χ x • lineDeriv ℝ (chartVelocity (W n) t) x (EuclideanSpace.basisFun (Fin 3) ℝ i) +
          lineDeriv ℝ (chartCutoff χ) x (EuclideanSpace.basisFun (Fin 3) ℝ i) • chartVelocity (W n) t x := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [hgradient n i, Measure.ae_ae_of_ae_prod
      (ae_affineLocalizedGradientProductLp_eq_of_spatial_slices hχ hχc (hW n) (hcutoffGrad n) i
        (hphysical n))] with _ h₁ h₂
    exact Filter.EventuallyEq.trans h₁ h₂
  exact ae_spatialGradient_eq_of_localized_smooth_product_limit
    (contDiff_chartCutoff hχ) (hasCompactSupport_chartCutoff hχc)
    (fun n => (hW n).mono fun t ht => contDiff_chartVelocity_of_spatial_slice t ht) hvel hgrad
    hvelocity hlimitVelocity hgradient hlimitGradient
    ((C.continuous.tendsto U).comp hu) (tendsto_affineLocalizedGradientProductLp_inner hχ hχc hG hu)

set_option maxHeartbeats 750000 in
theorem ae_spatialGradient_eq_of_affineCutoffEnergy_limit
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {a b : ℝ}
    {W : ℕ → Velocity} (hW : ∀ n, ContDiff ℝ ∞ (W n))
    {u : ℕ → Lp C³ 2 (rootVolume a b)} {U : Lp C³ 2 (rootVolume a b)}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    {velocity : ℕ → Lp AffinePacketVectorL2 2 (timeVolume a b)}
    {limitVelocity : Lp AffinePacketVectorL2 2 (timeVolume a b)}
    {gradient : ℕ → Fin 3 → Lp AffinePacketVectorL2 2 (timeVolume a b)}
    {limitGradient : Fin 3 → Lp AffinePacketVectorL2 2 (timeVolume a b)}
    (hphysical : ∀ n, ∀ᵐ z ∂rootVolume a b, u n z = chartVelocity (W n) z.1 z.2)
    (hu : Tendsto u atTop (𝓝 U))
    (hG : ∀ z, Tendsto (fun n => ⟪z, affineCutoffGradientLp hχ.continuous hχc (hW n) a b⟫_ℝ)
      atTop (𝓝 ⟪z, G⟫_ℝ))
    (hvelocity : ∀ n, RepresentsProductL2 (affineCutoffVelocityProductLp hχ.continuous hχc a b (u n))
      (velocity n))
    (hlimitVelocity : RepresentsProductL2 (affineCutoffVelocityProductLp hχ.continuous hχc a b U) limitVelocity)
    (hgradient : ∀ n i, RepresentsProductL2
      (affineLocalizedGradientProductLp hχ hχc i (affineCutoffGradientLp hχ.continuous hχc (hW n) a b) (u n))
        (gradient n i))
    (hlimitGradient : ∀ i,
      RepresentsProductL2 (affineLocalizedGradientProductLp hχ hχc i G U) (limitGradient i)) :
    ∀ᵐ t ∂timeVolume a b, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (limitVelocity t)) = Lp.toTemperedDistribution (limitGradient i t) :=
  ae_spatialGradient_eq_of_affineCutoffEnergy_limit_of_spatial_slices hχ hχc
    (fun n => Eventually.of_forall fun _ => (hW n).comp (contDiff_id.prodMk contDiff_const))
    (fun n => ae_affineCutoffGradientLp_eq hχ.continuous hχc (hW n) a b)
    hphysical hu hG hvelocity hlimitVelocity hgradient hlimitGradient

set_option maxHeartbeats 800000 in
/-- The represented gradients identify the derivative of the localized
    velocity on the canonical slices of the product fields. -/
theorem ae_spatialGradient_eq_of_affineCutoffEnergy_product_limit_of_spatial_slices
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {a b : ℝ}
    {W : ℕ → Velocity} (hW : ∀ n, ∀ᵐ t ∂timeVolume a b, ContDiff ℝ ∞ (fun x : Space => W n (x, t)))
    {u : ℕ → Lp C³ 2 (rootVolume a b)} {U : Lp C³ 2 (rootVolume a b)}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    {cutoffGrad : ℕ → Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hcutoffGrad : ∀ n, (fun z => cutoffGrad n z) =ᵐ[affineCutoffCylinderMeasure χ a b]
      fun z => χ z.1 • spatialGradientTensor (spatialFDeriv (W n) z))
    (hphysical : ∀ n, ∀ᵐ z ∂rootVolume a b, u n z = chartVelocity (W n) z.1 z.2)
    (hu : Tendsto u atTop (𝓝 U))
    (hG : ∀ z, Tendsto (fun n => ⟪z, cutoffGrad n⟫_ℝ) atTop (𝓝 ⟪z, G⟫_ℝ)) :
    let v := productL2Slices (affineCutoffVelocityProductLp hχ.continuous hχc a b U)
    let g (i : Fin 3) := productL2Slices (affineLocalizedGradientProductLp hχ hχc i G U)
    ∀ᵐ t ∂timeVolume a b, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (v t)) = Lp.toTemperedDistribution (g i t) :=
  ae_spatialGradient_eq_of_affineCutoffEnergy_limit_of_spatial_slices hχ hχc hW hcutoffGrad hphysical hu hG
    (fun _ => represents_productL2Slices _) (represents_productL2Slices _)
    (fun _ _ => represents_productL2Slices _) (fun _ => represents_productL2Slices _)

set_option maxHeartbeats 800000 in
/-- The cutoff energy limits identify the distributional gradient of the
    localized velocity on the canonical slices of the product fields. -/
theorem ae_spatialGradient_eq_of_affineCutoffEnergy_product_limit
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {a b : ℝ}
    {W : ℕ → Velocity} (hW : ∀ n, ContDiff ℝ ∞ (W n))
    {u : ℕ → Lp C³ 2 (rootVolume a b)} {U : Lp C³ 2 (rootVolume a b)}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hphysical : ∀ n, ∀ᵐ z ∂rootVolume a b, u n z = chartVelocity (W n) z.1 z.2)
    (hu : Tendsto u atTop (𝓝 U))
    (hG : ∀ z, Tendsto (fun n => ⟪z, affineCutoffGradientLp hχ.continuous hχc (hW n) a b⟫_ℝ)
      atTop (𝓝 ⟪z, G⟫_ℝ)) :
    let v := productL2Slices (affineCutoffVelocityProductLp hχ.continuous hχc a b U)
    let g (i : Fin 3) := productL2Slices (affineLocalizedGradientProductLp hχ hχc i G U)
    ∀ᵐ t ∂timeVolume a b, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (v t)) = Lp.toTemperedDistribution (g i t) :=
  ae_spatialGradient_eq_of_affineCutoffEnergy_limit hχ hχc hW hphysical hu hG
    (fun _ => represents_productL2Slices _) (represents_productL2Slices _)
    (fun _ _ => represents_productL2Slices _) (fun _ => represents_productL2Slices _)

private noncomputable abbrev expandingCutoff (χ : Space → ℝ) (k : ℕ) :=
  scaledCutoff (↑(k + 1) : ℝ) χ

theorem contDiff_expandingCutoff {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (k : ℕ) :
    ContDiff ℝ ∞ (expandingCutoff χ k) := by
  let L : Space →L[ℝ] Space := (↑(k + 1) : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Space
  exact hχ.comp L.contDiff

theorem hasCompactSupport_expandingCutoff {χ : Space → ℝ} (hχc : HasCompactSupport χ) (k : ℕ) :
    HasCompactSupport (expandingCutoff χ k) := by
  let r : ℝ := (↑(k + 1) : ℝ)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (by positivity)
  let e : Space ≃L[ℝ] Space := Units.mk0 r hr • ContinuousLinearEquiv.refl ℝ Space
  exact hχc.comp_homeomorph e.toHomeomorph

set_option maxHeartbeats 1400000 in
/-- Coherent weak limits of the cutoff gradient tensors identify the
    uncut gradient on a finite strip. The velocity is sliced canonically
    and the derivative rows are obtained from the metric dissipation. -/
theorem exists_uncut_affineGradientRows_of_product_limits_of_spatial_slices
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {a b D M : ℝ}
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {W : ℕ → Velocity} (hW : ∀ n, ∀ᵐ t ∂timeVolume a b, ContDiff ℝ ∞ (fun x : Space => W n (x, t)))
    {u : ℕ → Lp C³ 2 (rootVolume a b)} {U : Lp C³ 2 (rootVolume a b)}
    {g : Spacetime → SpatialGradientTensor} {F : ℝ → Space ≃L[ℝ] Space}
    {localTensor : ∀ k : ℕ, Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure (expandingCutoff χ k) a b)}
    {sourceTensor : ∀ k : ℕ, ℕ → Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure (expandingCutoff χ k) a b)}
    (hsourceTensor : ∀ k n,
      (fun z => sourceTensor k n z) =ᵐ[affineCutoffCylinderMeasure (expandingCutoff χ k) a b]
        fun z => expandingCutoff χ k z.1 • spatialGradientTensor (spatialFDeriv (W n) z))
    (hphysical : ∀ n, ∀ᵐ z ∂rootVolume a b, u n z = chartVelocity (W n) z.1 z.2)
    (hu : Tendsto u atTop (𝓝 U))
    (hframe : ∀ᵐ t ∂timeVolume a b, ‖(F t).toContinuousLinearMap‖ ≤ M)
    (hg : Measurable g)
    (hd : Integrable
      (fun z : Spacetime => ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
      (stripVolume a b))
    (hlocal : ∀ k, ∀ᵐ z ∂affineCutoffCylinderMeasure (expandingCutoff χ k) a b,
      localTensor k z = expandingCutoff χ k z.1 • g z)
    (hweak : ∀ k z, Tendsto (fun n => ⟪z, sourceTensor k n⟫_ℝ) atTop (𝓝 ⟪z, localTensor k⟫_ℝ)) :
    ∃ G : ℝ → Fin 3 → AffinePacketVectorL2, ∀ᵐ t ∂timeVolume a b, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (Lp.toTemperedDistribution (productL2Slices U t)) = Lp.toTemperedDistribution (G t i) ∧
        ∀ᵐ x ∂volume, G t i x = affineGradientRow i (g (chart x, t)) := by
  classical
  let v := productL2Slices U
  let vCut (k : ℕ) := productL2Slices (affineCutoffVelocityProductLp
    (contDiff_expandingCutoff hχ k).continuous (hasCompactSupport_expandingCutoff hχc k) a b U)
  let gCut (k : ℕ) (i : Fin 3) := productL2Slices (affineLocalizedGradientProductLp
    (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k) i (localTensor k) U)
  let row (t : ℝ) (i : Fin 3) (x : V) := affineGradientRow i (g (chart x, t))
  let G (t : ℝ) (i : Fin 3) : AffinePacketVectorL2 :=
    if h : MemLp (row t i) 2 volume then h.toLp (row t i) else 0
  have hrows : ∀ᵐ t ∂timeVolume a b, ∀ i, ∀ᵐ x ∂volume, G t i x = row t i x := by
    filter_upwards [ae_memLp_affineGradientRows_of_metric_dissipation hframe hg hd] with t ht i
    rw [show G t i = (ht i).toLp (row t i) from dif_pos (ht i)]
    exact (ht i).coeFn_toLp
  have hcut (k : ℕ) := ae_affineLocalizedSlices_eq_of_coherentTensor
    (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k) (hlocal k)
    (represents_productL2Slices U) (represents_productL2Slices _)
    (fun i => represents_productL2Slices _)
  have hgrad (k : ℕ) : ∀ᵐ t ∂timeVolume a b, ∀ i, ∀ᵐ x ∂volume,
      gCut k i t x = chartScaledCutoff χ k x • G t i x +
        lineDeriv ℝ (chartScaledCutoff χ k) x (EuclideanSpace.basisFun (Fin 3) ℝ i) • v t x := by
    filter_upwards [(hcut k).2, hrows] with t hct hGt i
    filter_upwards [hct i, hGt i] with x hcx hGx
    rw [hGx]
    exact hcx
  have hderiv (k : ℕ) := ae_spatialGradient_eq_of_affineCutoffEnergy_product_limit_of_spatial_slices
    (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k) hW
    (hsourceTensor k) hphysical hu (hweak k)
  have hfull := ae_spatialGradient_eq_of_scaledCutoff_identities
    (hχ.differentiable (by simp)) hD hχb hχone
    (u := v) (G := G) (velocity := fun k t => vCut k t) (gradient := fun k t i => gCut k i t)
    (fun k => (hcut k).1) hgrad hderiv
  refine ⟨G, ?_⟩
  filter_upwards [hfull, hrows] with t ht hr i
  exact ⟨ht i, hr i⟩

set_option maxHeartbeats 950000 in
theorem exists_uncut_affineGradientRows_of_product_limits
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {a b D M : ℝ}
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {W : ℕ → Velocity} (hW : ∀ n, ContDiff ℝ ∞ (W n))
    {u : ℕ → Lp C³ 2 (rootVolume a b)} {U : Lp C³ 2 (rootVolume a b)}
    {g : Spacetime → SpatialGradientTensor} {F : ℝ → Space ≃L[ℝ] Space}
    {localTensor : ∀ k : ℕ, Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure (expandingCutoff χ k) a b)}
    (hphysical : ∀ n, ∀ᵐ z ∂rootVolume a b, u n z = chartVelocity (W n) z.1 z.2)
    (hu : Tendsto u atTop (𝓝 U))
    (hframe : ∀ᵐ t ∂timeVolume a b, ‖(F t).toContinuousLinearMap‖ ≤ M)
    (hg : Measurable g)
    (hd : Integrable
      (fun z : Spacetime => ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
      (stripVolume a b))
    (hlocal : ∀ k, ∀ᵐ z ∂affineCutoffCylinderMeasure (expandingCutoff χ k) a b,
      localTensor k z = expandingCutoff χ k z.1 • g z)
    (hweak : ∀ k z, Tendsto (fun n => ⟪z, affineCutoffGradientLp
      (contDiff_expandingCutoff hχ k).continuous (hasCompactSupport_expandingCutoff hχc k) (hW n) a b⟫_ℝ)
      atTop (𝓝 ⟪z, localTensor k⟫_ℝ)) :
    ∃ G : ℝ → Fin 3 → AffinePacketVectorL2, ∀ᵐ t ∂timeVolume a b, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (Lp.toTemperedDistribution (productL2Slices U t)) = Lp.toTemperedDistribution (G t i) ∧
        ∀ᵐ x ∂volume, G t i x = affineGradientRow i (g (chart x, t)) :=
  exists_uncut_affineGradientRows_of_product_limits_of_spatial_slices hχ hχc hD hχb hχone
    (fun n => Eventually.of_forall fun _ => (hW n).comp (contDiff_id.prodMk contDiff_const))
    (fun k n => ae_affineCutoffGradientLp_eq
      (contDiff_expandingCutoff hχ k).continuous (hasCompactSupport_expandingCutoff hχc k) (hW n) a b)
    hphysical hu hframe hg hd hlocal hweak

end NavierStokes
