import AffineIntegrableStress
import AffineBesselDirection
import AffineCutoff
import RootAffinePressureMetric
import RealFieldComplexPacketPairing

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private noncomputable abbrev e := EuclideanSpace.basisFun (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
private noncomputable abbrev negThree : Packet →L[ℝ] Packet :=
  @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num)

private theorem real_smul_complexVector (a : ℝ) (z : C³) : a • z = (a : ℂ) • z := by
  apply PiLp.ext
  intro i
  exact Complex.real_smul

private theorem besselFluxDerivativeL1_eq_negThree_derivative
    (i : Fin 3) (q : Lp C³ 1 vol) (f : 𝓢(V, C³))
    (hq : (q : V → C³) =ᵐ[vol] (f : V → C³)) :
    besselFluxDerivativeL1 i q = negThree ((LineDeriv.lineDerivOp (e i) f).toLp 2 vol) := by
  let d := LineDeriv.lineDerivOp (e i) f
  have hWeight : Function.HasTemperateGrowth (fun ξ : V => ⟪ξ, e i⟫_ℝ) := by
    rw [show (fun ξ : V => ⟪ξ, e i⟫_ℝ) = (innerSL ℝ (e i) : V → ℝ) from
      funext fun ξ => real_inner_comm _ _]
    exact (innerSL ℝ (e i)).hasTemperateGrowth
  have hFourier (ξ : V) : (𝓕 d : 𝓢(V, C³)) ξ =
      besselPartialDerivativeSymbol i ξ • (𝓕 f : 𝓢(V, C³)) ξ := by
    rw [show d = LineDeriv.lineDerivOp (e i) f from rfl, SchwartzMap.fourier_lineDerivOp_eq]
    change (2 * Real.pi * Complex.I) •
        SchwartzMap.smulLeftCLM C³ (fun x : V => ⟪x, e i⟫_ℝ) (𝓕 f) ξ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hWeight]
    let z : C³ := (𝓕 f : 𝓢(V, C³)) ξ
    let κ : ℂ := 2 * Real.pi * Complex.I
    calc
      κ • (⟪ξ, e i⟫_ℝ • z) = κ • ((⟪ξ, e i⟫_ℝ : ℂ) • z) :=
        congrArg (κ • ·) (real_smul_complexVector _ _)
      _ = besselPartialDerivativeSymbol i ξ • z := by rw [smul_smul]; rfl
  have hRep : ∀ᵐ ξ ∂vol, negThree (d.toLp 2 vol) ξ = annularSobolevWeight (-3) ξ •
      (𝓕 (d.toLp 2 vol) : Packet) ξ :=
    represents_negativeBesselSnapshot 3 (by norm_num) (d.toLp 2 vol)
  rw [SchwartzMap.toLp_fourier_eq] at hRep
  apply Lp.ext
  filter_upwards [coeFn_besselFluxDerivativeL1 i q, hRep, (𝓕 d : 𝓢(V, C³)).coeFn_toLp 2 vol]
    with ξ hL hR hd
  change negThree (d.toLp 2 vol) ξ = annularSobolevWeight (-3) ξ •
    ((𝓕 d : 𝓢(V, C³)).toLp 2 vol) ξ at hR
  rw [hL, hR, hd, hFourier, Real.fourier_congr_ae hq, ← SchwartzMap.fourier_coe,
    real_smul_complexVector (annularSobolevWeight (-3) ξ), smul_smul]

private theorem sum_flux_derivatives_eq_physical
    {w v : Space → Space} (hw : Differentiable ℝ w) (hv : Differentiable ℝ v) (x : Space) :
    (∑ i : Fin 3, fderiv ℝ (fun y => v y i • w y) x (basis i)) =
      fderiv ℝ w x (v x) + spatialDivergence v x • w x := by
  have hterm (i : Fin 3) : fderiv ℝ (fun y => v y i • w y) x (basis i) =
      v x i • fderiv ℝ w x (basis i) + coordinateDerivative i (fun y => v y i) x • w x := by
    have hdv : DifferentiableAt ℝ (fun y => v y i) x :=
      ((ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).differentiable.comp hv) x
    rw [fderiv_fun_smul hdv (hw x)]
    rfl
  simp_rw [hterm]
  have hb : (∑ i : Fin 3, v x i • basis i) = v x := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  simp only [← map_smul, ← map_sum, hb, spatialDivergence]

private theorem affineStressColumn_real_product (i : Fin 3) (w v : Space) :
    affineStressColumn i (velocityPressureStress (complexAffineVelocity w) (complexAffineVelocity v)) =
      complexAffineVelocityCLM (v i • w) := by
  apply PiLp.ext
  intro j
  change (w j : ℂ) * (v i : ℂ) = (v i * w j : ℝ)
  rw [Complex.ofReal_mul, mul_comm]

set_option maxHeartbeats 700000 in
private theorem affineBesselStressDivergenceL1_eq_negThree_of_columns
    (D : C³ ≃L[ℂ] C³) (S : Lp ComplexPressureStress 1 vol)
    (g : Fin 3 → 𝓢(V, C³))
    (hg : ∀ i, ((affineStressColumn i).compLpL 1 vol S : V → C³) =ᵐ[vol] (g i : V → C³)) :
    affineBesselStressDivergenceL1 D S =
      affineBesselLerayCoordinate D
        (negThree ((∑ i, LineDeriv.lineDerivOp (e i) (g i) : 𝓢(V, C³)).toLp 2 vol)) := by
  change affineBesselLerayCoordinate D (besselStressDivergenceL1 S) = _
  let d (i : Fin 3) := LineDeriv.lineDerivOp (e i) (g i)
  have hr : (∑ i, d i : 𝓢(V, C³)).toLp 2 vol = ∑ i, (d i).toLp 2 vol :=
    map_sum (SchwartzMap.toLpCLM ℂ C³ 2 vol) d Finset.univ
  change affineBesselLerayCoordinate D (besselStressDivergenceL1 S) =
    affineBesselLerayCoordinate D (negThree ((∑ i, d i : 𝓢(V, C³)).toLp 2 vol))
  rw [hr, map_sum]
  apply congrArg (affineBesselLerayCoordinate D)
  simp only [besselStressDivergenceL1, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  exact Finset.sum_congr rfl fun i _ => besselFluxDerivativeL1_eq_negThree_derivative
    i ((affineStressColumn i).compLpL 1 vol S) (g i) (hg i)

set_option maxHeartbeats 3500000 in
/-- The same compact smooth slice yields both its physical stress divergence
    and its projected order-minus-three convection coordinate. The cutoff's
    metric-divergence contribution is retained in the physical representative. -/
theorem exists_affineCompactPhysicalConvection
    (F : Space ≃L[ℝ] Space) (w : Space → Space) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (u : Packet)
    (hu : ∀ᵐ y ∂vol, u y = complexAffineVelocity (w (chart y))) :
    let D := affineFrameInverseTranspose F
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    let v := affineSharp F ∘ w
    let S := velocityPressureStressL1 u (M.compLpL 2 vol u)
    ∃ r : Packet,
      (∀ᵐ y ∂vol, r y = complexAffineVelocity
        (fderiv ℝ w (chart y) (v (chart y)) + spatialDivergence v (chart y) • w (chart y))) ∧
      affineBesselStressDivergenceL1 D S =
        affineBesselLerayCoordinate D (@negativeBesselSnapshotCLM C³ _ _ _
          (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num) r) := by
  intro D M v S
  let p (i : Fin 3) (x : Space) := v x i • w x
  let f (i : Fin 3) (y : V) := complexAffineVelocityCLM (p i (chart y))
  have hv : ContDiff ℝ ∞ v := (affineSharp F).contDiff.comp hw
  have hp (i : Fin 3) : ContDiff ℝ ∞ (p i) := ((contDiff_apply ℝ ℝ i).comp hv).smul hw
  have hf (i : Fin 3) : ContDiff ℝ ∞ (f i) := complexAffineVelocityCLM.contDiff.comp
    ((hp i).comp chart.contDiff)
  have hfc (i : Fin 3) : HasCompactSupport (f i) :=
    ((hwc.smul_left (f := fun x => v x i)).comp_left (map_zero complexAffineVelocityCLM)).comp_homeomorph
      chart.toHomeomorph
  let g (i : Fin 3) : 𝓢(V, C³) := (hfc i).toSchwartzMap (hf i)
  let d (i : Fin 3) := LineDeriv.lineDerivOp (e i) (g i)
  let r : Packet := (∑ i, d i : 𝓢(V, C³)).toLp 2 vol
  have hRead (i : Fin 3) (y : V) : d i y =
      complexAffineVelocityCLM (fderiv ℝ (p i) (chart y) (basis i)) := by
    have hb : chart (e i) = basis i := by rw [EuclideanSpace.basisFun_apply]; rfl
    change LineDeriv.lineDerivOp (e i) (g i) y = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (complexAffineVelocityCLM ∘ p i ∘ chart) y (e i) = _
    have hd := complexAffineVelocityCLM.hasFDerivAt.comp y
      (((hp i).differentiable (by simp) (chart y)).hasFDerivAt.comp y chart.hasFDerivAt)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact congrArg (fun b => complexAffineVelocityCLM (fderiv ℝ (p i) (chart y) b)) hb
  let q (i : Fin 3) : Lp C³ 1 vol := (affineStressColumn i).compLpL 1 vol S
  have hq (i : Fin 3) : (q i : V → C³) =ᵐ[vol] (g i : V → C³) := by
    filter_upwards [hu, coeFn_velocityPressureStressL1 u (M.compLpL 2 vol u),
      M.coeFn_compLpL (p := 2) (μ := vol) u, (affineStressColumn i).coeFn_compLpL S]
      with y huy hStress hM hCol
    change q i y = affineStressColumn i (S y) at hCol
    change S y = velocityPressureStress (u y) (M.compLpL 2 vol u y) at hStress
    change M.compLpL 2 vol u y = M (u y) at hM
    have hMetric : M (complexAffineVelocity (w (chart y))) =
        complexAffineVelocity (v (chart y)) := affineFramePressureMetric_apply_real F _
    change q i y = complexAffineVelocityCLM (v (chart y) i • w (chart y))
    rw [hCol, hStress, hM, huy, hMetric]
    exact affineStressColumn_real_product i (w (chart y)) (v (chart y))
  refine ⟨r, ?_, affineBesselStressDivergenceL1_eq_negThree_of_columns D S g hq⟩
  filter_upwards [(∑ i, d i : 𝓢(V, C³)).coeFn_toLp 2 vol] with y hy
  change r y = complexAffineVelocityCLM _
  rw [hy, SchwartzMap.sum_apply]
  simp only [hRead, ← map_sum]
  exact congrArg complexAffineVelocityCLM (sum_flux_derivatives_eq_physical
    (hw.differentiable (by simp)) (hv.differentiable (by simp)) (chart y))

#print axioms exists_affineCompactPhysicalConvection

end NavierStokes
