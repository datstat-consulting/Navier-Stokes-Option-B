import RootParabolicChildCollar
import RootPacketAnalysisMatrix
import RootChannelAffineCommutator

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVolume := (vol).prod vol
private noncomputable abbrev punitShells : Finset Unit := {()}

private noncomputable def tubeIndicator (T : Set (V × V)) : V × V → ℝ :=
  T.indicator (fun _ => 1)

private theorem measurable_tubeIndicator {T : Set (V × V)} (hT : MeasurableSet T) :
    Measurable (tubeIndicator T) :=
  measurable_const.indicator hT

private theorem abs_tubeIndicator_le_one (T : Set (V × V)) (z : V × V) :
    |tubeIndicator T z| ≤ 1 := by
  by_cases h : z ∈ T <;> simp [tubeIndicator, h]

private theorem tubeIndicator_comp (T : Set (V × V)) (P : V × V → V × V) :
    tubeIndicator T ∘ P = tubeIndicator (P ⁻¹' T) := by
  funext z
  by_cases hz : P z ∈ T <;> simp [tubeIndicator, hz]

private noncomputable def singleTubeSynthesis
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {T : Set (V × V)} (hT : MeasurableSet T) (u : Packet) : Packet :=
  finiteRootVelocity punitShells (fun _ => p) (fun _ => hp) (fun _ => hb)
    (fun _ => ψ) (fun _ => hψ) (fun _ => tubeIndicator T) (fun _ => measurable_tubeIndicator hT)
    (fun _ => abs_tubeIndicator_le_one T) u

set_option maxHeartbeats 1200000 in
private theorem re_inner_singleTubeSynthesis
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {T : Set (V × V)} (hT : MeasurableSet T) (u : Packet) :
    (⟪singleTubeSynthesis p hp hb ψ hψ hT u, u⟫_ℂ).re =
      ∫ z in T, ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let P := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let B := rootFourierBand p hp hb
  let W := shortTimeFourierIsometry ψ hψ
  let M := shortTimeAntiWick ψ hψ (tubeIndicator T) (measurable_tubeIndicator hT) (abs_tubeIndicator_le_one T)
  let Q := singleTubeSynthesis p hp hb ψ hψ hT u
  let Y := rootVelocityPacketAnalysis p hp hb ψ hψ u
  let y (i : Fin 3) := W (B (C u i))
  have hq (i : Fin 3) : C Q i = B (M (B (C u i))) := by
    simp only [Q, singleTubeSynthesis, finiteRootVelocity, C, LinearIsometryEquiv.apply_symm_apply,
      finiteRootChannel, punitShells, Finset.sum_singleton, B, M]
  have hInner (i : Fin 3) : (⟪C Q i, C u i⟫_ℂ).re = ∫ z in T, ‖y i z‖ ^ 2 ∂phaseVolume := by
    have hB : B.adjoint = B := rootFourierBand_adjoint p hp hb
    have hMove := (B.adjoint_inner_right (M (B (C u i))) (C u i)).symm
    rw [hB] at hMove
    rw [hq i, hMove]
    change (⟪antiWick W (tubeIndicator T) (measurable_tubeIndicator hT) (abs_tubeIndicator_le_one T) (B (C u i)),
      B (C u i)⟫_ℂ).re = _
    rw [antiWick_quadratic, ← integral_indicator hT]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change tubeIndicator T z * ‖y i z‖ ^ 2 = T.indicator (fun x => ‖y i x‖ ^ 2) z
    by_cases hz : z ∈ T <;> simp [tubeIndicator, hz]
  have hCoord (i : Fin 3) : P Y i = y i := by
    change P (P.symm (WithLp.toLp 2 y)) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hAe (i : Fin 3) : ∀ᵐ z ∂phaseVolume, y i z = Y z i := by
    rw [← hCoord i]
    exact ae_vectorL2Coordinates phaseVolume Y i
  have hInt (i : Fin 3) : Integrable (fun z => ‖y i z‖ ^ 2) phaseVolume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (y i))).mp (Lp.memLp (y i))
  change (⟪Q, u⟫_ℂ).re = _
  rw [← C.inner_map_map, PiLp.inner_apply, Complex.re_sum]
  simp_rw [hInner]
  rw [← integral_finset_sum Finset.univ (fun i _ => (hInt i).integrableOn)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hAe)] with z hz
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hz i)

private theorem inner_rootParabolicVectorSignalTransport
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V) (u v : Packet) :
    let U := rootParabolicSignalTransport q hq A hdet b
    ⟪rootVectorSignalTransport U u, rootVectorSignalTransport U v⟫_ℂ = ⟪u, v⟫_ℂ := by
  intro U
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  calc
    _ = ∑ i : Fin 3, ⟪U (C u i), U (C v i)⟫_ℂ := by
      rw [← C.inner_map_map, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [vectorL2Coordinates_rootVectorSignalTransport, vectorL2Coordinates_rootVectorSignalTransport]
    _ = ∑ i : Fin 3, ⟪C u i, C v i⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [U, rootParabolicSignalTransport, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.inner_map_map]
    _ = _ := by rw [← C.inner_map_map, PiLp.inner_apply]

private theorem rootParabolic_amplitude_sq {q : ℝ} (hq : 0 < q) :
    (q / Real.sqrt (q ^ 3)) ^ 2 = q⁻¹ := by
  rw [div_pow, Real.sq_sqrt (pow_nonneg hq.le _)]
  field_simp [hq.ne']

private theorem compLpL_scaled_id (c : ℂ) (u : Packet) :
    (c • ContinuousLinearMap.id ℂ C³).compLpL 2 vol u = c • u := by
  apply Lp.ext
  filter_upwards [(c • ContinuousLinearMap.id ℂ C³).coeFn_compLpL (p := 2) (μ := vol) u,
    Lp.coeFn_smul c u] with x hx hs
  exact hx.trans hs.symm

set_option maxHeartbeats 3000000 in
/-- A prescribed root tube and its inverse-transported child tube have
    the exact same packet mass up to the parabolic energy factor. -/
theorem integral_sq_rootParabolicCollarTubeMass
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (pRoot : V → ℝ) (hpRoot : Measurable pRoot) (hbRoot : ∀ ξ, |pRoot ξ| ≤ 1)
    (ψRoot : 𝓢(V, ℂ)) (hψRoot : (∫⁻ y : V, ‖ψRoot y‖ₑ ^ (2 : ℕ)) = 1)
    {T : Set (V × V)} (hT : MeasurableSet T) (u : Packet) :
    let p := pRoot ∘ rootParabolicChildFrequency q A
    let hp : Measurable p := hpRoot.comp (A.toContinuousLinearMap.adjoint.continuous.const_smul q).measurable
    let hb (ξ : V) := hbRoot (rootParabolicChildFrequency q A ξ)
    let ψ := rootParabolicChildWindow q hq A ψRoot
    let hψ := rootParabolicChildWindow_normalized q hq A hdet ψRoot hψRoot
    let Tchild := rootParabolicChildPhase q A b ⁻¹' T
    let U := rootParabolicSignalTransport q hq A hdet b
    let Uroot := ((q / Real.sqrt (q ^ 3) : ℝ) : ℂ) • rootVectorSignalTransport U u
    (∫ z in T, ‖rootVelocityPacketAnalysis pRoot hpRoot hbRoot ψRoot hψRoot Uroot z‖ ^ 2 ∂phaseVolume) =
      q⁻¹ * ∫ z in Tchild, ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  intro p hp hb ψ hψ Tchild U Uroot
  let c : ℝ := q / Real.sqrt (q ^ 3)
  let v := rootVectorSignalTransport U
  have hTchild : MeasurableSet Tchild := (continuous_rootParabolicChildPhase q A b).measurable hT
  have hTransport := finiteRootVelocity_rootParabolic_of_prescribed_root_collar punitShells q hq A hdet b
    (fun _ => pRoot) (fun _ => hpRoot) (fun _ => hbRoot) (fun _ => ψRoot) (fun _ => hψRoot)
    (fun _ => tubeIndicator T) (fun _ => measurable_tubeIndicator hT)
    (fun _ => abs_tubeIndicator_le_one T) (q : ℂ) (ContinuousLinearMap.id ℂ C³) u
  simp only [← Complex.ofReal_div, compLpL_scaled_id] at hTransport
  have hA : singleTubeSynthesis pRoot hpRoot hbRoot ψRoot hψRoot hT Uroot =
      (c : ℂ) • v (singleTubeSynthesis p hp hb ψ hψ hTchild u) := by
    simpa only [singleTubeSynthesis, tubeIndicator_comp] using hTransport
  rw [← re_inner_singleTubeSynthesis pRoot hpRoot hbRoot ψRoot hψRoot hT Uroot,
    ← re_inner_singleTubeSynthesis p hp hb ψ hψ hTchild u, hA]
  change (⟪(c : ℂ) • v _, (c : ℂ) • v u⟫_ℂ).re = _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    inner_rootParabolicVectorSignalTransport q hq A hdet b]
  change (Complex.ofReal (c * c) * ⟪singleTubeSynthesis p hp hb ψ hψ hTchild u, u⟫_ℂ).re =
    q⁻¹ * (⟪singleTubeSynthesis p hp hb ψ hψ hTchild u, u⟫_ℂ).re
  rw [Complex.re_ofReal_mul, ← pow_two c, rootParabolic_amplitude_sq hq]

/-- In an affine chart the covector map costs its squared operator norm,
    while the same root tube keeps its reciprocal-scale weight. -/
theorem integral_sq_rootParabolicCovectorCollarTubeMass_le
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (pRoot : V → ℝ) (hpRoot : Measurable pRoot) (hbRoot : ∀ ξ, |pRoot ξ| ≤ 1)
    (ψRoot : 𝓢(V, ℂ)) (hψRoot : (∫⁻ y : V, ‖ψRoot y‖ₑ ^ (2 : ℕ)) = 1)
    {T : Set (V × V)} (hT : MeasurableSet T) (D : C³ →L[ℂ] C³) (u : Packet) :
    let p := pRoot ∘ rootParabolicChildFrequency q A
    let hp : Measurable p := hpRoot.comp (A.toContinuousLinearMap.adjoint.continuous.const_smul q).measurable
    let hb (ξ : V) := hbRoot (rootParabolicChildFrequency q A ξ)
    let ψ := rootParabolicChildWindow q hq A ψRoot
    let hψ := rootParabolicChildWindow_normalized q hq A hdet ψRoot hψRoot
    let Tchild := rootParabolicChildPhase q A b ⁻¹' T
    let U := rootParabolicSignalTransport q hq A hdet b
    let L := ((q : ℂ) / (Real.sqrt (q ^ 3) : ℂ)) • D
    let Uroot := L.compLpL 2 vol (rootVectorSignalTransport U u)
    (∫ z in T, ‖rootVelocityPacketAnalysis pRoot hpRoot hbRoot ψRoot hψRoot Uroot z‖ ^ 2 ∂phaseVolume) ≤
      q⁻¹ * ‖D‖ ^ 2 * ∫ z in Tchild, ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  intro p hp hb ψ hψ Tchild U L Uroot
  have hRoot : Uroot = ((q / Real.sqrt (q ^ 3) : ℝ) : ℂ) • rootVectorSignalTransport U (D.compLpL 2 vol u) := by
    change L.compLpL 2 vol (rootVectorSignalTransport U u) = _
    rw [show L = ((q / Real.sqrt (q ^ 3) : ℝ) : ℂ) • D by rw [Complex.ofReal_div],
      ContinuousLinearMap.smul_compLpL, ContinuousLinearMap.smul_apply, rootVectorSignalTransport_compLpL]
  rw [hRoot, integral_sq_rootParabolicCollarTubeMass q hq A hdet b pRoot hpRoot hbRoot ψRoot hψRoot hT, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (integral_sq_rootVelocityPacketAnalysis_compLpL_le p hp hb ψ hψ D u Tchild) (inv_nonneg.mpr hq.le)

#print axioms integral_sq_rootParabolicCollarTubeMass
#print axioms integral_sq_rootParabolicCovectorCollarTubeMass_le

end NavierStokes
