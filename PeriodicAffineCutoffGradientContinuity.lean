import PeriodicAffineCutoffL2Continuity
import PeriodicAffineCutoffSourceContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private noncomputable def toComplex : Space →L[ℝ] C³ :=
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

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000 in
/-- Spatial derivative rows of the compact affine one-form vary
    continuously in time and space on a regular chart interval. -/
theorem SolvesOn.continuousOn_periodicAffine_cutoff_gradient
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (i : Fin 3) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let field (q : ℝ × V) := toComplex (χ q.2 • W (chart q.2, q.1))
    ContinuousOn (fun q : ℝ × V => fderiv ℝ (fun y => field (q.1, y)) q.2 (e i))
      (Icc a b ×ˢ univ) := by
  intro clock B W field
  let J := Icc a b ×ˢ (univ : Set V)
  let Z (q : ℝ × V) := affineSpacetime clock center B (chart q.2, q.1)
  have hc : ContinuousOn center (Icc a b) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  have hBL : ContinuousOn (fun q : ℝ × V => (B q.1).toContinuousLinearMap) J := by
    have h : ContinuousOn (fun q : ℝ × V => (scale : ℝ)⁻¹ • (F q.1).toContinuousLinearMap) J :=
      (he.const_smul ((scale : ℝ)⁻¹)).comp continuous_fst.continuousOn (fun q hq => hq.1)
    simpa only [B, parabolicFrame_toCLM] using h
  have hC : ContinuousOn (fun q : ℝ × V => center q.1) J :=
    hc.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hY : ContinuousOn (fun q : ℝ × V => chart q.2) J :=
    chart.continuous.comp_continuousOn continuous_snd.continuousOn
  have hclockC : Continuous clock :=
    continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  have hZ : ContinuousOn Z J := by
    change ContinuousOn (fun q : ℝ × V => ((B q.1) (chart q.2) + center q.1, clock q.1)) J
    exact ((hBL.clm_apply hY).add hC).prodMk
      (hclockC.comp_continuousOn continuous_fst.continuousOn)
  have hZmap : MapsTo Z J (before T) := fun q hq =>
    (mem_before (Z q) T).mpr (hclock hq.1)
  have hphys : ContinuousOn (fun q : ℝ × V => u (Z q)) J :=
    hu.velocitySmooth.continuousOn.comp hZ hZmap
  have hderiv : ContinuousOn (fun q : ℝ × V => fderivWithin ℝ u (before T) (Z q)) J :=
    (smooth_fderiv_before hu.velocitySmooth).continuousOn.comp hZ hZmap
  have hW : ContinuousOn (fun q : ℝ × V => W (chart q.2, q.1)) J := by
    change ContinuousOn (fun q : ℝ × V => spatialTranspose (B q.1).toContinuousLinearMap (u (Z q))) J
    exact (spatialTranspose.continuous.comp_continuousOn hBL).clm_apply hphys
  have hdir : ContinuousOn (fun q : ℝ × V => (B q.1 (chart (e i)), (0 : ℝ))) J :=
    (hBL.clm_apply continuousOn_const).prodMk continuousOn_const
  have hDW : ContinuousOn (fun q : ℝ × V =>
      spatialTranspose (B q.1).toContinuousLinearMap
        (fderivWithin ℝ u (before T) (Z q) (B q.1 (chart (e i)), 0))) J :=
    (spatialTranspose.continuous.comp_continuousOn hBL).clm_apply (hderiv.clm_apply hdir)
  have hχv : ContinuousOn (fun q : ℝ × V => χ q.2) J :=
    hχ.continuous.comp_continuousOn continuous_snd.continuousOn
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hχd : ContinuousOn (fun q : ℝ × V => fderiv ℝ χ q.2 (e i)) J :=
    ((hχ'.continuous.comp continuous_snd).clm_apply continuous_const).continuousOn
  let grad (q : ℝ × V) := toComplex (χ q.2 •
      (spatialTranspose (B q.1).toContinuousLinearMap
        (fderivWithin ℝ u (before T) (Z q) (B q.1 (chart (e i)), 0))) +
    fderiv ℝ χ q.2 (e i) • W (chart q.2, q.1))
  have hgrad : ContinuousOn grad J :=
    toComplex.continuous.comp_continuousOn ((hχv.smul hDW).add (hχd.smul hW))
  apply hgrad.congr
  intro q hq
  have ht := hclock hq.1
  have hWspace : ContDiff ℝ ∞ (fun x : Space => W (x, q.1)) := by
    have hpos : ContDiff ℝ ∞ (fun x : Space => B q.1 x + center q.1) :=
      (B q.1).contDiff.add contDiff_const
    change ContDiff ℝ ∞ (fun x : Space => spatialTranspose (B q.1).toContinuousLinearMap
      (u (B q.1 x + center q.1, clock q.1)))
    exact (spatialTranspose (B q.1).toContinuousLinearMap).contDiff.comp
      ((smooth_space_slice hu.velocitySmooth ht).comp hpos)
  have hWchart : ContDiff ℝ ∞ (fun y : V => W (chart y, q.1)) := hWspace.comp chart.contDiff
  have hchain : fderiv ℝ (fun y : V => W (chart y, q.1)) q.2 (e i) =
      spatialFDeriv W (chart q.2, q.1) (chart (e i)) := by
    have h := (((hWspace.differentiable (by simp)) (chart q.2)).hasFDerivAt.comp q.2 chart.hasFDerivAt).fderiv
    exact congrArg (fun L : V →L[ℝ] Space => L (e i)) h
  have hcut : DifferentiableAt ℝ (fun y : V => χ y • W (chart y, q.1)) q.2 :=
    ((hχ.differentiable (by simp)) q.2).smul ((hWchart.differentiable (by simp)) q.2)
  have houter := (toComplex.hasFDerivAt.comp q.2 hcut.hasFDerivAt).fderiv
  change fderiv ℝ (fun y : V => toComplex (χ y • W (chart y, q.1))) q.2 =
    toComplex.comp (fderiv ℝ (fun y : V => χ y • W (chart y, q.1)) q.2) at houter
  change fderiv ℝ (fun y : V => toComplex (χ y • W (chart y, q.1))) q.2 (e i) = grad q
  rw [houter]
  change toComplex (fderiv ℝ (fun y : V => χ y • W (chart y, q.1)) q.2 (e i)) = grad q
  rw [fderiv_fun_smul ((hχ.differentiable (by simp)) q.2)
    ((hWchart.differentiable (by simp)) q.2), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, hchain,
    affineOneForm_spatialFDeriv hu.velocitySmooth clock center B _ ht]

end NavierStokes
