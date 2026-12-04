import CutoffMetricLaplacianContinuity
import PeriodicRecordedAffineAnnularFieldContinuity
import PeriodicAffineRemainderDriftContinuity
import PeriodicAffineLowCutoffShell
import CompactChartIntegrable
import AffineNestedDriftCutoff

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The physical annular shell for a separately localized Taylor drift. -/
noncomputable def periodicTerminalAnnularCutoffShellSourceWithDriftCutoff
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ ζ : Space → ℝ) (u : Velocity) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
  let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
  let drift := parabolicAffineRemainderDrift scale (F z.2)
    (periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))) (center z.2)
  affineLowFrequencyCutoffResidualWithDriftCutoff (F z.2) ν ((scale : ℝ)⁻¹ ^ 2) χ ζ W P drift z

/-- On a plateau enclosing the state cutoff support, the physical shell
    retains just the state-cutoff drift, diffusion, and pressure products. -/
theorem periodicTerminalAnnularCutoffShellSourceWithDriftCutoff_eq_of_plateau
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ ζ : Space → ℝ) (u : Velocity) (z : Spacetime) (hζ : ∀ x ∈ tsupport χ, ζ x = 1) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let drift := parabolicAffineRemainderDrift scale (F z.2)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))) (center z.2)
    periodicTerminalAnnularCutoffShellSourceWithDriftCutoff ν M scale origin O F center χ ζ u z =
      fderiv ℝ χ z.1 (drift z.1) • W z - ν • affineDiffusionCutoffError (F z.2) χ W z +
        (((scale : ℝ)⁻¹ ^ 2) * P z) • (fun i => fderiv ℝ χ z.1 (basis i)) := by
  intro clock B W P drift
  exact affineLowFrequencyCutoffResidualWithDriftCutoff_eq_of_plateau
    (F z.2) ν ((scale : ℝ)⁻¹ ^ 2) χ ζ W P drift z hζ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The actual cutoff-shell residual is jointly continuous and has the
    fixed compact cutoff support on a regular affine chart. -/
theorem SolvesOn.continuousOn_periodicTerminalAnnular_shellSource_with_driftCutoff
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (ζ : V → ℝ) (hζ : Continuous ζ) :
    let χS (x : Space) := χ (chart.symm x)
    let ζS (x : Space) := ζ (chart.symm x)
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let drift (t : ℝ) := parabolicAffineRemainderDrift scale (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let shell (q : ℝ × V) :=
      affineLowFrequencyCutoffResidualWithDriftCutoff (F q.1) ν ((scale : ℝ)⁻¹ ^ 2) χS ζS W P (drift q.1) (chart q.2, q.1)
    ContinuousOn shell (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, ∀ y ∉ tsupport χ, shell (t, y) = 0 := by
  intro χS ζS clock B W P drift shell
  let J := Icc a b ×ˢ (univ : Set V)
  let σ := (scale : ℝ)⁻¹ ^ 2
  let low (q : ℝ × V) := drift q.1 (chart q.2)
  let v (q : ℝ × V) := (1 - ζS (chart q.2)) • low q
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχS' : ContDiff ℝ ∞ (fderiv ℝ χS) := hχS.fderiv_right (by simp)
  have hY : ContinuousOn (fun q : ℝ × V => chart q.2) J :=
    chart.continuous.comp_continuousOn continuous_snd.continuousOn
  have hχval : ContinuousOn (fun q : ℝ × V => χS (chart q.2)) J :=
    hχS.continuous.comp_continuousOn hY
  have hχgrad : ContinuousOn (fun q : ℝ × V => fderiv ℝ χS (chart q.2)) J :=
    hχS'.continuous.comp_continuousOn hY
  obtain ⟨_hFderiv, _hF, hFinv, _hFprime, _hAinv⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  have hInv : ContinuousOn (fun q : ℝ × V => (F q.1).symm.toContinuousLinearMap) J :=
    hFinv.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hLow : ContinuousOn low J :=
    hu.continuousOn_periodicAffine_remainderDrift hν hM hab scale F center hclock hchart
  have hζval : ContinuousOn (fun q : ℝ × V => ζS (chart q.2)) J :=
    (hζ.comp chart.symm.continuous).comp_continuousOn hY
  have hv : ContinuousOn v J := (continuousOn_const.sub hζval).smul hLow
  obtain ⟨hW, hP, hDW⟩ :=
    hu.continuousOn_periodicTerminalAnnular_fields hν hM hab scale O F center hclock hchart
  have hWs (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => W (x, t)) := by
    have hpos : ContDiff ℝ ∞ (fun x : Space => B t x + center t) := (B t).contDiff.add contDiff_const
    exact (spatialTranspose (B t).toContinuousLinearMap).contDiff.comp
      ((smooth_periodicTerminalAnnularVelocity O (fun x => u (x, clock t))).comp hpos)
  have hLap : ContinuousOn (fun q : ℝ × V => metricCutoffLaplacian (F q.1) χS (chart q.2)) J :=
    continuousOn_metricCutoffLaplacian_chart χS hχS F hFinv
  have hdiffSum : ContinuousOn (fun q : ℝ × V => ∑ i : Fin 3,
      fderiv ℝ χS (chart q.2) ((F q.1).symm (basis i)) •
        spatialFDeriv W (chart q.2, q.1) ((F q.1).symm (basis i))) J := by
    apply continuousOn_finset_sum
    intro i _
    let direction (q : ℝ × V) := (F q.1).symm (basis i)
    have hd : ContinuousOn direction J := hInv.clm_apply continuousOn_const
    exact (hχgrad.clm_apply hd).smul (hDW direction hd)
  have hDiff : ContinuousOn (fun q : ℝ × V =>
      affineDiffusionCutoffError (F q.1) χS W (chart q.2, q.1)) J := by
    change ContinuousOn (fun q : ℝ × V => metricCutoffLaplacian (F q.1) χS (chart q.2) •
      W (chart q.2, q.1) + (2 : ℝ) • ∑ i : Fin 3,
      fderiv ℝ χS (chart q.2) ((F q.1).symm (basis i)) •
        spatialFDeriv W (chart q.2, q.1) ((F q.1).symm (basis i))) J
    exact (hLap.smul hW).add (hdiffSum.const_smul (2 : ℝ))
  have hGradVec : ContinuousOn (fun q : ℝ × V => fun i : Fin 3 =>
      fderiv ℝ χS (chart q.2) (basis i)) J := by
    apply continuousOn_pi.mpr
    intro i
    exact hχgrad.clm_apply continuousOn_const
  have hfirst : ContinuousOn (fun q : ℝ × V =>
      fderiv ℝ χS (chart q.2) (low q) • W (chart q.2, q.1)) J :=
    (hχgrad.clm_apply hLow).smul hW
  have hthird : ContinuousOn (fun q : ℝ × V => (σ * P (chart q.2, q.1)) •
      (fun i => fderiv ℝ χS (chart q.2) (basis i))) J := (hP.const_mul σ).smul hGradVec
  have hcutDeriv : ContinuousOn (fun q : ℝ × V => χS (chart q.2) •
      spatialFDeriv W (chart q.2, q.1) (v q) +
        fderiv ℝ χS (chart q.2) (v q) • W (chart q.2, q.1)) J :=
    (hχval.smul (hDW v hv)).add ((hχgrad.clm_apply hv).smul hW)
  have hresult : ContinuousOn (fun q : ℝ × V =>
      fderiv ℝ χS (chart q.2) (low q) • W (chart q.2, q.1) -
      ν • affineDiffusionCutoffError (F q.1) χS W (chart q.2, q.1) +
      (σ * P (chart q.2, q.1)) • (fun i => fderiv ℝ χS (chart q.2) (basis i)) -
      (χS (chart q.2) • spatialFDeriv W (chart q.2, q.1) (v q) +
        fderiv ℝ χS (chart q.2) (v q) • W (chart q.2, q.1))) J :=
    ((hfirst.sub (hDiff.const_smul ν)).add hthird).sub hcutDeriv
  constructor
  · apply hresult.congr
    intro q hq
    have hcut : spatialFDeriv (fun x : Spacetime => χS x.1 • W x) (chart q.2, q.1) (v q) =
        χS (chart q.2) • spatialFDeriv W (chart q.2, q.1) (v q) +
          fderiv ℝ χS (chart q.2) (v q) • W (chart q.2, q.1) :=
      spatialFDeriv_cutoff ((hχS.differentiable (by simp)) _) (((hWs q.1).differentiable (by simp)) _) (v q)
    change affineLowFrequencyCutoffResidualWithDriftCutoff (F q.1) ν σ χS ζS W P (drift q.1) (chart q.2, q.1) = _
    unfold affineLowFrequencyCutoffResidualWithDriftCutoff
    dsimp only
    rw [hcut]
  · intro t _ y hy
    have hSupport : tsupport χS ⊆ chart.symm ⁻¹' tsupport χ :=
      closure_minimal (fun x hx => subset_tsupport χ (show χ (chart.symm x) ≠ 0 from hx))
        ((isClosed_tsupport χ).preimage chart.symm.continuous)
    have hout : chart y ∉ tsupport χS := fun hx =>
      hy (by simpa only [mem_preimage, chart.symm_apply_apply] using hSupport hx)
    exact affineLowFrequencyCutoffResidualWithDriftCutoff_zero_off_support
      (F t) ν σ χS ζS W P (drift t) (chart y, t) hout

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The actual cutoff-shell residual is jointly continuous and has the
    fixed compact cutoff support on a regular affine chart. -/
theorem SolvesOn.continuousOn_periodicTerminalAnnular_shellSource
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    let χS (x : Space) := χ (chart.symm x)
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let drift (t : ℝ) := parabolicAffineRemainderDrift scale (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let shell (q : ℝ × V) :=
      affineLowFrequencyCutoffResidual (F q.1) ν ((scale : ℝ)⁻¹ ^ 2) χS W P (drift q.1) (chart q.2, q.1)
    ContinuousOn shell (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, ∀ y ∉ tsupport χ, shell (t, y) = 0 := by
  exact hu.continuousOn_periodicTerminalAnnular_shellSource_with_driftCutoff hν hM hab
    scale O F center hclock hchart χ hχ χ hχ.continuous

set_option maxHeartbeats 5000000 in
/-- A continuous adjoint test pairs with the cutoff-shell source continuously
    in time on a regular cutoff chart. -/
theorem SolvesOn.continuousOn_periodicTerminalAnnular_shellSource_work_with_driftCutoff
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ζ : V → ℝ) (hζ : Continuous ζ)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b)) :
    let χS (x : Space) := χ (chart.symm x)
    let ζS (x : Space) := ζ (chart.symm x)
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let drift (t : ℝ) := parabolicAffineRemainderDrift scale (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let H (q : ℝ × V) :=
      affineLowFrequencyCutoffResidualWithDriftCutoff (F q.1) ν ((scale : ℝ)⁻¹ ^ 2) χS ζS W P (drift q.1) (chart q.2, q.1)
    let work (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (H (t, y))
    ContinuousOn (fun t => ∫ y : V, work t y) (Icc a b) ∧
      ∀ t ∈ Icc a b, Integrable (work t) := by
  intro χS ζS clock B W P drift H work
  obtain ⟨hH, hHzero⟩ := hu.continuousOn_periodicTerminalAnnular_shellSource_with_driftCutoff hν hM hab scale O F center hclock hchart χ hχ ζ hζ
  have hΨ' : ContinuousOn (fun q : ℝ × V => complexPacketRealVelocity (Ψ (q.2, q.1))) (Icc a b ×ˢ univ) :=
    complexPacketRealVelocity.continuous.comp_continuousOn
      (hΨ.comp continuous_swap.continuousOn (fun q hq => ⟨mem_univ _, hq.1⟩))
  have hpair : ContinuousOn (fun q : ℝ × V => dotVelocity
      (complexPacketRealVelocity (Ψ (q.2, q.1))) (H q)) (Icc a b ×ˢ univ) := by
    unfold dotVelocity
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hΨ').mul ((continuous_apply i).comp_continuousOn hH)
  have hzero (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ tsupport χ) : work t y = 0 := by
    change dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (H (t, y)) = 0
    have hzH : H (t, y) = 0 := hHzero t ht y hy
    rw [hzH]
    simp [dotVelocity]
  constructor
  · exact continuousOn_integral_of_compact_support hc hpair (fun t y ht hy => hzero t ht y hy)
  · intro t ht
    have hslice : ContinuousOn (work t) (tsupport χ) :=
      hpair.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨ht, mem_univ _⟩)
    exact integrable_of_compact_continuousOn_zero_off hc hslice (hzero t ht)

set_option maxHeartbeats 5000000 in
/-- A continuous adjoint test pairs with the cutoff-shell source continuously
    in time on a regular cutoff chart. -/
theorem SolvesOn.continuousOn_periodicTerminalAnnular_shellSource_work
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b)) :
    let χS (x : Space) := χ (chart.symm x)
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let drift (t : ℝ) := parabolicAffineRemainderDrift scale (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let H (q : ℝ × V) :=
      affineLowFrequencyCutoffResidual (F q.1) ν ((scale : ℝ)⁻¹ ^ 2) χS W P (drift q.1) (chart q.2, q.1)
    let work (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (H (t, y))
    ContinuousOn (fun t => ∫ y : V, work t y) (Icc a b) ∧
      ∀ t ∈ Icc a b, Integrable (work t) := by
  exact hu.continuousOn_periodicTerminalAnnular_shellSource_work_with_driftCutoff hν hM hab
    scale O F center hclock hchart χ hχ hc χ hχ.continuous Ψ hΨ

#print axioms SolvesOn.continuousOn_periodicTerminalAnnular_shellSource_work_with_driftCutoff
#print axioms periodicTerminalAnnularCutoffShellSourceWithDriftCutoff_eq_of_plateau
#print axioms SolvesOn.continuousOn_periodicTerminalAnnular_shellSource_work

end NavierStokes
