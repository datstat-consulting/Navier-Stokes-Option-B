import PeriodicAffineHighSourceShell
import PeriodicLowFrequencyJointChart
import PeriodicAffineMetricSourceLeakageContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000 in
/-- The actual high-convection field is jointly continuous in a regular
    affine chart and vanishes outside the spatial cutoff. -/
theorem SolvesOn.continuousOn_periodicAffine_highConvection
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) :
    let χS (x : Space) := χ (chart.symm x)
    let high (q : ℝ × V) := periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart q.2, q.1)
    ContinuousOn high (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, ∀ y ∉ tsupport χ, high (t, y) = 0 := by
  intro χS high
  let J := Icc a b ×ˢ (univ : Set V)
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let X (q : ℝ × V) := B q.1 (chart q.2) + center q.1
  let Z (q : ℝ × V) : Spacetime := (X q, clock q.1)
  have hc : ContinuousOn center (Icc a b) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  obtain ⟨_hFderiv, _hF, hFinv, _hFprime, _hAinv⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  have hBL : ContinuousOn (fun q : ℝ × V => (B q.1).toContinuousLinearMap) J := by
    have h : ContinuousOn (fun q : ℝ × V => (scale : ℝ)⁻¹ • (F q.1).toContinuousLinearMap) J :=
      (he.const_smul ((scale : ℝ)⁻¹)).comp continuous_fst.continuousOn (fun q hq => hq.1)
    simpa only [B, parabolicFrame_toCLM] using h
  have hC : ContinuousOn (fun q : ℝ × V => center q.1) J :=
    hc.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hY : ContinuousOn (fun q : ℝ × V => chart q.2) J :=
    chart.continuous.comp_continuousOn continuous_snd.continuousOn
  have hX : ContinuousOn X J := (hBL.clm_apply hY).add hC
  have hclockC : Continuous clock :=
    continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  have hZ : ContinuousOn Z J := hX.prodMk (hclockC.comp_continuousOn continuous_fst.continuousOn)
  have hZmap : MapsTo Z J (before T) := fun q hq => (mem_before (Z q) T).mpr (hclock hq.1)
  have hphys : ContinuousOn (fun q : ℝ × V => u (Z q)) J :=
    hu.velocitySmooth.continuousOn.comp hZ hZmap
  have hlow : ContinuousOn (fun q : ℝ × V => periodicLowFrequencyVelocity M
      (fun x => u (x, clock q.1)) (X q)) J :=
    hu.continuousOn_periodicLowFrequencyVelocityAlongChart hν hM hab scale hclock X hX
  have hhigh : ContinuousOn (fun q : ℝ × V => u (Z q) - periodicLowFrequencyVelocity M
      (fun x => u (x, clock q.1)) (X q)) J := hphys.sub hlow
  have hInv : ContinuousOn (fun q : ℝ × V => (F q.1).symm.toContinuousLinearMap) J :=
    hFinv.comp continuous_fst.continuousOn (fun q hq => hq.1)
  let v (q : ℝ × V) := (scale : ℝ)⁻¹ • (F q.1).symm
    (u (Z q) - periodicLowFrequencyVelocity M (fun x => u (x, clock q.1)) (X q))
  have hv : ContinuousOn v J := (hInv.clm_apply hhigh).const_smul ((scale : ℝ)⁻¹)
  have hdir : ContinuousOn (fun q : ℝ × V => (B q.1 (v q), (0 : ℝ))) J :=
    (hBL.clm_apply hv).prodMk continuousOn_const
  have hderiv : ContinuousOn (fun q : ℝ × V => fderivWithin ℝ u (before T) (Z q)) J :=
    (smooth_fderiv_before hu.velocitySmooth).continuousOn.comp hZ hZmap
  have hgrad : ContinuousOn (fun q : ℝ × V =>
      spatialTranspose (B q.1).toContinuousLinearMap (fderivWithin ℝ u (before T) (Z q) (B q.1 (v q), 0))) J :=
    (spatialTranspose.continuous.comp_continuousOn hBL).clm_apply (hderiv.clm_apply hdir)
  have hχv : ContinuousOn (fun q : ℝ × V => χ q.2) J :=
    hχ.comp_continuousOn continuous_snd.continuousOn
  have hcont : ContinuousOn (fun q : ℝ × V => -(χ q.2 •
      spatialTranspose (B q.1).toContinuousLinearMap (fderivWithin ℝ u (before T) (Z q) (B q.1 (v q), 0)))) J :=
    (hχv.smul hgrad).neg
  constructor
  · apply hcont.congr
    intro q hq
    change -(χS (chart q.2) • spatialFDeriv W (chart q.2, q.1) (v q)) = _
    rw [affineOneForm_spatialFDeriv hu.velocitySmooth clock center B _ (hclock hq.1)]
    simp only [χS, chart.symm_apply_apply, Z, X, affineSpacetime]
  · intro t _ht y hy
    change -(χS (chart y) • _) = 0
    rw [show χS (chart y) = 0 by
      simpa only [χS, chart.symm_apply_apply] using image_eq_zero_of_notMem_tsupport hy, zero_smul, neg_zero]

set_option maxHeartbeats 5000000 in
/-- A continuous adjoint test pairs with high convection continuously
    in time on a regular cutoff chart. -/
theorem SolvesOn.continuousOn_periodicAffine_highConvection_work
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b)) :
    let χS (x : Space) := χ (chart.symm x)
    let work (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t))
    ContinuousOn (fun t => ∫ y : V, work t y) (Icc a b) ∧
      ∀ t ∈ Icc a b, Integrable (work t) := by
  intro χS work
  let H (q : ℝ × V) := periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart q.2, q.1)
  obtain ⟨hH, hHzero⟩ := hu.continuousOn_periodicAffine_highConvection hν hM hab scale F center hclock hchart χ hχ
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

end NavierStokes
