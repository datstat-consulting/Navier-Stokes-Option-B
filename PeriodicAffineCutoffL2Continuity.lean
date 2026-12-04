import CompactSupportL2Continuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem continuous_complexAffineVelocity' : Continuous complexAffineVelocity :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

set_option maxHeartbeats 7000000 in
/-- The actual compactly supported affine one-form is continuous in L²
    throughout every regular compact chart interval. -/
theorem SolvesOn.continuousOn_periodicAffine_cutoff_L2
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (U : ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol,
      U t y = complexAffineVelocity
        (χ (chart.symm (chart y)) •
          affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u (chart y, t))) :
    ContinuousOn U (Icc a b) := by
  let χS (x : Space) := χ (chart.symm x)
  let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
  let Vcut (q : V × ℝ) := χS (chart q.1) • W (chart q.1, q.2)
  have hχS : Continuous χS := hχ.comp chart.symm.continuous
  have hV : ContinuousOn Vcut (univ ×ˢ Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    have h := hu.continuousOn_periodicAffineLowCutoff_testField scale F center hclock hchart χS hχS
      univ (fun _ => basis i) continuousOn_const
    change ContinuousOn (fun q : V × ℝ => dotVelocity (basis i) (Vcut q)) _ at h
    simpa [dotVelocity, basis, Pi.single_apply] using h
  let field (q : ℝ × V) := complexAffineVelocity (Vcut (q.2, q.1))
  have hfield : ContinuousOn field (Icc a b ×ˢ univ) := by
    apply continuous_complexAffineVelocity'.comp_continuousOn
    exact hV.comp continuous_swap.continuousOn (fun q hq => ⟨mem_univ _, hq.1⟩)
  have hzero (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ tsupport χ) : field (t, y) = 0 := by
    have hχzero : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hcut : Vcut (y, t) = 0 := by
      change χ (chart.symm (chart y)) • W (chart y, t) = 0
      rw [chart.symm_apply_apply, hχzero, zero_smul]
    change complexAffineVelocity (Vcut (y, t)) = 0
    rw [hcut]
    apply PiLp.ext
    intro i
    simp [complexAffineVelocity]
  exact continuousOn_packet_of_joint_continuous_compactSupport χ hc field U hfield hzero hU

end NavierStokes
