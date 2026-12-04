import PeriodicAffineCutoffAdjointTrajectory

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem continuous_complexCutoffVelocity : Continuous complexAffineVelocity :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

set_option maxHeartbeats 7000000 in
/-- On one regular compact chart interval, the L² norms of all snapshots
    of the actual compactly supported one-form have a common finite bound. -/
theorem SolvesOn.exists_periodicAffine_cutoff_L2_bound
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let Vcut (q : V × ℝ) := χS (chart q.1) • W (chart q.1, q.2)
    ∃ cap > (0 : ℝ), ∀ t ∈ Icc a b, ∀ v : Packet,
      (∀ᵐ y ∂vol, v y = complexAffineVelocity (Vcut (y, t))) → ‖v‖ ≤ cap := by
  intro χS W Vcut
  have hχS : Continuous χS := hχ.comp chart.symm.continuous
  have hV : ContinuousOn Vcut (univ ×ˢ Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    have h := hu.continuousOn_periodicAffineLowCutoff_testField scale F center hclock hchart χS hχS
      univ (fun _ => basis i) continuousOn_const
    change ContinuousOn (fun q : V × ℝ => dotVelocity (basis i) (Vcut q)) _ at h
    simpa [dotVelocity, basis, Pi.single_apply] using h
  let field (q : ℝ × V) := complexAffineVelocity (Vcut (q.2, q.1))
  let energy (t : ℝ) := ∫ y, ‖field (t, y)‖ ^ 2
  have hfield : ContinuousOn field (Icc a b ×ˢ univ) := by
    apply continuous_complexCutoffVelocity.comp_continuousOn
    exact hV.comp continuous_swap.continuousOn (fun q hq => ⟨mem_univ _, hq.1⟩)
  have hzero (t : ℝ) (y : V) (_ht : t ∈ Icc a b) (hy : y ∉ tsupport χ) : field (t, y) = 0 := by
    have hχzero : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hcut : Vcut (y, t) = 0 := by
      change χ (chart.symm (chart y)) • W (chart y, t) = 0
      rw [chart.symm_apply_apply, hχzero, zero_smul]
    change complexAffineVelocity (Vcut (y, t)) = 0
    rw [hcut]
    apply PiLp.ext
    intro i
    simp [complexAffineVelocity]
  have henergy : ContinuousOn energy (Icc a b) :=
    continuousOn_integral_of_compact_support hc (hfield.norm.pow 2) (by
      intro t y ht hy
      simp [hzero t y ht hy])
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn henergy
  refine ⟨1 + |D|, by positivity, ?_⟩
  intro t ht v hv
  have hnorm : ‖v‖ ^ 2 = energy t := by
    have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v
    rw [L2.inner_def] at h
    calc
      _ = (∫ y, ⟪v y, v y⟫_ℂ).re := h
      _ = ∫ y, (⟪v y, v y⟫_ℂ).re := (integral_re (𝕜 := ℂ) (L2.integrable_inner v v)).symm
      _ = energy t := by
        apply integral_congr_ae
        filter_upwards [hv] with y hy
        rw [hy]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (field (t, y))
  have hbound : ‖v‖ ^ 2 ≤ |D| := by
    rw [hnorm]
    exact (le_abs_self (energy t)).trans ((hD t ht).trans (le_abs_self D))
  have hsq : ‖v‖ ^ 2 ≤ (1 + |D|) ^ 2 := by nlinarith [sq_nonneg |D|, abs_nonneg D]
  exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp hsq

end NavierStokes
