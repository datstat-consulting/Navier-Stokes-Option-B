import PeriodicLowFrequencyCutoffResidual
import TerminalFourier

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem modeCharacter_add_position (k : WaveVector) (x y : Space) :
    modeCharacter k (x + y) = modeCharacter k x * modeCharacter k y := by
  simp only [modeCharacter, map_add, Complex.exp_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- At a fixed periodic Fourier cutoff the normalized cutoff drifts of
    frames with bounded norms and inverse norms lie in one compact
    coefficient class. The center is absorbed into the Fourier phases. -/
theorem SolvesOn.exists_compact_periodicLowCutoffTaylorCoefficients
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (M : ℝ)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {E : ℝ} :
    ∃ A : Set (Fin 3 → 𝓢(V, ℝ)), IsCompact A ∧
      (∀ ρ ∈ A, ∀ i, tsupport (ρ i : V → ℝ) ⊆ tsupport χ) ∧
      ∀ t ∈ Ico 0 T, ∀ scale ≥ (1 : ℝ), ∀ (F : Space ≃L[ℝ] Space),
        ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
        ∀ center : Space, periodicLowCutoffTaylorCoefficients χ hχ hc scale M F center
          (fun x => u (x, t)) ∈ A := by
  let S := annularCutoffModes M
  let low := periodicLowVelocityFromParameters S
  let rem := affineTaylorDrift low
  have hrem : ContDiff ℝ ∞ rem := smooth_affineTaylorDrift (smooth_periodicLowVelocityFromParameters S)
  let drift (θ : PeriodicLowParameters S) :=
    schwartzCutoffDrift χ hχ hc (fun y => rem (θ, y))
      (hrem.comp (contDiff_const.prodMk contDiff_id))
  have hcont : Continuous drift :=
    continuous_schwartzCutoffDrift continuous_id χ hχ hc hrem
  let Rf := E * ‖chart.toContinuousLinearMap‖
  let Ri := ‖chart.symm.toContinuousLinearMap‖ * E
  let B := 1 + cellEnergy 0 u₀
  let P : Set (PeriodicLowParameters S) :=
    Metric.closedBall (0 : V →L[ℝ] Space) Rf ×ˢ
      (Metric.closedBall (0 : Space →L[ℝ] V) Ri ×ˢ
        ({0} ×ˢ Metric.closedBall (0 : S → ComplexVelocity) B))
  have hP : IsCompact P :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (isCompact_singleton.prod (isCompact_closedBall _ _)))
  refine ⟨drift '' P, hP.image hcont, ?_, ?_⟩
  · rintro ρ ⟨θ, _, rfl⟩ i
    change tsupport (fun x => χ x * rem (θ, x) i) ⊆ tsupport χ
    exact tsupport_mul_subset_left
  intro t ht scale hscale F hF hFi center
  let w := fun x : Space => u (x, t)
  let θ := periodicLowParameters S scale F center (velocityFourierCoeff w)
  let c (k : S) : ComplexVelocity := modeCharacter k.1 center • velocityFourierCoeff w k.1
  let θ' : PeriodicLowParameters S := (θ.1, θ.2.1, 0, c)
  have hscale' : 0 ≤ scale := zero_le_one.trans hscale
  have hinv : |scale⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hscale')]
    exact inv_le_one_of_one_le₀ hscale
  have hθA : ‖θ.1‖ ≤ Rf := by
    change ‖scale⁻¹ • (F.toContinuousLinearMap.comp chart.toContinuousLinearMap)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ‖F.toContinuousLinearMap.comp chart.toContinuousLinearMap‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hinv
      _ ≤ ‖F.toContinuousLinearMap‖ * ‖chart.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Rf := mul_le_mul_of_nonneg_right hF (norm_nonneg _)
  have hθB : ‖θ.2.1‖ ≤ Ri := by
    change ‖scale⁻¹ • (chart.symm.toContinuousLinearMap.comp F.symm.toContinuousLinearMap)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ‖chart.symm.toContinuousLinearMap.comp F.symm.toContinuousLinearMap‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hinv
      _ ≤ ‖chart.symm.toContinuousLinearMap‖ * ‖F.symm.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Ri := mul_le_mul_of_nonneg_left hFi (norm_nonneg _)
  have hB : 0 ≤ B := add_nonneg zero_le_one (cellEnergy_nonneg 0 u₀)
  have hcoeff (k : S) : ‖c k‖ ≤ B := by
    dsimp only [c]
    rw [norm_smul, norm_modeCharacter, one_mul]
    have hw := hu.smoothPeriodicSolenoidal_slice ht
    exact (norm_velocityFourierCoeff_le_energy hw.1.continuous hw.2.1 k.1).trans
      (add_le_add le_rfl (cellEnergy_le_initial hu hν ht 0))
  have hθ' : θ' ∈ P := by
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hθA,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hθB,
      by simp [θ'],
      by simpa only [Metric.mem_closedBall, dist_zero_right] using
        (pi_norm_le_iff_of_nonneg hB).2 hcoeff⟩
  have hlow : (fun y => low (θ', y)) = fun y => low (θ, y) := by
    funext y
    change θ.2.1 (fun j => (∑ k : S, c k j * modeCharacter k.1 (0 + θ.1 y)).re) =
      θ.2.1 (fun j => (∑ k : S, velocityFourierCoeff w k.1 j *
        modeCharacter k.1 (center + θ.1 y)).re)
    apply congrArg θ.2.1
    funext j
    apply congrArg Complex.re
    apply Finset.sum_congr rfl
    intro k _
    change (modeCharacter k.1 center * velocityFourierCoeff w k.1 j) *
      modeCharacter k.1 (0 + θ.1 y) =
      velocityFourierCoeff w k.1 j * modeCharacter k.1 (center + θ.1 y)
    rw [zero_add, modeCharacter_add_position]
    ring
  refine ⟨θ', hθ', ?_⟩
  funext i
  ext y
  change χ y * rem (θ', y) i = χ y * rem (θ, y) i
  have hy : rem (θ', y) = rem (θ, y) := by
    change low (θ', y) - low (θ', 0) - fderiv ℝ (fun z => low (θ', z)) 0 y =
      low (θ, y) - low (θ, 0) - fderiv ℝ (fun z => low (θ, z)) 0 y
    rw [hlow, congrFun hlow y, congrFun hlow 0]
  rw [hy]

end NavierStokes
