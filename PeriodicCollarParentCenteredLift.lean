import PeriodicCollarParentSchwartzReconstruction
import PeriodicRecordedAffineTerminalImagePayment
import PeriodicCollarParentCenteredAnchors

open Set
open scoped SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem exists_schwartzSpace_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : 𝓢(Space, E)) : ∃ C ≥ (0 : ℝ), ∀ x : Space, ‖p x‖ ≤ C / (1 + ‖x‖) ^ (6 : ℕ) := by
  let A := SchwartzMap.seminorm ℝ 0 0 p
  let B := SchwartzMap.seminorm ℝ 6 0 p
  refine ⟨(2 : ℝ) ^ (6 : ℕ) * (A + B), by dsimp only [A, B]; positivity, fun x => ?_⟩
  apply le_two_pow_mul_div_one_add_pow_of_le 6 (norm_nonneg _) (norm_nonneg _)
  · exact (SchwartzMap.norm_le_seminorm ℝ p x).trans (le_add_of_nonneg_right (apply_nonneg _ _))
  · exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ p 6 x).trans (le_add_of_nonneg_left (apply_nonneg _ _))

private noncomputable def readComponentAsVelocity (i : Fin 3) : ℂ →L[ℝ] Space :=
  (ContinuousLinearMap.toSpanSingleton ℝ (basis i)).comp Complex.reCLM

private noncomputable def realPhysicalSchwartzVelocity (ψ : Fin 3 → 𝓢(V, ℂ)) : 𝓢(Space, Space) :=
  ∑ i : Fin 3, SchwartzMap.postcompCLM (readComponentAsVelocity i)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ chart.symm (ψ i))

private theorem realPhysicalSchwartzVelocity_apply (ψ : Fin 3 → 𝓢(V, ℂ)) (x : Space) (i : Fin 3) :
    realPhysicalSchwartzVelocity ψ x i = (ψ i (chart.symm x)).re := by
  simp only [realPhysicalSchwartzVelocity, SchwartzMap.sum_apply, Finset.sum_apply, SchwartzMap.postcompCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    readComponentAsVelocity, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.reCLM_apply, Pi.smul_apply, smul_eq_mul, basis, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The real velocity lift on centered affine chart coordinates. -/
noncomputable def terminalCenteredRealSchwartzLift (scale : ℝˣ) (F : Space ≃L[ℝ] Space)
    (center : Space) (ψ : Fin 3 → 𝓢(V, ℂ)) : 𝓢(Space, Space) :=
  let amp := (scale : ℝ) * Real.sqrt (scale : ℝ)
  let A : Space ≃L[ℝ] Space := scale⁻¹ • F
  amp⁻¹ • SchwartzMap.postcompCLM F.symm.toContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A
      (SchwartzMap.compSubConstCLM ℝ (-center) (realPhysicalSchwartzVelocity ψ)))

theorem terminalCenteredRealSchwartzLift_apply (scale : ℝˣ) (F : Space ≃L[ℝ] Space)
    (center : Space) (ψ : Fin 3 → 𝓢(V, ℂ)) (y : Space) :
    terminalCenteredRealSchwartzLift scale F center ψ y =
      ((scale : ℝ) * Real.sqrt (scale : ℝ))⁻¹ • F.symm
        (fun i => (ψ i (chart.symm (affinePosition (scale : ℝ) center F y))).re) := by
  simp only [terminalCenteredRealSchwartzLift, SchwartzMap.smul_apply, SchwartzMap.postcompCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, SchwartzMap.compSubConstCLM_apply,
    sub_neg_eq_add, ContinuousLinearEquiv.smul_apply, Units.val_inv_eq_inv_val, ContinuousLinearEquiv.coe_coe,
    affinePosition]
  congr 2
  funext i
  exact realPhysicalSchwartzVelocity_apply ψ _ i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5400000 in
/-- The normalized affine lift retains exactly the physical periodization
    of its three supplied Euclidean velocity components. -/
theorem terminalCenteredRealSchwartzLift_periodization (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (F : Space ≃L[ℝ] Space) (center : Space) (ψ : Fin 3 → 𝓢(V, ℂ)) (detector : Space → Space)
    (hRep : ∀ (x : Space) (i : Fin 3), (unitCellPeriodization (fun y => ψ i (chart.symm y)) x).re = detector x i) :
    ∀ x ∈ periodicCell (fun i => center i - 1 / 2),
      detector x = ((scale : ℝ) * Real.sqrt (scale : ℝ)) • F
        (∑' n : WaveVector, terminalCenteredRealSchwartzLift scale F center ψ
          ((scale : ℝ) • F.symm (x + periodicCellIntegerShift n - center))) := by
  classical
  let σ : ℝ := scale
  let P := realPhysicalSchwartzVelocity ψ
  let amp := σ * Real.sqrt σ
  let Q := terminalCenteredRealSchwartzLift scale F center ψ
  have hσ : 0 < σ := hscale
  have hamp : 0 < amp := by dsimp only [amp]; positivity
  have hQ (y : Space) : Q y = amp⁻¹ • F.symm (P (σ⁻¹ • F y + center)) := by
    rw [show Q y = terminalCenteredRealSchwartzLift scale F center ψ y from rfl, terminalCenteredRealSchwartzLift_apply]
    congr 2
    funext i
    exact (realPhysicalSchwartzVelocity_apply ψ _ i).symm
  obtain ⟨C, hC, hDecay⟩ := exists_schwartzSpace_decay Q
  obtain ⟨CP, hCP, hPDecay⟩ := exists_schwartzSpace_decay P
  obtain ⟨_, _, hImages⟩ := exists_norm_periodicChartImageTail_le
  intro x hx
  let L : Space →L[ℝ] Space := amp • F.toContinuousLinearMap
  let I (n : WaveVector) := Q (σ • F.symm (x + periodicCellIntegerShift n - center))
  have hxC : ‖x - center‖ ≤ 1 / 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro i
    change |x i - center i| ≤ 1 / 2
    have hl : center i - 1 / 2 ≤ x i := hx.1 i
    have hh : x i ≤ center i - 1 / 2 + 1 := hx.2 i
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hh]⟩
  have hFd : 0 < ‖F.toContinuousLinearMap‖ + 1 := by positivity
  have hI : Summable I := (hImages hscale hFd hC F
    (le_add_of_nonneg_right zero_le_one) Q hDecay hxC).1.of_norm
  have hTerm (n : WaveVector) : L (I n) = P (x + periodicCellIntegerShift n) := by
    simp only [L, I, hQ, ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, map_smul,
      F.apply_symm_apply, smul_smul, inv_mul_cancel₀ hamp.ne', inv_mul_cancel₀ hσ.ne', one_smul, sub_add_cancel]
  change _ = L (∑' n, I n)
  rw [L.map_tsum hI]
  simp only [hTerm]
  funext i
  let p : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hPS : Summable (fun n => P (x + periodicCellIntegerShift n)) :=
    (summable_norm_unitCellPeriodization_of_decay hCP hPDecay x).of_norm
  change _ = p (∑' n, P (x + periodicCellIntegerShift n))
  rw [p.map_tsum hPS]
  obtain ⟨Cψ, hCψ, hψ⟩ := exists_schwartz_physical_decay (ψ i)
  have hψS := (summable_norm_unitCellPeriodization_of_decay hCψ hψ x).of_norm
  have hReal : (unitCellPeriodization (fun y => ψ i (chart.symm y)) x).re =
      ∑' n, (ψ i (chart.symm (x + periodicCellIntegerShift n))).re := Complex.reCLM.map_tsum hψS
  rw [← hRep x i, hReal]
  exact tsum_congr fun n => (realPhysicalSchwartzVelocity_apply ψ _ i).symm

/-- The real Schwartz lift of the actual sampled detector may be put in
    the centered affine chart. Its physical periodization is exactly the
    original detector on the whole centered cell. -/
theorem exists_centered_affine_lift_ownershipClusterVelocityTest_grid
    (H : Finset GridPhase) (a : OwnershipInputPacketIndex → ℂ) (s : ℂ) {scale : ℝ} (hscale : 0 < scale)
    (F : Space ≃L[ℝ] Space) (center : Space) :
    let J := periodicConvectionGridOwnershipInputs H
    let D := ownershipInputClusterModes J
    let v (n : WaveVector) := s • ownershipClusterVelocityTest J a n
    let corner : Space := fun i => center i - 1 / 2
    ∃ Q : 𝓢(Space, Space), ∃ C ≥ (0 : ℝ),
      (∀ y, ‖Q y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) ∧
      ∀ x ∈ periodicCell corner,
        realFourierPacket D (fun n => conjugateVelocity (v n)) x = (scale * Real.sqrt scale) • F
          (∑' n : WaveVector, Q (scale • F.symm (x + periodicCellIntegerShift n - center))) := by
  classical
  intro J D v corner
  let anchor (z : GridPhase) := centeredTorusPointLift center (periodicPacketGridPoint z.2.1)
  have hAnchor (z : GridPhase) : torusPoint (anchor z) = periodicPacketGridPoint z.2.1 :=
    torusPoint_centeredTorusPointLift center _
  obtain ⟨ψ, _, hRep⟩ := exists_periodized_schwartz_lift_ownershipClusterVelocityTest_grid_with_anchors H a s anchor hAnchor
  let σ := Units.mk0 scale hscale.ne'
  let Q := terminalCenteredRealSchwartzLift σ F center ψ
  obtain ⟨C, hC, hDecay⟩ := exists_schwartzSpace_decay Q
  exact ⟨Q, C, hC, hDecay, terminalCenteredRealSchwartzLift_periodization σ hscale F center ψ
    (realFourierPacket D (fun n => conjugateVelocity (v n))) hRep⟩

#print axioms terminalCenteredRealSchwartzLift_periodization
#print axioms exists_centered_affine_lift_ownershipClusterVelocityTest_grid

end NavierStokes
