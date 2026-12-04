import RootPointDetectorCutoffTransfer
import PeriodicRecordedAffineAnnularEnergyCapAlternative

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- Enlarging a finite physical spectrum adds exactly the newly admitted
    modes. This identity also holds at the truncated endpoints of a shell. -/
theorem periodicTerminalAnnularVelocity_sub_eq_sdiff
    {S O : Finset WaveVector} (hSO : S ⊆ O) (w : Space → Space) (x : Space) :
    periodicTerminalAnnularVelocity O w x - periodicTerminalAnnularVelocity S w x =
      periodicTerminalAnnularVelocity (O \ S) w x := by
  classical
  funext i
  simp only [Pi.sub_apply, periodicTerminalAnnularVelocity, scalarPolynomial, ← Complex.sub_re]
  rw [← Finset.sum_sdiff hSO, add_sub_cancel_right]

/-- The error between the actual whole-velocity cutoff and the point-hit
    section has two terms. The exterior of the guard is measured in the root
    Fourier band. The guard's added physical modes are measured in the same
    period cell as the cutoff state. -/
theorem abs_re_inner_rootPointDetector_sub_le_guardDebit
    {a C : ℝ} (ha : 0 < a) (center corner : Space) (F : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (hF : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C)
    (χ : V → ℝ) (hχ : Continuous χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition a center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) {S O : Finset WaveVector}
    (hSO : S ⊆ O) (hS : ∀ k, -k ∈ S ↔ k ∈ S) (hO : ∀ k, -k ∈ O ↔ k ∈ O)
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    {K : Set V} (hOne : ∀ ξ ∈ K, p ξ = 1) (U UO US v : Packet) (hv : v ∈ packetFourierBand K) :
    let field (w' : Space → Space) (y : V) := complexAffineVelocity (χ y • (a⁻¹ •
      spatialTranspose F.toContinuousLinearMap (w' (affinePosition a center F (chart y)))))
    (∀ᵐ y ∂vol, UO y = field (periodicTerminalAnnularVelocity O w) y) →
    (∀ᵐ y ∂vol, US y = field (periodicTerminalAnnularVelocity S w) y) →
    |(⟪U, v⟫_ℂ).re - (⟪US, v⟫_ℂ).re| ≤
      (Real.sqrt (∫ ξ : V, ‖(p ξ : ℂ) • (𝓕 (U - UO) : Packet) ξ‖ ^ 2 ∂vol) +
        Real.sqrt (3 * C ^ 2 * (a * ∑ k ∈ O \ S, velocityModeEnergy w k))) * ‖v‖ := by
  classical
  intro field hUO hUS
  have hDiff : ∀ᵐ y ∂vol, (UO - US) y = field (periodicTerminalAnnularVelocity (O \ S) w) y := by
    filter_upwards [Lp.coeFn_sub UO US, hUO, hUS] with y hSub hO' hS'
    change (UO - US) y = UO y - US y at hSub
    rw [hSub, hO', hS']
    let A := spatialTranspose F.toContinuousLinearMap
    let x := affinePosition a center F (chart y)
    change complexAffineVelocityCLM (χ y • (a⁻¹ • A (periodicTerminalAnnularVelocity O w x))) -
      complexAffineVelocityCLM (χ y • (a⁻¹ • A (periodicTerminalAnnularVelocity S w x))) =
      complexAffineVelocityCLM (χ y • (a⁻¹ • A (periodicTerminalAnnularVelocity (O \ S) w x)))
    rw [← map_sub, ← smul_sub, ← smul_sub, ← map_sub, periodicTerminalAnnularVelocity_sub_eq_sdiff hSO]
  have hRem (k : WaveVector) : -k ∈ O \ S ↔ k ∈ O \ S := by
    simp only [Finset.mem_sdiff, hS k, hO k]
  have hBound := norm_sq_recordedAffine_cutoffSlice_le_cellEnergy ha center corner F hdet hF
    (periodicTerminalAnnularVelocity (O \ S) w) (smooth_periodicTerminalAnnularVelocity _ _).continuous
    χ hχ hχ₁ hCell (UO - US) hDiff
  rw [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy hw corner _ hRem] at hBound
  have hNorm := (Real.le_sqrt (norm_nonneg (UO - US)) (show 0 ≤ 3 * C ^ 2 *
    (a * ∑ k ∈ O \ S, velocityModeEnergy w k) from (sq_nonneg _).trans hBound)).mpr hBound
  have hOut := abs_re_inner_rootDetector_sub_le_fourierLeakage p hp hb hOne U UO v hv
  have hIn : |(⟪UO, v⟫_ℂ).re - (⟪US, v⟫_ℂ).re| ≤
      Real.sqrt (3 * C ^ 2 * (a * ∑ k ∈ O \ S, velocityModeEnergy w k)) * ‖v‖ := by
    rw [← Complex.sub_re, ← inner_sub_left]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (UO - US) v).trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg v)))
  exact (abs_sub_le _ (⟪UO, v⟫_ℂ).re _).trans ((add_le_add hOut hIn).trans_eq (add_mul _ _ _).symm)

#print axioms periodicTerminalAnnularVelocity_sub_eq_sdiff
#print axioms abs_re_inner_rootPointDetector_sub_le_guardDebit

end NavierStokes
