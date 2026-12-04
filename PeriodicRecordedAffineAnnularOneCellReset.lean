import PeriodicRecordedAffineAnnularEnergyCapAlternative
import PeriodicRecordedAffineAnnularProjectedCap
import PeriodicCoreStopping

open Filter MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
/-- At the regular reset, every actual hard-annular state with a proportional
    output floor is uniformly small after any contractive cutoff fitting in
    the moving cell. The scale threshold precedes the cutoff. -/
theorem SolvesOn.exists_periodicTerminalAnnular_oneCell_reset_norm_lt
    {T ν reset lo C ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hReset : reset ∈ Ico 0 T)
    (hLo : 0 < lo) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ O : Finset WaveVector,
      (∀ n, -n ∈ O ↔ n ∈ O) → (∀ n ∈ O, lo * scale ≤ frequencyMagnitude n) →
      ∀ (center corner : Space) (F : Space ≃L[ℝ] Space), LinearMap.det F.toLinearEquiv.toLinearMap = 1 →
      ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C →
      ∀ (χ : V → ℝ), Continuous χ → (∀ y, |χ y| ≤ 1) →
        tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition scale center F ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
        ∀ U : Packet,
        (∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • (scale⁻¹ •
          spatialTranspose F.toContinuousLinearMap (periodicTerminalAnnularVelocity O (fun x => u (x, reset))
            (affinePosition scale center F (chart y)))))) →
        ‖U‖ < ε := by
  obtain ⟨M, hM, hSmall⟩ := hu.exists_small_band_reset hReset (show 0 < (1 : ℝ) by norm_num)
  let A := 3 * C ^ 2 / (4 * lo ^ 2)
  let Λ := max 1 (max (M / lo) (1 + A / ε ^ 2))
  have hΛ : 1 ≤ Λ := le_max_left _ _
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale O hSym hFloor center corner F hdet hF χ hχ hχ₁ hCell U hU
  have hs : 0 < scale := (zero_lt_one.trans_le hΛ).trans_le hscale
  have hloScale : M ≤ lo * scale := by
    have h := ((le_max_left (M / lo) _).trans (le_max_right (1 : ℝ) _)).trans hscale
    simpa only [mul_comm scale lo] using (div_le_iff₀ hLo).mp h
  let w := periodicTerminalAnnularVelocity O (fun x => u (x, reset))
  have hEnergy : scale * cellEnergy corner w ≤ 1 / (4 * lo ^ 2 * scale) := by
    dsimp only [w]
    rw [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy (hu.smoothPeriodicSolenoidal_slice hReset)
      corner O hSym]
    have h := (lt_div_iff₀ (mul_pos hLo hs)).mp (hSmall (lo * scale) O hloScale hFloor)
    apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num : 0 < (4 : ℝ)) (pow_pos hLo 2)) hs)).mpr
    convert h.le using 1 <;> ring
  have hNorm := norm_sq_recordedAffine_cutoffSlice_le_cellEnergy hs center corner F hdet hF w
    (smooth_periodicTerminalAnnularVelocity O _).continuous χ hχ hχ₁ hCell U hU
  have hScaled : ‖U‖ ^ 2 ≤ A / scale := by
    refine (hNorm.trans (mul_le_mul_of_nonneg_left hEnergy (by positivity))).trans_eq ?_
    dsimp only [A]
    ring
  have hcut : A / ε ^ 2 < scale := (lt_one_add _).trans_le
    (((le_max_right (M / lo) _).trans (le_max_right (1 : ℝ) _)).trans hscale)
  have hεsq : A / scale < ε ^ 2 := (div_lt_iff₀ hs).mpr (by
    simpa only [mul_comm scale] using (div_lt_iff₀ (sq_pos_of_pos hε)).mp hcut)
  exact (sq_lt_sq₀ (norm_nonneg U) hε.le).mp (hScaled.trans_lt hεsq)

#print axioms SolvesOn.exists_periodicTerminalAnnular_oneCell_reset_norm_lt

end NavierStokes
