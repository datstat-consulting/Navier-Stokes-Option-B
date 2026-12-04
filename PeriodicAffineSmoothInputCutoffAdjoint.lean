import PeriodicAffineSmoothInputDissipation
import PeriodicAffineCanonicalInputBounds

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7700000 in
/-- A smooth gate of the canonical cutoff-adjoint source can be fixed
    from its two input cutoffs. The removed work pays with dissipation
    on the source's original physical prefix. -/
theorem SolvesOn.exists_cutoffAdjoint_smoothInput_debit
    {K : Set V} (hK : IsCompact K) {radius E T ν : ℝ} (hradius : 0 ≤ radius)
    (hball : K ⊆ Metric.closedBall (0 : V) radius) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hcomp : HasCompactSupport χ) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∀ {r s origin A M amp k : ℝ},
      0 ≤ r → r ≤ s → s < T → 1 ≤ A → 1 ≤ M → 0 ≤ amp → 0 < k →
      ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
      let R := A * (scale : ℝ)
      ∃ Jgate : Finset ℤ,
        let w (q : WaveVector) := (periodicDyadicOutputMultiplier Jgate q).re
        ∃ (hw : ∀ q, w q ∈ Icc (0 : ℝ) 1),
        (∀ q, q ≠ 0 → 4 * M ≤ frequencyMagnitude q → frequencyMagnitude q ≤ R → w q = 1) ∧
        (∀ q, w q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q < 4 * R) ∧
        ∀ (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
          (z : ℝ → Packet) (Φ : V × ℝ → C³) (S : Set WaveVector) (g : ℝ → PhysicalPeriodicSource),
        let I := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
        let θ (τ : ℝ) (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, τ))
        (∀ τ ∈ I, ‖(e τ).toContinuousLinearMap‖ ≤ E ∧ ‖(e τ).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ τ ∈ I, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
        (∀ τ ∈ I, tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (scale : ℝ) (center τ) (e τ) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
        (∀ τ ∈ I, z τ ∈ packetFourierBand K ∧ ‖z τ‖ ≤ amp) →
        (∀ τ ∈ I, Continuous (fun y => Φ (y, τ))) →
        (∀ τ ∈ I, (fun y => Φ (y, τ)) =ᵐ[(volume : Measure V)] (z τ : V → C³)) →
        (∀ τ ∈ I, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ) (θ τ) S (g τ)) →
        let F := normalizedFourierSourceAt hu zero_lt_one 0
        let G (t : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin t))
        let GRet (t : ℝ) := physicalSourceRealMultiplier (retainedInputPairWeight w)
          (retainedInputPairWeight_mem_Icc hw) (G t)
        ∀ hG : MemLp G 2 (ownershipTimeMeasure r s),
          (∃ hRet : MemLp GRet 2 (ownershipTimeMeasure r s), ‖hRet.toLp GRet‖ ≤ ‖hG.toLp G‖) ∧
          ν * |(∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re) - ∫ t in Ioc r s, (⟪GRet t, F t⟫_ℂ).re| ≤
            (k * (scale : ℝ) * amp * (Real.sqrt (C₁ / A) + Real.sqrt (4 * M / (scale : ℝ) * C₂))) *
              (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hBounds⟩ :=
    exists_cutoffAdjoint_canonical_twoSidedInput_bounds hK hradius hball hE χ hχ hcomp
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro r s origin A M amp k hr hrs hs hA hM hamp hk scale hscale R
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨Jgate, hgate, hCore, hSupp⟩ := exists_periodicDyadicRetainedInputGate (R := R) hMpos
  refine ⟨Jgate, ?_⟩
  intro w
  refine ⟨hgate, hCore, hSupp, ?_⟩
  intro e center corner cell z Φ S g I θ hFrame hDet hCell hz hΦ hRep hG F G GRet hGLp
  have h4M : 1 ≤ 4 * M := by linarith only [hM]
  have hPoint (τ : ℝ) (hτ : τ ∈ I) :=
    hBounds hscale hA h4M (e τ) (hFrame τ hτ).1 (hFrame τ hτ).2 (hDet τ hτ)
      (center τ) (corner τ) (hCell τ hτ) (z τ) (hz τ hτ).1
      (fun y => Φ (y, τ)) (hΦ τ hτ) (hRep τ hτ) S (g τ) (hG τ hτ)
  exact hu.abs_integral_smoothInput_sourceError_le_dissipation hν hr hrs hs scale hscale hMpos
    (div_nonneg hC₁ (zero_le_one.trans hA)) (by positivity) hamp hk w hgate hCore z g
    (fun τ hτ => (hz τ hτ).2) (fun τ hτ => (hPoint τ hτ).1) (fun τ hτ => (hPoint τ hτ).2) cell hGLp

#print axioms SolvesOn.exists_cutoffAdjoint_smoothInput_debit

/-- Fixed chart-energy constants allow both retained input ratios to be
    set before the root scale and observation time are chosen. -/
theorem exists_smoothInput_cutoff_ratios {C₁ C₂ ε : ℝ}
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hε : 0 < ε) :
    ∃ A ≥ (1 : ℝ), ∃ m > (0 : ℝ), 4 * m ≤ 1 ∧
      Real.sqrt (C₁ / A) + Real.sqrt (4 * m * C₂) ≤ ε := by
  let L := (ε / 2) ^ 2
  let A := 1 + C₁ / L
  let m := min (1 / 4) (L / (4 * (C₂ + 1)))
  have hL : 0 < L := sq_pos_of_pos (half_pos hε)
  have hA : 1 ≤ A := le_add_of_nonneg_right (div_nonneg h₁ hL.le)
  have hm : 0 < m := lt_min (by norm_num) (div_pos hL (by positivity))
  have hLarge : C₁ / A ≤ L := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hA)).mpr
    have hEq : L * A = L + C₁ := by
      dsimp only [A]
      field_simp [hL.ne']
    rw [hEq]
    linarith only [hL.le]
  have hSmall : 4 * m * C₂ ≤ L := by
    have hM : m ≤ L / (4 * (C₂ + 1)) := min_le_right _ _
    calc
      _ ≤ 4 * m * (C₂ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 4 * (L / (4 * (C₂ + 1))) * (C₂ + 1) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (by positivity)
      _ = _ := by field_simp [show C₂ + 1 ≠ 0 by positivity]
  refine ⟨A, hA, m, hm, ?_, ?_⟩
  · have h := min_le_left (1 / 4 : ℝ) (L / (4 * (C₂ + 1)))
    change m ≤ 1 / 4 at h
    linarith only [h]
  · have h := add_le_add (Real.sqrt_le_sqrt hLarge) (Real.sqrt_le_sqrt hSmall)
    change _ ≤ Real.sqrt ((ε / 2) ^ 2) + Real.sqrt ((ε / 2) ^ 2) at h
    rw [Real.sqrt_sq (half_pos hε).le] at h
    linarith only [h]

end NavierStokes
