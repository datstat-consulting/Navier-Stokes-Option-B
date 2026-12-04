import PeriodicAffineOwnedReceiverEnergyCap
import AffineCutoffAdjointDerivativeEnergy
import PeriodicAffineInputChartEnergy
import PeriodicAffineSmoothInputGate

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The receiver and derivative caps are fixed before the cutoff radius.
    Only the pressure test gains an inverse cutoff-radius factor. -/
theorem exists_scaledCutoffProjectedAdjoint_chart_and_derivative_caps
    {K : Set V} (hK : IsCompact K) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hχb : ∀ x, |χ x| ≤ 1) {E : ℝ} (hE : 0 ≤ E) :
    ∃ B₀ ≥ (0 : ℝ), ∃ B₁ ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R →
      ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ E →
      ∀ (z : AffinePacketVectorL2), z ∈ packetFourierBand K → ∀ (Φ : V → C³), Continuous Φ →
      Φ =ᵐ[(volume : Measure V)] (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z : V → C³) →
      let ψ (x : Space) := complexPacketRealVelocity (Φ (chart.symm x))
      let θ (x : Space) := scaledCutoff R χ x • ψ x
      ContDiff ℝ 1 θ ∧ HasCompactSupport θ ∧
      (∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2) ≤ B₀ * ‖z‖ ^ 2 ∧
      (∫ y, ‖fderiv ℝ θ y‖ ^ 2) ≤ B₁ * ‖z‖ ^ 2 ∧
      Real.sqrt (∫ y, |fderiv ℝ (scaledCutoff R χ) y (ψ y)| ^ 2) ≤ (D / R) * ‖z‖ := by
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨d, hd⟩ := hcχ.exists_bound_of_continuousOn (hχ₁.continuous_fderiv one_ne_zero).continuousOn
  let U := max d 0
  have hU : 0 ≤ U := le_max_right _ _
  have hDU (x : Space) : ‖fderiv ℝ χ x‖ ≤ U := by
    by_cases hx : x ∈ tsupport χ
    · exact (hd x hx).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      exact hU
  obtain ⟨B₁, hB₁, hEnergy⟩ := exists_cutoffProjectedAdjoint_fderiv_energy_cap hK hχ₁ hχb hU hDU
  obtain ⟨D, hD, hPressure⟩ := exists_cutoffProjectedAdjoint_scaled_derivative_cap hχ₁ hcχ
  let A := Real.sqrt 3 * (E * 1 * ‖complexPacketRealVelocity‖)
  refine ⟨A ^ 2, sq_nonneg _, B₁, hB₁, D, hD, ?_⟩
  intro R hR e he z hz Φ hΦ hrep ψ θ
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let L : Space →L[ℝ] Space := R⁻¹ • ContinuousLinearMap.id ℝ Space
  have hχR : ContDiff ℝ ∞ (scaledCutoff R χ) := hχ.comp L.contDiff
  have hcR := hasCompactSupport_scaledCutoff hcχ hRpos
  let zP := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z
  have hzP : zP ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand _ K hz
  have hΦs : ContDiff ℝ ∞ Φ := continuous_representative_of_compact_packetBand_smooth hK hzP hΦ hrep
  have hθ : ContDiff ℝ 1 θ := ((hχR.of_le (by simp)).smul
    ((complexPacketRealVelocity.contDiff.comp (hΦs.comp chart.symm.contDiff)).of_le (by simp)))
  have hMass : Real.sqrt (∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2) ≤ A * ‖z‖ :=
    sqrt_sum_sq_cutoffProjectedAdjoint_chart_le hχR.continuous hcR zero_le_one (fun x => hχb (R⁻¹ • x))
      hE e he z Φ hΦ hrep
  have h₀ : 0 ≤ ∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hMassSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hMass 2
  rw [Real.sq_sqrt h₀, mul_pow] at hMassSq
  exact ⟨hθ, hcR.smul_right, hMassSq, (hEnergy hR z hz Φ hΦ hrep).2, hPressure hRpos z Φ hΦ hrep⟩

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 4200000 in
/-- Both smooth input debits of the actual cutoff-adjoint source have
    constants that precede the dilation radius and the root scale. -/
theorem SolvesOn.exists_scaledCutoffAdjoint_smoothInput_debit
    {K : Set V} (hK : IsCompact K) {T ν E : ℝ} (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hχb : ∀ x, |χ x| ≤ 1) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∀ {r s origin Rcut A M amp k : ℝ},
      0 ≤ r → r ≤ s → s < T → 1 ≤ Rcut → 1 ≤ A → 1 ≤ M → 0 ≤ amp → 0 < k →
      ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
      let R := A * (scale : ℝ)
      ∃ Jgate : Finset ℤ,
        let w (q : WaveVector) := (periodicDyadicOutputMultiplier Jgate q).re
        ∃ hw : ∀ q, w q ∈ Icc (0 : ℝ) 1,
        (∀ q, q ≠ 0 → 4 * M ≤ frequencyMagnitude q → frequencyMagnitude q ≤ R → w q = 1) ∧
        (∀ q, w q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q < 4 * R) ∧
        ∀ (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
          (z : ℝ → AffinePacketVectorL2) (Φ : V × ℝ → C³) (S : Set WaveVector) (g : ℝ → PhysicalPeriodicSource),
        let I := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
        let θ (τ : ℝ) (y : Space) := scaledCutoff Rcut χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
        (∀ τ ∈ I, ‖(e τ).toContinuousLinearMap‖ ≤ E ∧ ‖(e τ).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ τ ∈ I, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
        (∀ τ ∈ I, tsupport (scaledCutoff Rcut χ) ⊆ affinePosition (scale : ℝ) (center τ) (e τ) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
        (∀ τ ∈ I, z τ ∈ packetFourierBand K ∧ ‖z τ‖ ≤ amp) →
        (∀ τ ∈ I, Continuous (fun y => Φ (y, τ))) →
        (∀ τ ∈ I, (fun y => Φ (y, τ)) =ᵐ[(volume : Measure V)]
          (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³)) →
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
  obtain ⟨B₀, hB₀, B₁, hB₁, _, _, hCaps⟩ := exists_scaledCutoffProjectedAdjoint_chart_and_derivative_caps
    hK hχ hcχ hχb hE
  let C₁ := 81 * (180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2) * B₁
  let C₂ := 58320 * B₀
  refine ⟨C₁, by dsimp only [C₁]; positivity, C₂, by dsimp only [C₂]; positivity, ?_⟩
  intro r s origin Rcut A M amp k hr hrs hs hRcut hA hM hamp hk scale hscale R
  obtain ⟨Jgate, hGate, hCore, hSupport⟩ := exists_periodicDyadicRetainedInputGate (R := R) (zero_lt_one.trans_le hM)
  refine ⟨Jgate, ?_⟩
  intro w
  refine ⟨hGate, hCore, hSupport, ?_⟩
  intro e center corner cell z Φ S g I θ hFrame hDet hCell hz hΦ hRep hSource F G GRet hG
  have hCap (τ : ℝ) (hτ : τ ∈ I) := hCaps hRcut (e τ) (hFrame τ hτ).1 (z τ) (hz τ hτ).1
    (fun y => Φ (y, τ)) (hΦ τ hτ) (hRep τ hτ)
  have hθCell (τ : ℝ) (hτ : τ ∈ I) :
      tsupport (θ τ) ⊆ affinePosition (scale : ℝ) (center τ) (e τ) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)} := by
    refine (closure_minimal ?_ (isClosed_tsupport (scaledCutoff Rcut χ))).trans (hCell τ hτ)
    intro y hy
    by_contra h
    have hZero : scaledCutoff Rcut χ y = 0 := image_eq_zero_of_notMem_tsupport h
    exact hy (by simp [θ, hZero])
  exact hu.abs_integral_smoothInput_sourceError_le_dissipation_of_chartEnergy hν hr hrs hs scale hscale hA hM
    hE hB₀ hB₁ hamp hk w hGate hCore e center corner cell z θ S g (fun τ hτ => (hz τ hτ).2)
    hFrame hDet (fun τ hτ => ⟨(hCap τ hτ).1, (hCap τ hτ).2.1⟩) hθCell
    (fun τ hτ => (hCap τ hτ).2.2.1) (fun τ hτ => (hCap τ hτ).2.2.2.1) hSource hG

end NavierStokes
