import PeriodicRecordedAffineAnnularOwnedHighSource
import PeriodicAffineInputChartEnergy
import PeriodicAffineLargeInputSupport

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal InnerProductSpace

namespace NavierStokes

private theorem repr_cutoffL2_physicalSource {A : Set PeriodicSourceIndex}
    (hA : MeasurableSet A) (g : PhysicalPeriodicSource) (m : PeriodicSourceIndex) :
    physicalPeriodicSourceBasis.repr (cutoffL2 hA g) m =
      if m ∈ A then physicalPeriodicSourceBasis.repr g m else 0 := by
  classical
  have h := physicalPeriodicSourceBasis_repr_sub_cutoff hA g m
  dsimp only at h
  rw [map_sub] at h
  change physicalPeriodicSourceBasis.repr g m - physicalPeriodicSourceBasis.repr (cutoffL2 hA g) m = _ at h
  by_cases hm : m ∈ A
  · simp only [if_pos hm] at h ⊢
    exact (sub_eq_zero.mp h).symm
  · simp only [if_neg hm] at h ⊢
    have hc := congrArg (fun z : ℂ => physicalPeriodicSourceBasis.repr g m - z) h
    simpa only [sub_sub_cancel, sub_self] using hc

/-- The input cutoff and the annular restriction on the sum frequency commute. -/
theorem cutoffL2_annularOutputProjection_commute
    {A : Set PeriodicSourceIndex} (hA : MeasurableSet A) (O : Finset WaveVector) (g : PhysicalPeriodicSource) :
    cutoffL2 hA (physicalAnnularOutputProjection O g) =
      physicalAnnularOutputProjection O (cutoffL2 hA g) := by
  classical
  apply physicalPeriodicSourceBasis.repr.injective
  apply lp.ext
  funext z
  simp only [repr_cutoffL2_physicalSource, physicalPeriodicSourceBasis_repr_annularOutputProjection]
  by_cases hA' : z ∈ A <;> by_cases hO : z.1.1 + z.2.1 ∈ O <;> simp only [hA', hO, if_true, if_false]

/-- A real input multiplier can be applied on either side of the annular
    output projection without changing the exact source test. -/
theorem physicalAnnularOutputProjection_commutes_sourceRealMultiplier
    (O : Finset WaveVector) (a : PeriodicSourceIndex → ℝ) (ha : ∀ z, a z ∈ Icc (0 : ℝ) 1)
    (g : PhysicalPeriodicSource) :
    physicalAnnularOutputProjection O (physicalSourceRealMultiplier a ha g) =
      physicalSourceRealMultiplier a ha (physicalAnnularOutputProjection O g) := by
  let P := physicalAnnularOutputProjection O
  let A := physicalSourceRealMultiplier a ha
  let μ := (normalizedFrequencyMeasure (1 : ℝ)).prod (normalizedFrequencyMeasure (1 : ℝ))
  have ha' : ∀ z, |a z| ≤ 1 := fun z => (abs_of_nonneg (ha z).1).trans_le (ha z).2
  have hAg : (A g : PeriodicSourceIndex → ℂ) =ᵐ[μ] fun z => (a z : ℂ) * g z :=
    coeFn_realL2Multiplier (measurable_of_countable a) ha' g
  have hAPg : (A (P g) : PeriodicSourceIndex → ℂ) =ᵐ[μ] fun z => (a z : ℂ) * P g z :=
    coeFn_realL2Multiplier (measurable_of_countable a) ha' (P g)
  have hP (f : PhysicalPeriodicSource) (z : PeriodicSourceIndex) :
      P f z = if z.1.1 + z.2.1 ∈ O then f z else 0 := by
    simpa only [physicalPeriodicSourceBasis_repr] using physicalPeriodicSourceBasis_repr_annularOutputProjection O f z
  change P (A g) = A (P g)
  apply Lp.ext
  filter_upwards [hAg, hAPg] with z hz hz'
  rw [hP (A g), hz, hz', hP g]
  by_cases hO : z.1.1 + z.2.1 ∈ O <;> simp [hO]

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
/-- The two chart-energy debits hold for the same annularly projected
    source and its actual calibrated ownership test. -/
theorem SolvesOn.abs_integral_annularSmoothInput_sourceError_le_dissipation_of_chartEnergy
    {T ν r s origin A M E B₀ B₁ amp k : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hA : 1 ≤ A) (hM : 1 ≤ M) (hE : 0 ≤ E)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hamp : 0 ≤ amp) (hk : 0 < k)
    (O : Finset WaveVector) (a : WaveVector → ℝ) (ha : ∀ q, a q ∈ Icc (0 : ℝ) 1)
    (hGate : ∀ q, q ≠ 0 → 4 * M ≤ frequencyMagnitude q → frequencyMagnitude q ≤ A * (scale : ℝ) → a q = 1)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    {W : Type*} [NormedAddCommGroup W] (w : ℝ → W) (θ : ℝ → Space → Space)
    (S : Set WaveVector) (g₀ : ℝ → PhysicalPeriodicSource) :
    let I := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    (∀ τ ∈ I, ‖w τ‖ ≤ amp) →
    (∀ τ ∈ I, ‖(e τ).toContinuousLinearMap‖ ≤ E ∧ ‖(e τ).symm.toContinuousLinearMap‖ ≤ E) →
    (∀ τ ∈ I, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ I, ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ)) →
    (∀ τ ∈ I, tsupport (θ τ) ⊆ affinePosition (scale : ℝ) (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ I, (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B₀ * ‖w τ‖ ^ 2) →
    (∀ τ ∈ I, (∫ y, ‖fderiv ℝ (θ τ) y‖ ^ 2) ≤ B₁ * ‖w τ‖ ^ 2) →
    (∀ τ ∈ I, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ) (θ τ) S (g₀ τ)) →
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let g := physicalAnnularOutputProjection O ∘ g₀
    let G (t : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin t))
    let GRet (t : ℝ) := physicalSourceRealMultiplier (retainedInputPairWeight a)
      (retainedInputPairWeight_mem_Icc ha) (G t)
    let C₁ := 81 * (180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2) * B₁
    let C₂ := 58320 * B₀
    ∀ hG : MemLp G 2 (ownershipTimeMeasure r s),
      (∃ hRet : MemLp GRet 2 (ownershipTimeMeasure r s), ‖hRet.toLp GRet‖ ≤ ‖hG.toLp G‖) ∧
      ν * |(∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re) - ∫ t in Ioc r s, (⟪GRet t, F t⟫_ℂ).re| ≤
        (k * (scale : ℝ) * amp * (Real.sqrt (C₁ / A) + Real.sqrt (4 * M / (scale : ℝ) * C₂))) *
          (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro I hCap hFrame hdet hθ hCell hNorm hDeriv hSource F g G GRet C₁ C₂ hG
  have hScalePos : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have h₁ : 0 ≤ C₁ / A := div_nonneg (by dsimp only [C₁]; positivity) hApos.le
  have h₂ : 0 ≤ 4 * M / (scale : ℝ) * C₂ := by dsimp only [C₂]; positivity
  have hCut {D : Set PeriodicSourceIndex} (hD : MeasurableSet D) (τ : ℝ) :
      (scale : ℝ) ^ 2 * ‖cutoffL2 hD (g τ)‖ ^ 2 ≤ (scale : ℝ) ^ 2 * ‖cutoffL2 hD (g₀ τ)‖ ^ 2 := by
    change (scale : ℝ) ^ 2 * ‖cutoffL2 hD (physicalAnnularOutputProjection O (g₀ τ))‖ ^ 2 ≤ _
    rw [cutoffL2_annularOutputProjection_commute]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_physicalAnnularOutputProjection_le O (cutoffL2 hD (g₀ τ))) 2) (sq_nonneg _)
  have hLarge (τ : ℝ) (hτ : τ ∈ I) :
      (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalLargeInputSet (A * scale)) (g τ)‖ ^ 2 ≤
        (C₁ / A) * ‖w τ‖ ^ 2 := by
    calc
      _ ≤ (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalLargeInputSet (A * scale)) (g₀ τ)‖ ^ 2 := hCut _ τ
      _ ≤ 81 * (180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 / A) * ∫ y, ‖fderiv ℝ (θ τ) y‖ ^ 2 :=
        affineHighDerivativeSource_largeInput_gradientEnergy_le hscale hA hE (e τ) (hFrame τ hτ).1
          (hFrame τ hτ).2 (hdet τ hτ) (center τ) (corner τ) (hθ τ hτ).1 (hθ τ hτ).2
          (hCell τ hτ) S (g₀ τ) (hSource τ hτ)
      _ ≤ 81 * (180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 / A) * (B₁ * ‖w τ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hDeriv τ hτ) (by positivity)
      _ = _ := by dsimp only [C₁]; ring
  have hSmall (τ : ℝ) (hτ : τ ∈ I) :
      (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalSmallInputSet (4 * M)) (g τ)‖ ^ 2 ≤
        (4 * M / (scale : ℝ) * C₂) * ‖w τ‖ ^ 2 := by
    calc
      _ ≤ (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalSmallInputSet (4 * M)) (g₀ τ)‖ ^ 2 := hCut _ τ
      _ ≤ (58320 * (4 * M / (scale : ℝ))) * (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) :=
        affineHighDerivativeSource_smallInput_receiverEnergy_le hScalePos (by linarith) (e τ) (hdet τ hτ)
          (center τ) (corner τ) (hθ τ hτ).1 (hθ τ hτ).2 (hCell τ hτ) S (g₀ τ) (hSource τ hτ)
      _ ≤ (58320 * (4 * M / (scale : ℝ))) * (B₀ * ‖w τ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hNorm τ hτ) (by positivity)
      _ = _ := by dsimp only [C₂]; ring
  exact hu.abs_integral_smoothInput_sourceError_le_dissipation hν hr hrs hs scale hscale hMpos
    h₁ h₂ hamp hk a ha hGate w g hCap hLarge hSmall cell hG

end NavierStokes
