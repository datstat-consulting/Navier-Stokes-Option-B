import AffineBesselTime

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

/-- Zero extension of a physical force preserves its work on the active
    window when tested on the enclosing measure. -/
theorem integrable_and_integral_indicator_rootEnergyWork
    {μ : Measure ℝ} {J : Set ℝ} (hJ : MeasurableSet J) (f test : ℝ → Packet)
    (hwork : Integrable (fun t => (⟪f t, test t⟫_ℂ).re) (μ.restrict J)) :
    Integrable (fun t => (⟪J.indicator f t, test t⟫_ℂ).re) μ ∧
      (∫ t, (⟪J.indicator f t, test t⟫_ℂ).re ∂μ) = ∫ t, (⟪f t, test t⟫_ℂ).re ∂(μ.restrict J) := by
  classical
  have heq : (fun t => (⟪J.indicator f t, test t⟫_ℂ).re) =
      J.indicator (fun t => (⟪f t, test t⟫_ℂ).re) := by
    funext t
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht, indicator_of_mem ht]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, inner_zero_left, Complex.zero_re]
  rw [heq, integral_indicator hJ]
  exact ⟨(integrable_indicator_iff hJ).mpr hwork, rfl⟩

set_option maxHeartbeats 780000 in
/-- The energy test of the signed Bessel ledger equals the physical work of
    each realized force and the energy test of the registry tail. Only the
    pointwise positive Sobolev representation of the energy test is used. -/
theorem integrable_and_integral_signedRootResidualEnergy_eq_sum
    {μ : Measure ℝ} {s : ℝ} (hs : 0 ≤ s) {ι : Type*} (J : Finset ι)
    (R tail start boundary test testCoordinate : ℝ → Packet) (force : ι → ℝ → Packet)
    (hTest : ∀ᵐ t ∂μ, RepresentsFourierSobolev s (test t) (testCoordinate t)) :
    let work (f : ℝ → Packet) (t : ℝ) := (⟪f t, test t⟫_ℂ).re
    let paired (f : ℝ → Packet) (t : ℝ) := realSobolevResidualPairing (f t) (testCoordinate t)
    (∀ᵐ t ∂μ, R t = negativeBesselSnapshot s hs (start t) +
      (∑ j ∈ J, negativeBesselSnapshot s hs (force j t)) +
      negativeBesselSnapshot s hs (boundary t) + tail t) →
    Integrable (work start) μ →
    (∀ j ∈ J, Integrable (work (force j)) μ) →
    Integrable (work boundary) μ → Integrable (paired tail) μ →
    Integrable (paired R) μ ∧
      (∫ t, paired R t ∂μ) = (∫ t, work start t ∂μ) +
        (∑ j ∈ J, ∫ t, work (force j) t ∂μ) + (∫ t, work boundary t ∂μ) + (∫ t, paired tail t ∂μ) := by
  intro work paired hLedger hStart hForce hBoundary hTail
  let rhs (t : ℝ) := work start t + (∑ j ∈ J, work (force j) t) + work boundary t + paired tail t
  have hPair : paired R =ᵐ[μ] rhs := by
    filter_upwards [hLedger, hTest] with t hr ht
    have hCancel (f : Packet) :
        realSobolevResidualPairing (negativeBesselSnapshot s hs f) (testCoordinate t) =
          (⟪f, test t⟫_ℂ).re := by
      rw [realSobolevResidualPairing_apply]
      exact congrArg Complex.re (@inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
        (IsScalarTower.restrictScalars ℝ ℂ C³) s (test t) f (testCoordinate t)
        (negativeBesselSnapshot s hs f) ht (represents_negativeBesselSnapshot s hs f))
    change realSobolevResidualPairing (R t) (testCoordinate t) = rhs t
    rw [hr]
    simp only [rhs, work, paired, map_add, map_sum, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sum_apply, hCancel]
  have hSum : Integrable (fun t => ∑ j ∈ J, work (force j) t) μ := integrable_finset_sum J hForce
  have hRhs : Integrable rhs μ := ((hStart.add hSum).add hBoundary).add hTail
  refine ⟨hRhs.congr hPair.symm, ?_⟩
  rw [integral_congr_ae hPair]
  let sumWork (t : ℝ) := ∑ j ∈ J, work (force j) t
  let preWork (t : ℝ) := work start t + sumWork t
  let totalWork (t : ℝ) := preWork t + work boundary t
  have hMain : (∫ t, rhs t ∂μ) = (∫ t, totalWork t ∂μ) + ∫ t, paired tail t ∂μ :=
    integral_add ((hStart.add hSum).add hBoundary) hTail
  have hTotal : (∫ t, totalWork t ∂μ) = (∫ t, preWork t ∂μ) + ∫ t, work boundary t ∂μ :=
    integral_add (hStart.add hSum) hBoundary
  have hPre : (∫ t, preWork t ∂μ) = (∫ t, work start t ∂μ) + ∫ t, sumWork t ∂μ :=
    integral_add hStart hSum
  have hSumWork : (∫ t, sumWork t ∂μ) = ∑ j ∈ J, ∫ t, work (force j) t ∂μ := integral_finset_sum J hForce
  rw [hMain, hTotal, hPre, hSumWork]

end NavierStokes
