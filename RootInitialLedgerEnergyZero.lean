import RootMaskedMomentumLedger
import AffineBesselTime

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

/-- An empty predecessor mask and zero initial boundary have zero initial
    residual in the signed ledger. -/
theorem maskedMomentumResidual_start_eq_zero_of_empty_predecessor
    {E H : Type*} [AddCommGroup E] [AddCommGroup H]
    (D : E →+ H) (Q : E →+ E) (B : E →+ (E →+ H)) (v : E) {start boundary : H}
    (hQ : Q v = 0) (hBoundary : boundary = 0)
    (hStart : maskedMomentumResidual D Q B v = start + boundary) : start = 0 := by
  have hz : maskedMomentumResidual D Q B v = 0 := by
    simp only [maskedMomentumResidual, hQ, map_zero, AddMonoidHom.zero_apply, add_zero]
  simpa only [hz, hBoundary, add_zero] using hStart.symm

/-- The physical work of the initial ledger row vanishes identically if
    its negative Bessel coordinate comes from an empty predecessor and a
    zero initial boundary. -/
theorem integrable_and_tendsto_rootInitialLedgerEnergyWork_of_empty_predecessor
    {μ : Measure ℝ} {s : ℝ} (hs : 0 ≤ s) {E : Type*} [AddCommGroup E]
    (D : ℕ → E →+ (ℝ → Packet)) (Q : ℕ → E →+ E) (B : ℕ → E →+ (E →+ (ℝ → Packet)))
    (v : ℕ → E) (startCoordinate initialBoundary start test : ℕ → ℝ → Packet)
    (hQ : ∀ n, Q n (v n) = 0) (hBoundary : ∀ n, initialBoundary n = 0)
    (hStart : ∀ n, maskedMomentumResidual (D n) (Q n) (B n) (v n) =
      startCoordinate n + initialBoundary n)
    (hPhysical : ∀ n, ∀ᵐ t ∂μ, negativeBesselSnapshot s hs (start n t) = startCoordinate n t) :
    let work (n : ℕ) (t : ℝ) := (⟪start n t, test n t⟫_ℂ).re
    (∀ n, Integrable (work n) μ) ∧ Tendsto (fun n => ∫ t, work n t ∂μ) atTop (𝓝 0) := by
  intro work
  have hZero (n : ℕ) : startCoordinate n = 0 :=
    maskedMomentumResidual_start_eq_zero_of_empty_predecessor (D n) (Q n) (B n) (v n)
      (hQ n) (hBoundary n) (hStart n)
  have hBesselZero : negativeBesselSnapshot s hs (0 : Packet) = 0 := by
    change lowerFourierSobolev 0 s hs ((Lp.fourierTransformₗᵢ V C³) 0) = 0
    rw [map_zero, map_zero]
  have hWork (n : ℕ) : work n =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hPhysical n] with t ht
    have hz : start n t = 0 := by
      apply negativeBesselSnapshot_injective s hs
      rw [ht, hZero n, Pi.zero_apply, hBesselZero]
    change (⟪start n t, test n t⟫_ℂ).re = 0
    rw [hz, inner_zero_left, Complex.zero_re]
  refine ⟨fun n => (integrable_zero ℝ ℝ μ).congr (hWork n).symm, ?_⟩
  have hInt (n : ℕ) : (∫ t, work n t ∂μ) = 0 := by
    rw [integral_congr_ae (hWork n), integral_zero]
  simpa only [hInt] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end NavierStokes
