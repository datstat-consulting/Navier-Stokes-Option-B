import RootLacunaryEnergyPairing

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

/-- Exact negative Bessel coordinates identify a physical ledger row with
    the zero extension of the force on its active window. The measured
    window estimate consequently gives the same limit on the full measure. -/
theorem integrable_and_tendsto_rootLedgerEnergyWork_of_exactWindow
    {μ : Measure ℝ} {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (q E : ℕ → ℝ) (hSmall : Tendsto (fun n => E n * (q n) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0))
    (window : ℕ → Set ℝ) (hWindow : ∀ n, MeasurableSet (window n))
    (actual force test : ℕ → ℝ → Packet)
    (hMatch : ∀ n, ∀ᵐ t ∂μ, negativeBesselSnapshot s hs (actual n t) =
      negativeBesselSnapshot s hs ((window n).indicator (force n) t)) :
    let work (f : ℕ → ℝ → Packet) (n : ℕ) (t : ℝ) := (⟪f n t, test n t⟫_ℂ).re
    (∀ n, Integrable (work force n) (μ.restrict (window n)) ∧
      |∫ t, work force n t ∂(μ.restrict (window n))| ≤ C * (E n * (q n) ^ (-(1 / 2) : ℝ))) →
    (∀ n, Integrable (work actual n) μ) ∧ Tendsto (fun n => ∫ t, work actual n t ∂μ) atTop (𝓝 0) := by
  intro work hForce
  have hEq (n : ℕ) : Integrable (work actual n) μ ∧
      (∫ t, work actual n t ∂μ) = ∫ t, work force n t ∂(μ.restrict (window n)) := by
    have hInd := integrable_and_integral_indicator_rootEnergyWork (hWindow n) (force n) (test n) (hForce n).1
    have hWork : work actual n =ᵐ[μ] fun t => (⟪(window n).indicator (force n) t, test n t⟫_ℂ).re :=
      (hMatch n).mono fun t ht => congrArg (fun f : Packet => (⟪f, test n t⟫_ℂ).re)
        (negativeBesselSnapshot_injective s hs ht)
    exact ⟨hInd.1.congr hWork.symm, (integral_congr_ae hWork).trans hInd.2⟩
  refine ⟨fun n => (hEq n).1, ?_⟩
  have hlim : Tendsto (fun n => C * (E n * (q n) ^ (-(1 / 2) : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hSmall.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs, (hEq n).2]
  exact (hForce n).2

end NavierStokes
