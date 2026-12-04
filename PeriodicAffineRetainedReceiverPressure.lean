import PeriodicAffineFiniteRetainedSource
import PeriodicAffineHighReceiverPressure

open MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 6500000 in
/-- The selected pressure uses exactly the retained finite inputs of the
    canonical source measured on the owned interval. -/
theorem SolvesOn.exists_twoSidedInput_remainder_add_pressure_eq_analysisSum
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {M R scale : ℝ} (hM : 0 ≤ M) (e : Space ≃L[ℝ] Space) (center : Space)
    {θ : Space → Space} (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ)
    (S : Set WaveVector) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (hKE : affineRetainedInputModes M R ⊆ E)
    {g : PhysicalPeriodicSource} (hg : AffineHighDerivativeSourceBundle scale e center θ S g) :
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    (∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → n + m ∈ E) →
    let c := velocityFourierCoeff (fun x => u (x, t))
    let a (n : WaveVector) := if n ∈ N then c n else 0
    let b (m : WaveVector) := if m ∈ K then c m else 0
    let v := affineHighOutputReceiver scale e center θ
    let vP (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    let C : Fin 3 → WaveVector → ComplexVelocity := ![a, b, vP]
    let g₁ := g - cutoffL2 (measurableSet_physicalLargeInputSet R) g
    let g₂ := g₁ - cutoffL2 (measurableSet_physicalSmallInputSet M) g₁
    ∃ J : Finset ℕ,
      ⟪g₂, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ +
        (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
          affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
            (fun y => (spatialDivergence θ y : ℂ)) q) =
        -periodicDyadicConvectionAnalysisSum J
          (fun r => periodicSolenoidalSectionSignal E hE₀ (C r)) (fun _ _ _ _ => 1) := by
  classical
  intro K N hSum c a b v vP C g₁ g₂
  have hNE : N ⊆ E := (Finset.filter_subset _ _).trans hKE
  have hN (n : WaveVector) (hn : n ∈ N) : n ∈ S := (Finset.mem_filter.mp hn).2
  have hfinite := hg.twoSidedInput_remainder_eq_finite hM (R := R)
  change g₂ = _ at hfinite
  obtain ⟨J, hpressure⟩ := hu.exists_sum_inner_affineHighDerivativeKernel_add_pressure_eq_analysisSum
    ht scale e center hθ hcθ S E N K hE₀ hNE hKE hN hSum
  refine ⟨J, ?_⟩
  rw [hfinite, sum_inner, Fintype.sum_prod_type]
  exact hpressure

#print axioms SolvesOn.exists_twoSidedInput_remainder_add_pressure_eq_analysisSum

end NavierStokes
