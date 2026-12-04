import RootAffineMomentumUniformStrip

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "Packet" => AffinePacketVectorL2
local notation "MatrixMap" => (Space →L[ℝ] Space)

set_option maxHeartbeats 1400000 in
/-- A finite interval need only lie inside the valid backward strips of
    sufficiently late approximants. The signed momentum uses those same
    approximants, including their physical affine derivatives. -/
theorem rootAffineMomentum_increment_of_eventualUniformStrip
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {a b ν : ℝ} (hab : a ≤ b) (φ z : Packet)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (matrix : E →L[ℝ] MatrixMap)
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).toContinuousLinearMap)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) (limitFrame : ℝ → X) (u residual : ℕ → ℝ → Packet) (w : ℝ → Packet)
    (dF : ℕ → ℝ → MatrixMap) (dF₀ : ℝ → MatrixMap) {K : Set Packet} (hK : IsCompact K) :
    let J := Icc a b
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let A (n : ℕ) (t : ℝ) := F (frame n t)
    let A₀ (t : ℝ) := F (limitFrame t)
    (∀ᶠ n in atTop, (∀ t ∈ J, u n t ∈ K) ∧
      ContinuousOn (fun t => (A n t).toContinuousLinearMap) J ∧ ContinuousOn (u n) J ∧
      MemLp (residual n) (4 / 3) μ) →
    (∀ t ∈ J, w t ∈ K) →
    TendstoUniformlyOn
      (fun n t => ((A n t).toContinuousLinearMap, (A n t).symm.toContinuousLinearMap))
      (fun t => ((A₀ t).toContinuousLinearMap, (A₀ t).symm.toContinuousLinearMap)) atTop J →
    TendstoUniformlyOn u w atTop J →
    Tendsto (fun n => (eLpNorm (residual n) (4 / 3) μ).toReal) atTop (𝓝 0) →
    ∀ (d : ℕ → Lp E 2 μ) (d₀ : Lp E 2 μ) (M : ℝ),
      (∀ᶠ n in atTop, ‖d n‖ ≤ M) →
      (∀ P : Lp E 2 μ, Tendsto (fun n => ⟪P, d n⟫_ℝ) atTop (𝓝 ⟪P, d₀⟫_ℝ)) →
      (∀ᶠ n in atTop, ∀ᵐ t ∂μ, dF n t = matrix (d n t)) →
      (∀ᵐ t ∂μ, dF₀ t = matrix (d₀ t)) →
      (∀ᶠ n in atTop, (⟪u n b - u n a, φ⟫_ℂ).re = ∫ t in a..b,
        (⟪rootAffineMomentumPrincipal ν (A n t) (dF n t) (u n t) + residual n t, z⟫_ℂ).re) →
      (⟪w b - w a, φ⟫_ℂ).re = ∫ t in a..b,
        (⟪rootAffineMomentumPrincipal ν (A₀ t) (dF₀ t) (w t), z⟫_ℂ).re := by
  intro J μ A A₀ hValid hw hFrame hVelocity hResidual d d₀ M hCap hWeak hD hD₀ hBalance
  obtain ⟨N, hN⟩ := eventually_atTop.mp hValid
  let shift (n : ℕ) := n + N
  have hShift : Tendsto shift atTop atTop := tendsto_add_atTop_nat N
  have hAt (n : ℕ) := hN (shift n) (Nat.le_add_left N n)
  have hFrameShift : TendstoUniformlyOn
      (fun n t => ((A (shift n) t).toContinuousLinearMap, (A (shift n) t).symm.toContinuousLinearMap))
      (fun t => ((A₀ t).toContinuousLinearMap, (A₀ t).symm.toContinuousLinearMap)) atTop J := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hShift.eventually (Metric.tendstoUniformlyOn_iff.mp hFrame ε hε)
  have hVelocityShift : TendstoUniformlyOn (u ∘ shift) w atTop J := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hShift.eventually (Metric.tendstoUniformlyOn_iff.mp hVelocity ε hε)
  exact rootAffineMomentum_increment_of_uniformStrip (ν := ν) hab φ z matrix F hF hFi
    (frame ∘ shift) limitFrame (u ∘ shift) (residual ∘ shift) w (dF ∘ shift) dF₀ hK
    (fun n => (hAt n).1) hw (fun n => (hAt n).2.1) (fun n => (hAt n).2.2.1)
    hFrameShift hVelocityShift (fun n => (hAt n).2.2.2) (hResidual.comp hShift)
    (d ∘ shift) d₀ M (hShift.eventually hCap) (fun P => (hWeak P).comp hShift)
    (hShift.eventually hD) hD₀ (hShift.eventually hBalance)

#print axioms rootAffineMomentum_increment_of_eventualUniformStrip

end NavierStokes
