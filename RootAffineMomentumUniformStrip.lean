import RootAffineMomentumStripLimit
import RootAffineStretchTestConvergence
import AffineFrameFrontier

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "Packet" => AffinePacketVectorL2
local notation "MatrixMap" => (Space →L[ℝ] Space)

set_option maxRecDepth 1200 in
set_option maxHeartbeats 2900000 in
/-- The signed affine momentum increment passes to the uniform strip
    limit with the weak derivatives of the same frames. The derivative
    coordinates may represent the given matrix paths almost everywhere. -/
theorem rootAffineMomentum_increment_of_uniformStrip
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
    (∀ n t, t ∈ J → u n t ∈ K) → (∀ t ∈ J, w t ∈ K) →
    (∀ n, ContinuousOn (fun t => (A n t).toContinuousLinearMap) J) →
    (∀ n, ContinuousOn (u n) J) →
    TendstoUniformlyOn
      (fun n t => ((A n t).toContinuousLinearMap, (A n t).symm.toContinuousLinearMap))
      (fun t => ((A₀ t).toContinuousLinearMap, (A₀ t).symm.toContinuousLinearMap)) atTop J →
    TendstoUniformlyOn u w atTop J →
    (∀ n, MemLp (residual n) (4 / 3) μ) →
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
  intro J μ A A₀ hK₁ hK₂ hA hu hLimFrame hLimVelocity hResidual hResidualLim
    d d₀ M hd hWeak hDerivative hDerivative₀ hBalance
  have hAi (n : ℕ) : ContinuousOn (fun t => (A n t).symm.toContinuousLinearMap) J :=
    continuousOn_affineFrame_inverse (e := A n) (hA n)
  have hA₀pair : ContinuousOn (fun t => ((A₀ t).toContinuousLinearMap, (A₀ t).symm.toContinuousLinearMap)) J :=
    hLimFrame.continuousOn ((Eventually.of_forall (fun n => (hA n).prodMk (hAi n))).frequently)
  have hw : ContinuousOn w J := hLimVelocity.continuousOn ((Eventually.of_forall hu).frequently)
  have hQc {G : ℝ → Space ≃L[ℝ] Space} {v : ℝ → Packet}
      (hG : ContinuousOn (fun t => (G t).toContinuousLinearMap) J)
      (hGi : ContinuousOn (fun t => (G t).symm.toContinuousLinearMap) J)
      (hv : ContinuousOn v J) :
      ContinuousOn (fun t => rootAffineMomentumPrincipal ν (G t) 0 (v t)) J := by
    refine continuousOn_iff_continuous_restrict.mpr ?_
    have hForward : Continuous (fun t : J => (G t).toContinuousLinearMap) :=
      continuousOn_iff_continuous_restrict.mp hG
    have hInverse : Continuous (fun t : J => (G t).symm.toContinuousLinearMap) :=
      continuousOn_iff_continuous_restrict.mp hGi
    have hPath : Continuous (fun t : J => v t) := continuousOn_iff_continuous_restrict.mp hv
    change Continuous (fun t : J => rootAffineMomentumPrincipal ν (G t) 0 (v t))
    exact continuous_rootAffineMomentumPrincipal_zeroFrameDerivative ν
      (fun t : J => G t) (fun t : J => v t) hForward hInverse hPath
  have hQ := tendstoUniformlyOn_rootAffineMomentumPrincipal_zeroFrameDerivative ν F hF hFi
    frame limitFrame u w hK hK₁ hK₂ hLimFrame hLimVelocity
  obtain ⟨hTest, hTest₀, hStrong⟩ := exists_memLp_rootAffineStretchRieszTest_tendsto_on_strip
    matrix z F hF hFi frame limitFrame u w (a := a) (b := b) hK hK₁ hK₂ hLimFrame hLimVelocity hAi hu
  have hBalance' : ∀ᶠ n in atTop, (⟪u n b - u n a, φ⟫_ℂ).re = ∫ t in a..b,
      (⟪rootAffineMomentumPrincipal ν (A n t) (matrix (d n t)) (u n t) + residual n t, z⟫_ℂ).re := by
    filter_upwards [hBalance, hDerivative] with n hn hCoord
    refine hn.trans ?_
    simp only [intervalIntegral.integral_of_le hab]
    apply integral_congr_ae
    filter_upwards [hCoord] with t ht
    rw [ht]
  have hLimit := rootAffineMomentum_increment_of_stripLimit hab φ z matrix A A₀ u residual w
    hLimVelocity (fun n => hQc (hA n) (hAi n) (hu n)) (hQc hA₀pair.fst hA₀pair.snd hw)
    hQ hResidual hResidualLim d d₀ M hd hWeak hTest hTest₀ hStrong hBalance'
  refine hLimit.trans ?_
  simp only [intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hDerivative₀] with t ht
  rw [ht]

#print axioms rootAffineMomentum_increment_of_uniformStrip

end NavierStokes
