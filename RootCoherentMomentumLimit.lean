import RootAffineMomentumEventualStrip
import RootCoherentVelocityGaugeLimit
import RootSignedLedgerStripBudget

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Tensor" => SpatialGradientTensor
local notation "Packet" => AffinePacketVectorL2
local notation "MatrixMap" => (Space →L[ℝ] Space)

set_option maxHeartbeats 2000000 in
/-- A common velocity and gauge limit satisfies the unforced signed affine
    momentum balance on every finite backward interval. The residual norm
    and the exact balances are taken on the integer strips of the same sequence. -/
theorem rootAffineMomentum_increments_of_coherentGaugeLimit
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).toContinuousLinearMap)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) (limitFrame : ℝ → X) {length : ℕ → ℝ}
    (hLength : Tendsto length atTop atTop)
    (u residual : ℕ → ℝ → Packet) (w : ℝ → Packet)
    (dF : ℕ → ℝ → MatrixMap) (dG : ℝ → Tensor)
    {ν : ℝ} {K : Set Packet} (hK : IsCompact K) :
    let J (k : ℕ) := Icc (-(k : ℝ)) 0
    let μ (a b : ℝ) := (volume : Measure ℝ).restrict (Ioc a b)
    let A (n : ℕ) (t : ℝ) := F (frame n t)
    let A₀ (t : ℝ) := F (limitFrame t)
    let e := spatialGradientTensorEquiv
    (∀ k n : ℕ, (k : ℝ) ≤ length n → (∀ t ∈ J k, u n t ∈ K) ∧
      ContinuousOn (fun t => (A n t).toContinuousLinearMap) (J k) ∧ ContinuousOn (u n) (J k)) →
    (∀ k : ℕ, TendstoUniformlyOn (fun n t => ((A n t).toContinuousLinearMap, (A n t).symm.toContinuousLinearMap))
      (fun t => ((A₀ t).toContinuousLinearMap, (A₀ t).symm.toContinuousLinearMap)) atTop (J k)) →
    (∀ k : ℕ, TendstoUniformlyOn u w atTop (J k)) →
    (∀ k : ℕ, (∀ᶠ n in atTop, MemLp (residual n) (4 / 3) (μ (-(k : ℝ)) 0)) ∧
      Tendsto (fun n => (eLpNorm (residual n) (4 / 3) (μ (-(k : ℝ)) 0)).toReal) atTop (𝓝 0)) →
    (∀ a b : ℝ, b ≤ 0 → ∃ (d : ℕ → Lp Tensor 2 (μ a b)) (d₀ : Lp Tensor 2 (μ a b)) (C : ℝ),
      (∀ᶠ n in atTop, ‖d n‖ ≤ C) ∧
      (∀ test : Lp Tensor 2 (μ a b), Tendsto (fun n => ⟪test, d n⟫_ℝ) atTop (𝓝 ⟪test, d₀⟫_ℝ)) ∧
      (∀ᶠ n in atTop, ∀ᵐ t ∂μ a b, dF n t = e.symm (d n t)) ∧
      (∀ᵐ t ∂μ a b, e.symm (dG t) = e.symm (d₀ t))) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ a b, a ∈ J k → b ∈ J k → a ≤ b →
      ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev 3 (φ.toLp 2 vol) z →
        (⟪u n b - u n a, φ.toLp 2 vol⟫_ℂ).re = ∫ t in a..b,
          (⟪rootSignedAffineMomentumCoordinate ν (A n t) (dF n t) (u n t) (residual n t), z⟫_ℂ).re) →
    ∀ a b, a ≤ b → b ≤ 0 → ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev 3 (φ.toLp 2 vol) z →
      (⟪w b - w a, φ.toLp 2 vol⟫_ℂ).re = ∫ t in a..b,
        (⟪rootAffineMomentumPrincipal ν (A₀ t) (e.symm (dG t)) (w t), z⟫_ℂ).re := by
  intro J μ A A₀ e hValid hFrame hW hResidual hWeak hBalance a b hab hb φ z hφ
  obtain ⟨k, hk⟩ := exists_nat_ge (-a)
  have ha : -(k : ℝ) ≤ a := neg_le.mp hk
  have hSub : Icc a b ⊆ J k := Icc_subset_Icc ha hb
  have hμ : μ a b ≤ μ (-(k : ℝ)) 0 := Measure.restrict_mono_set _ (Ioc_subset_Ioc ha hb)
  have hkn := tendsto_atTop.mp hLength (k : ℝ)
  have hData : ∀ᶠ n in atTop,
      (∀ t ∈ Icc a b, u n t ∈ K) ∧ ContinuousOn (fun t => (A n t).toContinuousLinearMap) (Icc a b) ∧
        ContinuousOn (u n) (Icc a b) ∧ MemLp (residual n) (4 / 3) (μ a b) := by
    filter_upwards [hkn, (hResidual k).1] with n hn hMem
    obtain ⟨hIn, hA, hu⟩ := hValid k n hn
    exact ⟨fun t ht => hIn t (hSub ht), hA.mono hSub, hu.mono hSub, hMem.mono_measure hμ⟩
  have hWin : ∀ t ∈ Icc a b, w t ∈ K := by
    intro t ht
    apply hK.isClosed.mem_of_tendsto ((hW k).tendsto_at (hSub ht))
    exact hData.mono fun n hn => hn.1 t ht
  have hResidualLim : Tendsto (fun n => (eLpNorm (residual n) (4 / 3) (μ a b)).toReal) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ (hResidual k).2
    filter_upwards [(hResidual k).1] with n hn
    exact ENNReal.toReal_mono hn.eLpNorm_lt_top.ne (eLpNorm_mono_measure (residual n) hμ)
  obtain ⟨d, d₀, C, hCap, hD, hDapprox, hD₀⟩ := hWeak a b hb
  have hMom : ∀ᶠ n in atTop, (⟪u n b - u n a, φ.toLp 2 vol⟫_ℂ).re = ∫ t in a..b,
      (⟪rootAffineMomentumPrincipal ν (A n t) (dF n t) (u n t) + residual n t, z⟫_ℂ).re := by
    filter_upwards [hkn] with n hn
    exact hBalance k n hn a b (hSub ⟨le_rfl, hab⟩) (hSub ⟨hab, le_rfl⟩) hab φ z hφ
  exact rootAffineMomentum_increment_of_eventualUniformStrip (ν := ν) hab (φ.toLp 2 vol) z
    e.symm.toContinuousLinearMap F hF hFi frame limitFrame u residual w dF (fun t => e.symm (dG t)) hK
    hData hWin ((hFrame k).mono hSub) ((hW k).mono hSub) hResidualLim
    d d₀ C hCap hD hDapprox hD₀ hMom

#print axioms rootAffineMomentum_increments_of_coherentGaugeLimit

end NavierStokes
