import RootAffinePrincipalConvergence
import RootAffineStretchWeakTest
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "MatrixMap" => (Space →L[ℝ] Space)
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private theorem tendsto_stripIntegral_of_uniformlyOn {a b : ℝ} (hab : a ≤ b)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, ContinuousOn (f n) (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hLim : TendstoUniformlyOn f g atTop (Icc a b)) :
    Tendsto (fun n => ∫ t in a..b, f n t) atTop (𝓝 (∫ t in a..b, g t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (b - a + 1)
  have hden : 0 < b - a + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLim δ hδ] with n hn
  rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hf n).intervalIntegrable_of_Icc hab)
    (hg.intervalIntegrable_of_Icc hab)]
  calc
    _ ≤ δ * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le hab] at hs
      rw [← dist_eq_norm, dist_comm]
      exact (hn s ⟨hs.1.le, hs.2⟩).le
    _ < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (mul_lt_mul_of_pos_left (lt_add_one (b - a)) hδ).trans_eq (div_mul_cancel₀ _ hden.ne')

set_option maxHeartbeats 2200000 in
/-- The affine weak momentum equation passes to a backward strip limit
    with strong snapshot convergence, weak frame derivative convergence,
    and vanishing signed residual in the order-minus-three coordinate. -/
theorem rootAffineMomentum_increment_of_stripLimit
    {a b ν : ℝ} (hab : a ≤ b) (φ z : Packet)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (matrix : E →L[ℝ] MatrixMap) (F : ℕ → ℝ → Space ≃L[ℝ] Space)
    (G : ℝ → Space ≃L[ℝ] Space) (u residual : ℕ → ℝ → Packet) (w : ℝ → Packet) :
    let J := Icc a b
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let Q (n : ℕ) (t : ℝ) := rootAffineMomentumPrincipal ν (F n t) 0 (u n t)
    let Q₀ (t : ℝ) := rootAffineMomentumPrincipal ν (G t) 0 (w t)
    let test (n : ℕ) (t : ℝ) := (InnerProductSpace.toDual ℝ E).symm
      ((rootAffineStretchWeakTest (F n t) (u n t) z).comp matrix)
    let test₀ (t : ℝ) := (InnerProductSpace.toDual ℝ E).symm
      ((rootAffineStretchWeakTest (G t) (w t) z).comp matrix)
    TendstoUniformlyOn u w atTop J →
    (∀ n, ContinuousOn (Q n) J) → ContinuousOn Q₀ J → TendstoUniformlyOn Q Q₀ atTop J →
    (∀ n, MemLp (residual n) (4 / 3) μ) →
    Tendsto (fun n => (eLpNorm (residual n) (4 / 3) μ).toReal) atTop (𝓝 0) →
    ∀ (d : ℕ → Lp E 2 μ) (d₀ : Lp E 2 μ) (M : ℝ),
      (∀ᶠ n in atTop, ‖d n‖ ≤ M) →
      (∀ P : Lp E 2 μ, Tendsto (fun n => ⟪P, d n⟫_ℝ) atTop (𝓝 ⟪P, d₀⟫_ℝ)) →
    ∀ (hTest : ∀ n, MemLp (test n) 2 μ) (hTest₀ : MemLp test₀ 2 μ),
      Tendsto (fun n => (hTest n).toLp (test n)) atTop (𝓝 (hTest₀.toLp test₀)) →
      (∀ᶠ n in atTop, (⟪u n b - u n a, φ⟫_ℂ).re = ∫ t in a..b,
        (⟪rootAffineMomentumPrincipal ν (F n t) (matrix (d n t)) (u n t) + residual n t, z⟫_ℂ).re) →
    (⟪w b - w a, φ⟫_ℂ).re = ∫ t in a..b,
      (⟪rootAffineMomentumPrincipal ν (G t) (matrix (d₀ t)) (w t), z⟫_ℂ).re := by
  intro J μ Q Q₀ test test₀ hW hQc hQ₀c hQ hR hRlim d d₀ M hd hWeak hTest hTest₀ hStrong hBalance
  let pair := (realSobolevResidualPairing (F := C³)).flip z
  let stretch (n : ℕ) (t : ℝ) :=
    pair (negativeBesselSnapshot 3 (by norm_num) (affineFramePacketStretch (F n t) (matrix (d n t)) (u n t)))
  let stretch₀ (t : ℝ) :=
    pair (negativeBesselSnapshot 3 (by norm_num) (affineFramePacketStretch (G t) (matrix (d₀ t)) (w t)))
  let q (n : ℕ) (t : ℝ) := pair (Q n t)
  let q₀ (t : ℝ) := pair (Q₀ t)
  let rem (n : ℕ) (t : ℝ) := pair (residual n t)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hp : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
    norm_num [ENNReal.toReal_div]
  have hTime := tendsto_integral_rootAffineStretch_of_weak_derivative matrix F G u (fun _ _ => z)
    w (fun _ => z) d d₀ hd hWeak hTest hTest₀ hStrong
  have hStretch : Tendsto (fun n => ∫ t, stretch n t ∂μ) atTop (𝓝 (∫ t, stretch₀ t ∂μ)) := hTime
  have hMain : Tendsto (fun n => ∫ t, q n t ∂μ) atTop (𝓝 (∫ t, q₀ t ∂μ)) := by
    have h := tendsto_stripIntegral_of_uniformlyOn hab
      (fun n => pair.continuous.comp_continuousOn (hQc n)) (pair.continuous.comp_continuousOn hQ₀c)
      (pair.uniformContinuous.comp_tendstoUniformlyOn hQ)
    simpa only [intervalIntegral.integral_of_le hab] using h
  have hRemain : Tendsto (fun n => ∫ t, rem n t ∂μ) atTop (𝓝 0) :=
    tendsto_integral_realSobolevResidualPairing_zero hR hRlim
      (fun _ => memLp_const z) (Eventually.of_forall fun _ => le_rfl)
  have hStretchInt (A : ℝ → Space ≃L[ℝ] Space) (v : ℝ → Packet) (D : Lp E 2 μ)
      (P : ℝ → E) (hP : MemLp P 2 μ)
      (hRead : ∀ t, P t = (InnerProductSpace.toDual ℝ E).symm
        ((rootAffineStretchWeakTest (A t) (v t) z).comp matrix)) :
      Integrable (fun t => pair (negativeBesselSnapshot 3 (by norm_num)
        (affineFramePacketStretch (A t) (matrix (D t)) (v t)))) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hP.toLp P) D).congr ?_
    filter_upwards [hP.coeFn_toLp] with t ht
    rw [ht, hRead t, InnerProductSpace.toDual_symm_apply]
    exact rootAffineStretchWeakTest_apply (A t) (v t) z (matrix (D t))
  have hs (n : ℕ) : Integrable (stretch n) μ :=
    hStretchInt (F n) (u n) (d n) (test n) (hTest n) (fun _ => rfl)
  have hs₀ : Integrable stretch₀ μ := hStretchInt G w d₀ test₀ hTest₀ (fun _ => rfl)
  have hq (n : ℕ) : Integrable (q n) μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    ((pair.continuous.comp_continuousOn (hQc n)).intervalIntegrable_of_Icc hab)
  have hq₀ : Integrable q₀ μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    ((pair.continuous.comp_continuousOn hQ₀c).intervalIntegrable_of_Icc hab)
  have hr (n : ℕ) : Integrable (rem n) μ := pair.integrable_comp ((hR n).integrable hp)
  have hSplit (n : ℕ) (t : ℝ) : pair (rootAffineMomentumPrincipal ν (F n t) (matrix (d n t)) (u n t) +
      residual n t) = (stretch n t + q n t) + rem n t := by
    rw [rootAffineMomentumPrincipal_eq_stretch_add, map_add, map_add]
  have hSplit₀ (t : ℝ) : pair (rootAffineMomentumPrincipal ν (G t) (matrix (d₀ t)) (w t)) =
      stretch₀ t + q₀ t := by
    rw [rootAffineMomentumPrincipal_eq_stretch_add, map_add]
  have hLhs : Tendsto (fun n => (⟪u n b - u n a, φ⟫_ℂ).re) atTop (𝓝 (⟪w b - w a, φ⟫_ℂ).re) :=
    (((realSobolevResidualPairing (F := C³)).flip φ).continuous.tendsto _).comp
      ((hW.tendsto_at ⟨hab, le_rfl⟩).sub (hW.tendsto_at ⟨le_rfl, hab⟩))
  have hRhs := (hStretch.add hMain).add hRemain
  have hApprox : (fun n => (∫ t, stretch n t ∂μ) + (∫ t, q n t ∂μ) + (∫ t, rem n t ∂μ))
      =ᶠ[atTop] fun n => (⟪u n b - u n a, φ⟫_ℂ).re := by
    filter_upwards [hBalance] with n hn
    rw [hn, intervalIntegral.integral_of_le hab]
    change _ = ∫ t, pair (rootAffineMomentumPrincipal ν (F n t) (matrix (d n t)) (u n t) + residual n t) ∂μ
    simp only [hSplit]
    symm
    exact (integral_add ((hs n).add (hq n)) (hr n)).trans
      (congrArg (fun r : ℝ => r + ∫ t, rem n t ∂μ) (integral_add (hs n) (hq n)))
  have hResult := tendsto_nhds_unique hLhs (hRhs.congr' hApprox)
  rw [intervalIntegral.integral_of_le hab]
  change _ = ∫ t, pair (rootAffineMomentumPrincipal ν (G t) (matrix (d₀ t)) (w t)) ∂μ
  simpa only [hSplit₀, integral_add hs₀ hq₀, add_zero] using hResult

#print axioms rootAffineMomentum_increment_of_stripLimit

end NavierStokes
