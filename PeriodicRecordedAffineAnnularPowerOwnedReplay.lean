import PeriodicRecordedAffineAnnularPowerReplay
import PeriodicAffinePhysicalWorkIntervalTimeChange

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace NavierStokes

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4900000 in
/-- On the owned prefix the upper-cutoff physical test is the contraction
    of the original test, keeps its first-input floor, and reads the exact
    signed power-cutoff work after the parabolic time change. -/
theorem SolvesOn.annularPowerInput_replay_owned_source_prefix
    {T ν origin left right q t M R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (O : Finset WaveVector)
    (hq : q ∈ Icc left right) (ht : t ∈ Icc left right) (hqt : q ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (θ : ℝ → Space → Space)
    (g g₀ : ℝ → PhysicalPeriodicSource) (hg : g = physicalAnnularOutputProjection O ∘ g₀) (k : ℝ) :
    let aScale := (scale : ℝ)
    let clock := physicalTime aScale origin
    let I := Icc left right
    let μ := ownershipTimeMeasure (clock q) (clock t)
    MapsTo clock I (Ico 0 T) →
    (∀ τ ∈ I, ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ)) →
    (∀ τ ∈ I, AffineHighDerivativeSourceBundle aScale (e τ) (center τ) (θ τ)
      {n | M < frequencyMagnitude n} (g₀ τ)) →
    let G (x : ℝ) := k • ((((aScale : ℝ) : ℂ) ^ 2) • g (normalizedTime aScale origin x))
    ∀ hG : MemLp G 2 μ,
    (∀ x ∈ Ioc (clock q) (clock t), ∀ i : PeriodicSourceIndex, frequencyMagnitude i.1.1 < M →
      physicalPeriodicSourceBasis.repr (G x) i = 0) →
    let P := physicalAnnularPowerInputProjection R
    let test (x : ℝ) := P (G x)
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let first (τ : ℝ) (n : WaveVector) := if M < frequencyMagnitude n then c τ n else 0
    let v (τ : ℝ) := affineHighOutputReceiver aScale (e τ) (center τ) (θ τ)
    let low (τ : ℝ) := -(periodicBandPairing O (v τ)
      (fullConvection (lowInputModes R (first τ)) (lowInputModes R (c τ)))).re
    (∃ hTest : MemLp test 2 μ, ‖hTest.toLp test‖ ≤ ‖hG.toLp G‖) ∧
    (∀ x ∈ Ioc (clock q) (clock t), ∀ i : PeriodicSourceIndex,
      (i ∉ annularCutoffInputPairs R ∨ frequencyMagnitude i.1.1 < M) →
      physicalPeriodicSourceBasis.repr (test x) i = 0) ∧
    (∫ x in Ioc (clock q) (clock t), (⟪test x, normalizedFourierSourceAt hu zero_lt_one 0 x⟫_ℂ).re) =
      k * ∫ τ in Ioc q t, low τ := by
  intro aScale clock I μ hTime hθ hBundle G hG hFloor P test c first v low
  have hTest : MemLp test 2 μ := hG.norm.mono'
    (P.continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_physicalAnnularPowerInputProjection_le R (G x))
  have hNorm : ‖hTest.toLp test‖ ≤ ‖hG.toLp G‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hTest.coeFn_toLp, hG.coeFn_toLp] with x hx hx'
    rw [hx, hx']
    exact norm_physicalAnnularPowerInputProjection_le R (G x)
  refine ⟨⟨hTest, hNorm⟩, ?_, ?_⟩
  · intro x hx i hi
    rw [show test x = physicalAnnularPowerInputProjection R (G x) from rfl,
      physicalPeriodicSourceBasis_repr_annularPowerInputProjection]
    by_cases hi' : i ∈ annularCutoffInputPairs R
    · rw [if_pos hi']
      exact hFloor x hx i (hi.resolve_left (not_not_intro hi'))
    · exact if_neg hi'
  let gRet (τ : ℝ) := P (g τ)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hSlice (τ : ℝ) (hτ : τ ∈ I) : low τ = (⟪gRet τ, F (clock τ)⟫_ℂ).re := by
    have h := hu.inner_annularPowerInput_affineHighSource_eq_retainedWork (R := R) (hTime hτ)
      ((hu.velocityFourierCoeff_zero_eq_initial hν (hTime hτ)).trans hmean)
      O (hθ τ hτ).1 (hθ τ hτ).2 (hBundle τ hτ)
    change ⟪physicalAnnularOutputProjection O (P (g₀ τ)), F (clock τ)⟫_ℂ =
      -periodicBandPairing O (v τ) (fullConvection (lowInputModes R (first τ)) (lowInputModes R (c τ))) at h
    rw [← physicalAnnularPowerInputProjection_commutes_output R O] at h
    simpa only [gRet, hg, Function.comp_apply, low, Complex.neg_re] using (congrArg Complex.re h).symm
  have hTimeReplay := integral_physicalTime_source_eq_work_on_interval scale hscale hq ht hqt low gRet F hSlice
  have hTestPair (x : ℝ) : (⟪test x, F x⟫_ℂ).re =
      k * (⟪(((aScale : ℝ) : ℂ) ^ 2) • gRet (normalizedTime aScale origin x), F x⟫_ℂ).re := by
    let a := normalizedTime aScale origin x
    let W : PhysicalPeriodicSource := ((((aScale : ℝ) : ℂ) ^ 2) • gRet a)
    have hEq : test x = (k : ℂ) • W := by
      change P ((k : ℂ) • ((((aScale : ℝ) : ℂ) ^ 2) • g a)) = _
      simp only [map_smul, W, gRet]
    change (⟪test x, F x⟫_ℂ).re = k * (⟪W, F x⟫_ℂ).re
    rw [hEq]
    simp only [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (∫ x in Ioc (clock q) (clock t), (⟪test x, F x⟫_ℂ).re) = _
  simp_rw [hTestPair]
  rw [integral_const_mul, hTimeReplay]

#print axioms SolvesOn.annularPowerInput_replay_owned_source_prefix

end NavierStokes
