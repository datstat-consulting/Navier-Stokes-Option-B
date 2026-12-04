import PeriodicRecordedVelocityAdjoint
import PeriodicAffineCutoffResetEvacuation
import AffineDualMetricUniformDecay
import AffineEuclideanLerayOrthogonal
import HilbertAmplitudeCrossing

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 6500000 in
/-- The recorded cutoff pairing inherits a uniform envelope from the
    projection of its forward state onto any subspace containing the
    actual adjoint packet. Both endpoint pairings use the original state. -/
theorem exists_affineAdjoint_lastLower_of_projectedCap_of_endpoints
    {E κ lower upper cap : ℝ} (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    (hE : 0 ≤ E) (hκ : 0 < κ) (hlower : 0 < lower) (hupper : lower < upper) (hcap : 0 ≤ cap) :
    ∃ S > (0 : ℝ), ∀ {a b : ℝ}, a ≤ b →
      ∀ (F : ℝ → Space ≃L[ℝ] Space) (U z : ℝ → Packet) (φ : Packet),
        let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        let value (t : ℝ) := ⟪U t, L (z t)⟫_ℝ
        (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
          ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ ψ : Packet, ‖ψ‖ ≤ 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2 →
          |⟪U a, ψ⟫_ℝ| < lower / 2) →
        ContinuousOn U (Icc a b) → ContinuousOn z (Icc a b) →
        (∀ t ∈ Icc a b, L (z t) ∈ W) →
        (∀ t ∈ Icc a b, ‖W.starProjection (U t)‖ ≤ cap) → ‖φ‖ ≤ 1 → L φ = φ → z b = φ →
        (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
          Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        upper ≤ |⟪U b, φ⟫_ℝ| →
        |value a| < lower / 2 ∧ upper ≤ |value b| ∧
          (∀ t ∈ Icc a b, |value t| ≤
            (cap * (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2)) *
              Real.exp (-κ * (b - t))) ∧
          (∫ t in a..b, ‖L (z t)‖ ^ 2) ≤
            (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2) ^ 2 / (2 * κ) ∧
          ∃ t ∈ Ioo a b, |value t| = lower ∧
            (∀ s ∈ Ioc t b, lower < |value s|) ∧ b - t < S := by
  let amp := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
  have hamp : 0 < amp := by dsimp only [amp]; positivity
  let envelope (t : ℝ) := (cap * amp) * Real.exp (-κ * t)
  have htime : Tendsto (fun t : ℝ => κ * t) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [eventually_ge_atTop (x / κ)] with t ht
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp ht
  have hdecay : Tendsto envelope atTop (𝓝 0) := by
    simpa only [envelope, Function.comp_apply, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp htime).const_mul (cap * amp)
  obtain ⟨S, hS, hcross⟩ := exists_uniform_lastLowerCrossing_of_decay hlower hupper envelope hdecay
  refine ⟨S, hS, ?_⟩
  intro a b hab F U z φ L value hF hReset hUc hzc hband hsize hφ hL hterm hmetric hTerminal
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨_, hnorm⟩ := affineDualMetric_decay_norm_uniform hE F z φ hφ hb hF hmetric
  have hLnorm (t : ℝ) (ht : t ∈ Icc a b) : ‖L (z t)‖ ≤ amp * Real.exp (-κ * (b - t)) := by
    have hproj := L.le_opNorm (z t)
    exact (hproj.trans (mul_le_of_le_one_left (norm_nonneg _) norm_affineEuclideanLeray_le_one)).trans (hnorm t ht)
  have hLreset : ‖L (z a)‖ ≤ amp := by
    have hexp : Real.exp (-κ * (b - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (sub_nonneg.mpr hab))
    exact (hLnorm a ha).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hamp.le)
  have hsmall : |value a| < lower / 2 := hReset (L (z a)) hLreset
  have hvalue : upper ≤ |value b| := by
    change upper ≤ |⟪U b, L (z b)⟫_ℝ|
    rw [hterm, hL]
    exact hTerminal
  have hcontinuous : ContinuousOn value (Icc a b) :=
    hUc.inner (L.continuous.comp_continuousOn hzc)
  have hPair (t : ℝ) (ht : t ∈ Icc a b) : value t = ⟪W.starProjection (U t), L (z t)⟫_ℝ := by
    have hzero := Submodule.inner_right_of_mem_orthogonal (hband t ht)
      (Submodule.sub_starProjection_mem_orthogonal (U t))
    change ⟪L (z t), U t - W.starProjection (U t)⟫_ℝ = 0 at hzero
    rw [inner_sub_right] at hzero
    calc
      value t = ⟪L (z t), U t⟫_ℝ := real_inner_comm _ _
      _ = ⟪L (z t), W.starProjection (U t)⟫_ℝ := sub_eq_zero.mp hzero
      _ = _ := real_inner_comm _ _
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : |value t| ≤ envelope (b - t) := calc
    _ = |⟪W.starProjection (U t), L (z t)⟫_ℝ| := congrArg abs (hPair t ht)
    _ ≤ ‖W.starProjection (U t)‖ * ‖L (z t)‖ := abs_real_inner_le_norm _ _
    _ ≤ cap * (amp * Real.exp (-κ * (b - t))) :=
      mul_le_mul (hsize t ht) (hLnorm t ht) (norm_nonneg _) hcap
    _ = _ := by dsimp only [envelope]; ring
  have htestEnergy : (∫ t in a..b, ‖L (z t)‖ ^ 2) ≤ amp ^ 2 / (2 * κ) := by
    have hnormL := (L.continuous.comp_continuousOn hzc).norm
    have htest (t : ℝ) (ht : t ∈ Icc a b) :
        ‖(‖L (z t)‖ : ℝ)‖ ≤ Real.exp (-κ * (b - t)) * ‖amp‖ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_pos hamp, mul_comm] using hLnorm t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_pos hamp] using
      (integral_sq_norm_annular_adjoint_le (φ := amp) hab hκ hnormL htest)
  exact ⟨hsmall, hvalue, hbound, htestEnergy,
    hcross hab value hcontinuous (hsmall.trans (half_lt_self hlower)) hvalue hbound⟩

#print axioms exists_affineAdjoint_lastLower_of_projectedCap_of_endpoints

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 6500000 in
/-- The recorded cutoff pairing inherits a uniform envelope from the
    projection of its forward state onto any subspace containing the
    actual adjoint packet. Both endpoint pairings use the original state. -/
theorem SolvesOn.exists_affineAdjoint_lastLower_of_projectedCap_of_terminal
    {T ν reset E κ lower upper cap : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    (hu : SolvesOn (before T) ν u₀ u p) (hr : reset ∈ Ico 0 T)
    (hE : 0 ≤ E) (hκ : 0 < κ) (hlower : 0 < lower) (hupper : lower < upper) (hcap : 0 ≤ cap)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ Λ ≥ (1 : ℝ), ∃ S > (0 : ℝ),
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ {origin a b : ℝ}, a ≤ b →
      physicalTime scale origin a = reset →
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (U z : ℝ → Packet) (φ : Packet),
        let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        let value (t : ℝ) := ⟪U t, L (z t)⟫_ℝ
        (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
          ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ᵐ y ∂(volume : Measure V), U a y = complexAffineVelocity
          (χ y • affineOneForm (physicalTime scale origin) center
            (parabolicFrame (fun _ => scale) F) u (chart y, a))) →
        ContinuousOn U (Icc a b) → ContinuousOn z (Icc a b) →
        (∀ t ∈ Icc a b, L (z t) ∈ W) →
        (∀ t ∈ Icc a b, ‖W.starProjection (U t)‖ ≤ cap) → ‖φ‖ ≤ 1 → L φ = φ → z b = φ →
        (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
          Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        upper ≤ |⟪U b, φ⟫_ℝ| →
        |value a| < lower / 2 ∧ upper ≤ |value b| ∧
          (∀ t ∈ Icc a b, |value t| ≤
            (cap * (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2)) *
              Real.exp (-κ * (b - t))) ∧
          (∫ t in a..b, ‖L (z t)‖ ^ 2) ≤
            (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2) ^ 2 / (2 * κ) ∧
          ∃ t ∈ Ioo a b, |value t| = lower ∧
            (∀ s ∈ Ioc t b, lower < |value s|) ∧ b - t < S := by
  let amp := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
  have hamp : 0 ≤ amp := by dsimp only [amp]; positivity
  obtain ⟨Λ, hΛ, hreset⟩ := hu.exists_periodicAffine_cutoff_reset_below_frontier hr hE
    hamp (half_pos hlower) χ hχ hc
  obtain ⟨S, hS, hCross⟩ := exists_affineAdjoint_lastLower_of_projectedCap_of_endpoints W hE hκ hlower hupper hcap
  refine ⟨Λ, hΛ, S, hS, ?_⟩
  intro scale hscale origin a b hab hresetTime center F U z φ L value hF hUa hUc hzc hband hsize hφ hL hterm hmetric hTerminal
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  exact hCross hab F U z φ hF (hreset scale hscale (physicalTime scale origin) center F a
    hresetTime (hF a ha).1 (U a) hUa) hUc hzc hband hsize hφ hL hterm hmetric hTerminal

#print axioms SolvesOn.exists_affineAdjoint_lastLower_of_projectedCap_of_terminal

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 6500000 in
/-- The recorded cutoff pairing inherits a uniform envelope from the
    projection of its forward state onto any subspace containing the
    actual adjoint packet. Both endpoint pairings use the original state. -/
theorem SolvesOn.exists_recordedVelocity_affineAdjoint_lastLower_of_projectedCap
    {T ν reset E κ lower upper cap : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    (hu : SolvesOn (before T) ν u₀ u p) (hr : reset ∈ Ico 0 T)
    (hE : 0 ≤ E) (hκ : 0 < κ) (hlower : 0 < lower) (hupper : lower < upper) (hcap : 0 ≤ cap)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ Λ ≥ (1 : ℝ), ∃ S > (0 : ℝ),
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ {origin a b cutoff frontier : ℝ} {P : Finset OwnershipInputPacketIndex}, a ≤ b →
      physicalTime scale origin a = reset →
      HeatInputVelocityParent u reset (physicalTime scale origin b) cutoff frontier P →
      let D := ownershipInputClusterModes P
      ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
        (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
        (∀ t ∈ Ico reset (physicalTime scale origin b),
          ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))‖ <
          (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, physicalTime scale origin b)))).re) ∧
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (U z : ℝ → Packet) (φ : Packet)
        (error : ℝ),
        let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        let value (t : ℝ) := ⟪U t, L (z t)⟫_ℝ
        (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
          ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ᵐ y ∂(volume : Measure V), U a y = complexAffineVelocity
          (χ y • affineOneForm (physicalTime scale origin) center
            (parabolicFrame (fun _ => scale) F) u (chart y, a))) →
        ContinuousOn U (Icc a b) → ContinuousOn z (Icc a b) →
        (∀ t ∈ Icc a b, L (z t) ∈ W) →
        (∀ t ∈ Icc a b, ‖W.starProjection (U t)‖ ≤ cap) → ‖φ‖ ≤ 1 → L φ = φ → z b = φ →
        (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
          Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        |⟪U b, φ⟫_ℝ - Real.sqrt (scale : ℝ) *
          (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, physicalTime scale origin b)))).re| ≤ error →
        upper + error ≤ Real.sqrt (scale : ℝ) * (Real.sqrt frontier / (4 * cutoff)) →
        |value a| < lower / 2 ∧ upper ≤ |value b| ∧
          (∀ t ∈ Icc a b, |value t| ≤
            (cap * (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2)) *
              Real.exp (-κ * (b - t))) ∧
          (∫ t in a..b, ‖L (z t)‖ ^ 2) ≤
            (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2) ^ 2 / (2 * κ) ∧
          ∃ t ∈ Ioo a b, |value t| = lower ∧
            (∀ s ∈ Ioc t b, lower < |value s|) ∧ b - t < S := by
  obtain ⟨Λ, hΛ, S, hS, hCross⟩ := hu.exists_affineAdjoint_lastLower_of_projectedCap_of_terminal W
    hr hE hκ hlower hupper hcap χ hχ hc
  refine ⟨Λ, hΛ, S, hS, ?_⟩
  intro scale hscale origin a b cutoff frontier P hab hresetTime hparent D
  obtain ⟨_, _, v, hv, hsol, hunit, hterminal, hfirst⟩ := hparent
  refine ⟨v, hv, hsol, hunit, hfirst, ?_⟩
  intro center F U z φ error L value hF hUa hUc hzc hband hsize hφ hL hterm hmetric hcompare hthreshold
  have hUpper : upper ≤ |⟪U b, φ⟫_ℝ| := by
    have hterm' := mul_le_mul_of_nonneg_left hterminal (Real.sqrt_nonneg (scale : ℝ))
    have hdiff := (abs_le.mp hcompare).1
    have hp : upper ≤ ⟪U b, φ⟫_ℝ := by linarith only [hthreshold, hterm', hdiff]
    exact hp.trans (le_abs_self _)
  exact hCross scale hscale hab hresetTime center F U z φ hF hUa hUc hzc hband hsize hφ hL hterm hmetric hUpper

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 6500000 in
/-- A recorded velocity test gives the genuine affine adjoint's small
    cutoff pairing at the regular reset. A terminal comparison with that
    same velocity test supplies the upper hit, and a uniform cutoff-state
    cap gives the last lower hit on a uniformly bounded normalized window. -/
theorem SolvesOn.exists_recordedVelocity_affineAdjoint_lastLower
    {T ν reset E κ lower upper cap : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : reset ∈ Ico 0 T)
    (hE : 0 ≤ E) (hκ : 0 < κ) (hlower : 0 < lower) (hupper : lower < upper) (hcap : 0 ≤ cap)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ Λ ≥ (1 : ℝ), ∃ S > (0 : ℝ),
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ {origin a b cutoff frontier : ℝ} {P : Finset OwnershipInputPacketIndex}, a ≤ b →
      physicalTime scale origin a = reset →
      HeatInputVelocityParent u reset (physicalTime scale origin b) cutoff frontier P →
      let D := ownershipInputClusterModes P
      ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
        (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
        (∀ t ∈ Ico reset (physicalTime scale origin b),
          ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))‖ <
          (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, physicalTime scale origin b)))).re) ∧
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (U z : ℝ → Packet) (φ : Packet)
        (error : ℝ),
        let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        let value (t : ℝ) := ⟪U t, L (z t)⟫_ℝ
        (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
          ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ᵐ y ∂(volume : Measure V), U a y = complexAffineVelocity
          (χ y • affineOneForm (physicalTime scale origin) center
            (parabolicFrame (fun _ => scale) F) u (chart y, a))) →
        ContinuousOn U (Icc a b) → ContinuousOn z (Icc a b) →
        (∀ t ∈ Icc a b, ‖U t‖ ≤ cap) → ‖φ‖ ≤ 1 → L φ = φ → z b = φ →
        (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
          Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        |⟪U b, φ⟫_ℝ - Real.sqrt (scale : ℝ) *
          (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, physicalTime scale origin b)))).re| ≤ error →
        upper + error ≤ Real.sqrt (scale : ℝ) * (Real.sqrt frontier / (4 * cutoff)) →
        |value a| < lower / 2 ∧ upper ≤ |value b| ∧
          (∀ t ∈ Icc a b, |value t| ≤
            (cap * (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2)) *
              Real.exp (-κ * (b - t))) ∧
          (∫ t in a..b, ‖L (z t)‖ ^ 2) ≤
            (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2) ^ 2 / (2 * κ) ∧
          ∃ t ∈ Ioo a b, |value t| = lower ∧
            (∀ s ∈ Ioc t b, lower < |value s|) ∧ b - t < S := by
  let W : Submodule ℝ Packet := ⊤
  letI : CompleteSpace W := (show IsClosed (W : Set Packet) from isClosed_univ).completeSpace_coe
  obtain ⟨Λ, hΛ, S, hS, hstage⟩ :=
    hu.exists_recordedVelocity_affineAdjoint_lastLower_of_projectedCap W hr hE hκ hlower hupper hcap χ hχ hc
  refine ⟨Λ, hΛ, S, hS, ?_⟩
  intro scale hscale origin a b cutoff frontier P hab hreset hparent D
  obtain ⟨v, hv, hsol, hunit, hfirst, hpair⟩ := hstage scale hscale hab hreset hparent
  refine ⟨v, hv, hsol, hunit, hfirst, ?_⟩
  intro center F U z φ error L value hF hUa hUc hzc hsize hφ hL hterm hmetric hcompare hthreshold
  have hband (t : ℝ) (_ht : t ∈ Icc a b) : L (z t) ∈ W := Submodule.mem_top
  have hsize' (t : ℝ) (ht : t ∈ Icc a b) : ‖W.starProjection (U t)‖ ≤ cap := by
    rw [(Submodule.starProjection_eq_self_iff).2 (show U t ∈ W from Submodule.mem_top)]
    exact hsize t ht
  exact hpair center F U z φ error hF hUa hUc hzc hband hsize' hφ hL hterm hmetric hcompare hthreshold

#print axioms SolvesOn.exists_recordedVelocity_affineAdjoint_lastLower_of_projectedCap
#print axioms SolvesOn.exists_recordedVelocity_affineAdjoint_lastLower

end NavierStokes

