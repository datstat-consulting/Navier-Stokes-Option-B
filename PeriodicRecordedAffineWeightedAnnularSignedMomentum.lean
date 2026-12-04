import PeriodicRecordedAffineWeightedAnnularChart
import AffineCompactPhysicalConvection
import AffineMaskedPhysicalMomentum

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "J₃" => affineMomentumSnapshot
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem physical_force_group_low (q t shell high correction rate : Space) :
    q - t + shell - high + correction + rate =
      q + (-t + correction) + shell - high + rate := by
  abel

private theorem physical_residual_eq (q low shell high rate ext comparable transport : Space)
    (hHigh : -high = -comparable + ext) :
    q + low + shell - high + rate - q + transport =
      low + shell + ext + (transport - comparable) + rate := by
  simp only [sub_eq_add_neg, hHigh]
  abel

private theorem ae_physical_packet_residual (du pressure stress : Packet)
    (q low shell high rate ext comparable transport : V → Space)
    (hDu : ∀ᵐ y ∂vol, du y =
      complexAffineVelocity (q y + low y + shell y - high y + rate y))
    (hPressure : ∀ᵐ y ∂vol, pressure y = complexAffineVelocity (q y))
    (hTransport : ∀ᵐ y ∂vol, stress y = complexAffineVelocity (transport y))
    (hHigh : ∀ y, -high y = -comparable y + ext y) :
    ∀ᵐ y ∂vol, (du - pressure + stress) y =
      complexAffineVelocity (low y + shell y + ext y + (transport y - comparable y) + rate y) := by
  filter_upwards [Lp.coeFn_add (du - pressure) stress, Lp.coeFn_sub du pressure,
    hDu, hPressure, hTransport] with y hAdd hSub hDy hPy hSy
  rw [hAdd, Pi.add_apply, hSub, Pi.sub_apply, hDy, hPy, hSy]
  change complexAffineVelocityCLM (q y + low y + shell y - high y + rate y) -
      complexAffineVelocityCLM (q y) + complexAffineVelocityCLM (transport y) =
    complexAffineVelocityCLM (low y + shell y + ext y + (transport y - comparable y) + rate y)
  rw [← map_sub, ← map_add]
  exact congrArg (fun z => complexAffineVelocityCLM z)
    (physical_residual_eq (q y) (low y) (shell y) (high y) (rate y) (ext y)
      (comparable y) (transport y) (hHigh y))

namespace WeightedAnnularCutoffChart

variable (d : WeightedAnnularCutoffChart)

noncomputable def vectorFrame : C³ ≃L[ℂ] C³ :=
  affineFrameInverseTranspose (d.frame d.time)

noncomputable def inverseMetric : C³ →L[ℂ] C³ :=
  d.vectorFrame.toContinuousLinearMap.adjoint.comp d.vectorFrame.toContinuousLinearMap

theorem smooth_slice (hχ : ContDiff ℝ ∞ d.cutoff) : ContDiff ℝ ∞ d.slice := by
  have hχS : ContDiff ℝ ∞ d.cutoffSpace := hχ.comp chart.symm.contDiff
  have hPos : ContDiff ℝ ∞ (fun x : Space => d.position (x, d.time)) := by
    change ContDiff ℝ ∞ (fun x : Space => d.parabolic d.time x + d.center d.time)
    exact (d.parabolic d.time).contDiff.add contDiff_const
  have hv : ContDiff ℝ ∞ (d.weightedVelocity d.time) := smooth_periodicTerminalSectionRead d.modes _
  have hW : ContDiff ℝ ∞ (fun x : Space => d.oneForm (x, d.time)) :=
    (spatialTranspose (d.parabolic d.time).toContinuousLinearMap).contDiff.comp (hv.comp hPos)
  exact hχS.smul hW

set_option maxHeartbeats 700000 in
theorem exists_pressure_packet (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff) :
    ∃ p : Packet, (∀ᵐ y ∂vol, p y = complexAffineVelocity (d.pressureSource (chart y))) ∧
      ∀ D : C³ ≃L[ℂ] C³,
        affineBesselLerayCoordinate D (negativeBesselSnapshot 3 (by norm_num) p) = 0 := by
  let q (x : Space) := d.cutoffPressure (x, d.time)
  have hPos : ContDiff ℝ ∞ (fun x : Space => d.position (x, d.time)) := by
    change ContDiff ℝ ∞ (fun x : Space => d.parabolic d.time x + d.center d.time)
    exact (d.parabolic d.time).contDiff.add contDiff_const
  have hPressure : ContDiff ℝ ∞ (periodicTerminalWeightedAnnularPressure d.modes
      (d.weight d.time) (d.coefficients d.time)) :=
    Complex.reCLM.contDiff.comp (smooth_scalarPolynomial d.modes _)
  have hq : ContDiff ℝ ∞ q := (hχ.comp chart.symm.contDiff).mul (hPressure.comp hPos)
  have hqc : HasCompactSupport q := by
    change HasCompactSupport (fun x : Space => d.cutoffSpace x * d.pressure (x, d.time))
    exact (hc.comp_homeomorph chart.symm.toHomeomorph).mul_right
  obtain ⟨p, hp, hpZero⟩ := exists_affineCompactPressureGradient_packet q hq hqc d.clockRate
  refine ⟨p, ?_, hpZero⟩
  change ∀ᵐ y ∂vol, p y = complexAffineVelocity (-(d.clockRate • spatialGradient q (chart y)))
  simpa only [neg_smul] using hp

set_option maxHeartbeats 900000 in
theorem exists_stress_packet (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff)
    (U : Packet) (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (d.slice (chart y))) :
    ∃ s : Packet, (∀ᵐ y ∂vol, s y = complexAffineVelocity (d.stress (chart y))) ∧
      affineBesselConvectionL1 d.vectorFrame d.inverseMetric U U =
        affineBesselLerayCoordinate d.vectorFrame (J₃ s) := by
  have hcχ : HasCompactSupport d.cutoffSpace := hc.comp_homeomorph chart.symm.toHomeomorph
  have hSliceC : HasCompactSupport d.slice := by
    change HasCompactSupport (fun x : Space => d.cutoffSpace x • d.oneForm (x, d.time))
    exact hcχ.smul_right
  obtain ⟨s, hs, hConv⟩ :=
    exists_affineCompactPhysicalConvection (d.frame d.time) d.slice (d.smooth_slice hχ) hSliceC U hU
  refine ⟨s, hs, ?_⟩
  dsimp only [affineBesselConvectionL1, vectorFrame, inverseMetric, affineMomentumSnapshot]
  with_reducible exact hConv

private theorem signedResidual_ae (du pressure stress : Packet)
    (hDu : ∀ᵐ y ∂vol, du y = complexAffineVelocity
      (d.pressureSource (chart y) - d.lowTaylor (chart y) + d.shellSource (chart y) -
        d.highConvection (chart y) + d.lowProjectionError (chart y) + d.rateSource (chart y)))
    (hP : ∀ᵐ y ∂vol, pressure y = complexAffineVelocity (d.pressureSource (chart y)))
    (hS : ∀ᵐ y ∂vol, stress y = complexAffineVelocity (d.stress (chart y)))
    (hHigh : ∀ x : Space, -d.highConvection x = -d.comparableConvection x + d.exteriorSource x) :
    ∀ᵐ y ∂vol, (du - pressure + stress) y = complexAffineVelocity
      (d.lowSource (chart y) + d.shellSource (chart y) + d.exteriorSource (chart y) +
        d.comparableSource (chart y) + d.rateSource (chart y)) := by
  have hD : ∀ᵐ y ∂vol, du y = complexAffineVelocity
      (d.pressureSource (chart y) + d.lowSource (chart y) + d.shellSource (chart y) -
        d.highConvection (chart y) + d.rateSource (chart y)) := by
    filter_upwards [hDu] with y hy
    exact hy.trans (congrArg complexAffineVelocity
      (physical_force_group_low (d.pressureSource (chart y)) (d.lowTaylor (chart y))
        (d.shellSource (chart y)) (d.highConvection (chart y))
        (d.lowProjectionError (chart y)) (d.rateSource (chart y))))
  exact ae_physical_packet_residual du pressure stress (d.pressureSource ∘ chart)
    (d.lowSource ∘ chart) (d.shellSource ∘ chart) (d.highConvection ∘ chart)
    (d.rateSource ∘ chart) (d.exteriorSource ∘ chart) (d.comparableConvection ∘ chart)
    (d.stress ∘ chart) hD hP hS (fun y => hHigh (chart y))

end WeightedAnnularCutoffChart

/-- The weighted cutoff derivative and physical stress give the signed
    source on the same spatial packet. Pure pressure is killed by the
    affine Leray projection. The comparable source is the cutoff stress
    minus the weighted self-interaction. -/
theorem SolvesOn.exists_periodicTerminalWeightedAnnularCutoff_signedPacketSourceBalance
    {T : ℝ} {u₀ : Space → Space} {p₀ : Pressure}
    (d : WeightedAnnularCutoffChart) (hu : SolvesOn (before T) d.viscosity u₀ d.velocity p₀)
    (ht : d.clock d.time ∈ Ico 0 T) (hO : ∀ k, -k ∈ d.modes ↔ k ∈ d.modes)
    (hg : ∀ k, d.weight d.time (-k) = d.weight d.time k)
    (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff) (U G : Packet)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (d.slice (chart y)))
    (hG : ∀ᵐ y ∂vol, G y = complexAffineVelocity (d.momentum (chart y, d.time))) :
    ∃ z₂ pressure stress : Packet, RepresentsFourierSobolev 2 U z₂ ∧
      affineBesselConvectionL1 d.vectorFrame d.inverseMetric U U =
        affineBesselLerayCoordinate d.vectorFrame (J₃ stress) ∧
      (∀ D : C³ ≃L[ℂ] C³,
        affineBesselLerayCoordinate D (negativeBesselSnapshot 3 (by norm_num) pressure) = 0) ∧
      ∀ᵐ y ∂vol, (G - d.linearMomentum U z₂ - pressure + stress) y = complexAffineVelocity
        (d.lowSource (chart y) + d.shellSource (chart y) + d.exteriorSource (chart y) +
          d.comparableSource (chart y) + d.rateSource (chart y)) := by
  obtain ⟨z₂, hz₂, hDu⟩ := d.exists_linearMomentum_packet hχ hc U G hU hG
  obtain ⟨pressure, hp, hpZero⟩ := d.exists_pressure_packet hχ hc
  obtain ⟨stress, hs, hConv⟩ := d.exists_stress_packet hχ hc U hU
  exact ⟨z₂, pressure, stress, hz₂, hConv, hpZero,
    d.signedResidual_ae (G - d.linearMomentum U z₂) pressure stress hDu hp hs
      (d.negative_high_eq ht hu hO hg)⟩

#print axioms SolvesOn.exists_periodicTerminalWeightedAnnularCutoff_signedPacketSourceBalance

end NavierStokes
