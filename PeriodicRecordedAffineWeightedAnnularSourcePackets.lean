import PeriodicRecordedAffineWeightedAnnularSignedMomentum
import AffineCutoffSlicePackets

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "J₃" => affineMomentumSnapshot
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

namespace WeightedAnnularCutoffChart

variable (d : WeightedAnnularCutoffChart)

private theorem smooth_position_slice :
    ContDiff ℝ ∞ (fun x : Space => d.position (x, d.time)) := by
  change ContDiff ℝ ∞ (fun x : Space => d.parabolic d.time x + d.center d.time)
  exact (d.parabolic d.time).contDiff.add contDiff_const

private theorem smooth_velocity_slice : ContDiff ℝ ∞ (d.weightedVelocity d.time) :=
  smooth_periodicTerminalSectionRead d.modes _

private theorem continuous_lowDrift : Continuous d.lowDrift :=
  (contDiff_parabolicAffineRemainderDrift (d.scale : ℝ) (d.frame d.time)
    ((smooth_periodicLowFrequencyVelocity d.lowRadius (d.periodicSlice d.time)).of_le (by simp))
    (d.center d.time)).continuous

theorem exists_lowSource_packet (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff) :
    ∃ p : Packet, ∀ᵐ y ∂vol, p y = complexAffineVelocity (d.lowSource (chart y)) := by
  let A := spatialTranspose (d.parabolic d.time).toContinuousLinearMap
  let X (x : Space) := d.position (x, d.time)
  let v := d.weightedVelocity d.time
  let b := d.lowVelocity d.time
  let g := periodicTerminalWeightedSectionRead d.modes (d.weight d.time) d.lowConvection
  let corr (x : Space) := A (d.clockRate • (fderiv ℝ v (X x) (b (X x)) - g (X x)))
  have hX : Continuous X := d.smooth_position_slice.continuous
  have hcχ : HasCompactSupport d.cutoffSpace := hc.comp_homeomorph chart.symm.toHomeomorph
  have hχS : Continuous d.cutoffSpace := hχ.continuous.comp chart.symm.continuous
  have hD : Continuous (fun x => fderiv ℝ v (X x)) :=
    (d.smooth_velocity_slice.continuous_fderiv (by simp)).comp hX
  have hb : Continuous b := (smooth_periodicLowFrequencyVelocity d.lowRadius (d.periodicSlice d.time)).continuous
  have hg : Continuous g := (smooth_periodicTerminalSectionRead d.modes _).continuous
  have hCorr : Continuous corr :=
    A.continuous.comp (((hD.clm_apply (hb.comp hX)).sub (hg.comp hX)).const_smul d.clockRate)
  simpa only [lowSource, lowTaylor, lowProjectionError, cutoffLift, spatialFDeriv,
    slice, corr, A, X, v, b, g, read] using
      exists_affineCutoffTaylorTransport_slice_packet hχS hcχ
        ((d.smooth_slice hχ).of_le (by simp)) d.continuous_lowDrift hCorr

theorem exists_shellSource_packet (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff) :
    ∃ p : Packet, ∀ᵐ y ∂vol, p y = complexAffineVelocity (d.shellSource (chart y)) := by
  have hχS : ContDiff ℝ ∞ d.cutoffSpace := hχ.comp chart.symm.contDiff
  have hcχ : HasCompactSupport d.cutoffSpace := hc.comp_homeomorph chart.symm.toHomeomorph
  have hW : ContDiff ℝ ∞ (fun x => d.oneForm (x, d.time)) :=
    (spatialTranspose (d.parabolic d.time).toContinuousLinearMap).contDiff.comp
      (d.smooth_velocity_slice.comp d.smooth_position_slice)
  have hp : Continuous (periodicTerminalWeightedAnnularPressure d.modes (d.weight d.time)
      (d.coefficients d.time)) :=
    Complex.reCLM.continuous.comp (smooth_scalarPolynomial d.modes _).continuous
  have hP : Continuous (fun x => d.pressure (x, d.time)) :=
    hp.comp d.smooth_position_slice.continuous
  exact exists_affineLowFrequencyCutoffResidual_slice_packet (d.frame d.time) d.viscosity
    d.clockRate d.time hχS hcχ d.oneForm d.pressure d.lowDrift hW hP d.continuous_lowDrift

theorem exists_rateSource_packet (hχ : Continuous d.cutoff) (hc : HasCompactSupport d.cutoff) :
    ∃ p : Packet, ∀ᵐ y ∂vol, p y = complexAffineVelocity (d.rateSource (chart y)) := by
  have hcχ : HasCompactSupport d.cutoffSpace := hc.comp_homeomorph chart.symm.toHomeomorph
  have hχS : Continuous d.cutoffSpace := hχ.comp chart.symm.continuous
  refine exists_affineCutoffSlice_packet hcχ (f := d.rateSource) ?_ ?_
  · exact hχS.smul ((spatialTranspose (d.parabolic d.time).toContinuousLinearMap).continuous.comp
      ((smooth_periodicTerminalSectionRead d.modes _).continuous.comp d.smooth_position_slice.continuous))
  · intro x hx
    unfold rateSource cutoffLift
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

end WeightedAnnularCutoffChart

/-- The source packets of the localized momentum equation on one
    weighted annular chart. The high packet includes the comparable
    stress discrepancy and the two exterior input interactions. -/
structure WeightedAnnularCoreSourcePackets (d : WeightedAnnularCutoffChart) (U G : Packet) where
  z₂ : Packet
  low : Packet
  high : Packet
  shell : Packet
  rate : Packet
  pressure : Packet
  stress : Packet
  sobolev : RepresentsFourierSobolev 2 U z₂
  lowRep : ∀ᵐ y ∂vol, low y = complexAffineVelocity (d.lowSource (chart y))
  highRep : ∀ᵐ y ∂vol, high y =
    complexAffineVelocity (d.exteriorSource (chart y) + d.comparableSource (chart y))
  shellRep : ∀ᵐ y ∂vol, shell y = complexAffineVelocity (d.shellSource (chart y))
  rateRep : ∀ᵐ y ∂vol, rate y = complexAffineVelocity (d.rateSource (chart y))
  stressCoordinate : affineBesselConvectionL1 d.vectorFrame d.inverseMetric U U =
    affineBesselLerayCoordinate d.vectorFrame (J₃ stress)
  pressureCoordinate : ∀ D : C³ ≃L[ℂ] C³,
    affineBesselLerayCoordinate D (negativeBesselSnapshot 3 (by norm_num) pressure) = 0
  balance : G - d.linearMomentum U z₂ - pressure + stress = low + high + shell + rate

/-- Construct the separate source packets from the same weighted cutoff
    velocity and its represented momentum. -/
theorem SolvesOn.exists_weightedAnnularCoreSourcePackets
    {T : ℝ} {u₀ : Space → Space} {p₀ : Pressure}
    (d : WeightedAnnularCutoffChart) (hu : SolvesOn (before T) d.viscosity u₀ d.velocity p₀)
    (ht : d.clock d.time ∈ Ico 0 T) (hO : ∀ k, -k ∈ d.modes ↔ k ∈ d.modes)
    (hg : ∀ k, d.weight d.time (-k) = d.weight d.time k)
    (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff) (U G : Packet)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (d.slice (chart y)))
    (hG : ∀ᵐ y ∂vol, G y = complexAffineVelocity (d.momentum (chart y, d.time))) :
    Nonempty (WeightedAnnularCoreSourcePackets d U G) := by
  obtain ⟨z₂, pressure, stress, hz₂, hConv, hp, hr⟩ :=
    SolvesOn.exists_periodicTerminalWeightedAnnularCutoff_signedPacketSourceBalance
      d hu ht hO hg hχ hc U G hU hG
  obtain ⟨low, hl⟩ := d.exists_lowSource_packet hχ hc
  obtain ⟨shell, hs⟩ := d.exists_shellSource_packet hχ hc
  obtain ⟨rate, ha⟩ := d.exists_rateSource_packet hχ.continuous hc
  let r := G - d.linearMomentum U z₂ - pressure + stress
  let highSource (x : Space) := d.exteriorSource x + d.comparableSource x
  have hRep : ∀ᵐ y ∂vol, r y = complexAffineVelocity
      (d.lowSource (chart y) + d.shellSource (chart y) + highSource (chart y) + d.rateSource (chart y)) := by
    simpa only [r, highSource, add_assoc] using hr
  obtain ⟨high, hBalance, hh⟩ :=
    exists_affineResidualHigh_packet r low shell rate d.lowSource highSource d.shellSource d.rateSource
      hRep hl hs ha
  exact ⟨⟨z₂, low, high, shell, rate, pressure, stress, hz₂, hl, hh, hs, ha, hConv, hp, hBalance⟩⟩

/-- The physical source packets give the masked momentum input to the
    thirteen-term core equation, with the frequency cutoff rate kept in
    the input derivative. -/
theorem WeightedAnnularCoreSourcePackets.maskedMomentum
    {d : WeightedAnnularCutoffChart} {U G : Packet} (s : WeightedAnnularCoreSourcePackets d U G)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L : V ≃L[ℝ] V) (hdet : LinearMap.det L.toLinearEquiv.toLinearMap = 1) (m : ℕ) :
    let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) L hdet d.vectorFrame m
    Q (J₃ (G - d.linearMomentum U s.z₂ - s.rate) +
      affineBesselConvectionL1 d.vectorFrame d.inverseMetric U U) =
      Q (J₃ s.low + J₃ s.high + J₃ s.shell + J₃ s.pressure) :=
  affineMaskedMomentum_eq_of_cutoffSourceBalance d.vectorFrame d.inverseMetric ψ hψ L hdet m
    U (G - d.linearMomentum U s.z₂) s.pressure s.stress s.low s.high s.shell s.rate
    s.stressCoordinate
    (affinePressureSnapshotCLM_eq_zero d.vectorFrame s.pressure (s.pressureCoordinate d.vectorFrame))
    s.balance

#print axioms SolvesOn.exists_weightedAnnularCoreSourcePackets
#print axioms WeightedAnnularCoreSourcePackets.maskedMomentum

end NavierStokes
