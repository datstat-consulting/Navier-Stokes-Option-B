import PeriodicRecordedAffineWeightedAnnularResidual
import PeriodicRecordedAffineWeightedAnnularComparable

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The data of one weighted annular slice in the normalized periodic
    chart. The velocity and weight paths are evaluated at the same time. -/
structure WeightedAnnularCutoffChart where
  viscosity : ℝ
  lowRadius : ℝ
  scale : ℝˣ
  origin : ℝ
  time : ℝ
  modes : Finset WaveVector
  weight : ℝ → WaveVector → ℝ
  weightRate : ℝ → WaveVector → ℝ
  frame : ℝ → Space ≃L[ℝ] Space
  center : ℝ → Space
  cutoff : V → ℝ
  velocity : Velocity

namespace WeightedAnnularCutoffChart

variable (d : WeightedAnnularCutoffChart)

noncomputable def clock : ℝ → ℝ := physicalTime d.scale d.origin

noncomputable def clockRate : ℝ := (d.scale : ℝ)⁻¹ ^ 2

noncomputable def parabolic : ℝ → Space ≃L[ℝ] Space :=
  parabolicFrame (fun _ => d.scale) d.frame

noncomputable def cutoffSpace : Space → ℝ := d.cutoff ∘ chart.symm

noncomputable def periodicSlice (t : ℝ) (x : Space) : Space :=
  d.velocity (x, d.clock t)

noncomputable def lowVelocity (t : ℝ) : Space → Space :=
  periodicLowFrequencyVelocity d.lowRadius (d.periodicSlice t)

noncomputable def frameRate (t : ℝ) : Space →L[ℝ] Space :=
  d.clockRate • (fderiv ℝ (d.lowVelocity t) (d.center t)).comp (d.frame t).toContinuousLinearMap

noncomputable def centerRate (t : ℝ) : Space := d.clockRate • d.lowVelocity t (d.center t)

noncomputable def parabolicRate (t : ℝ) : Space →L[ℝ] Space :=
  (d.scale : ℝ)⁻¹ • d.frameRate t

noncomputable def position (z : Spacetime) : Space := d.parabolic z.2 z.1 + d.center z.2

noncomputable def coefficients (t : ℝ) : WaveVector → ComplexVelocity :=
  velocityFourierCoeff (d.periodicSlice t)

noncomputable def weightedVelocity (t : ℝ) : Space → Space :=
  periodicTerminalWeightedSectionRead d.modes (d.weight t) (d.coefficients t)

noncomputable def oneForm (z : Spacetime) : Space :=
  spatialTranspose (d.parabolic z.2).toContinuousLinearMap (d.weightedVelocity z.2 (d.position z))

noncomputable def pressure (z : Spacetime) : ℝ :=
  periodicTerminalWeightedAnnularPressure d.modes (d.weight z.2) (d.coefficients z.2) (d.position z)

noncomputable def cutoffOneForm (z : Spacetime) : Space := d.cutoffSpace z.1 • d.oneForm z

noncomputable def cutoffPressure (z : Spacetime) : ℝ := d.cutoffSpace z.1 * d.pressure z

noncomputable def momentum : Velocity :=
  periodicTerminalWeightedAnnularCutoffMomentum d.viscosity d.clockRate
    d.modes d.weight d.weightRate d.clock d.parabolic d.center d.centerRate d.parabolicRate
    d.cutoffSpace d.velocity

noncomputable def linearMomentum (U z₂ : Packet) : Packet :=
  affineFramePacketStretch (d.frame d.time) (d.frameRate d.time) U +
    d.viscosity • affinePhysicalMetricDiffusion (affineEuclideanFrame (d.frame d.time)) z₂

noncomputable def slice (x : Space) : Space := d.cutoffOneForm (x, d.time)

noncomputable def raised : Space → Space := affineSharp (d.frame d.time) ∘ d.slice

noncomputable def stress (x : Space) : Space :=
  fderiv ℝ d.slice x (d.raised x) + spatialDivergence d.raised x • d.slice x

noncomputable def lowDrift : Space → Space :=
  parabolicAffineRemainderDrift d.scale (d.frame d.time) (d.lowVelocity d.time) (d.center d.time)

noncomputable def lowConvection : WaveVector → ComplexVelocity :=
  fullConvection (velocityFourierCoeff (d.lowVelocity d.time)) (d.coefficients d.time)

noncomputable def read (c : WaveVector → ComplexVelocity) (x : Space) : Space :=
  periodicTerminalWeightedSectionRead d.modes (d.weight d.time) c (d.position (x, d.time))

noncomputable def cutoffLift (x v : Space) : Space :=
  d.cutoffSpace x • spatialTranspose (d.parabolic d.time).toContinuousLinearMap v

noncomputable def lowTaylor (x : Space) : Space :=
  spatialFDeriv d.cutoffOneForm (x, d.time) (d.cutoffSpace x • d.lowDrift x)

noncomputable def lowProjectionError (x : Space) : Space :=
  d.cutoffLift x (d.clockRate •
    (fderiv ℝ (d.weightedVelocity d.time) (d.position (x, d.time))
      (d.lowVelocity d.time (d.position (x, d.time))) - d.read d.lowConvection x))

noncomputable def lowSource (x : Space) : Space :=
  -d.lowTaylor x + d.lowProjectionError x

noncomputable def shellSource (x : Space) : Space :=
  affineLowFrequencyCutoffResidual (d.frame d.time) d.viscosity d.clockRate d.cutoffSpace
    d.oneForm d.pressure d.lowDrift (x, d.time)

noncomputable def pressureSource (x : Space) : Space :=
  -(d.clockRate • spatialPressureGradient d.cutoffPressure (x, d.time))

noncomputable def highConvection (x : Space) : Space :=
  d.cutoffLift x (d.clockRate • d.read
    (fullConvection (d.coefficients d.time) (d.coefficients d.time) - d.lowConvection) x)

noncomputable def retainedCoefficients : WaveVector → ComplexVelocity :=
  velocityFourierCoeff (d.weightedVelocity d.time)

noncomputable def comparableConvection (x : Space) : Space :=
  d.cutoffLift x (d.clockRate • d.read (fullConvection d.retainedCoefficients d.retainedCoefficients) x)

noncomputable def exteriorSource (x : Space) : Space :=
  -(d.cutoffLift x (d.clockRate • d.read
    (fullConvection
      (d.coefficients d.time - velocityFourierCoeff (d.lowVelocity d.time) - d.retainedCoefficients)
      (d.coefficients d.time) +
      fullConvection d.retainedCoefficients (d.coefficients d.time - d.retainedCoefficients)) x))

noncomputable def comparableSource (x : Space) : Space :=
  d.stress x - d.comparableConvection x

noncomputable def rateSource (x : Space) : Space :=
  d.cutoffLift x (periodicTerminalWeightedSectionRead d.modes (d.weightRate d.time)
    (d.coefficients d.time) (d.position (x, d.time)))

theorem cutoffOneForm_eq_field :
    d.cutoffOneForm = periodicTerminalWeightedAnnularCutoffField d.modes d.weight d.clock
      d.parabolic d.center d.cutoffSpace d.velocity := rfl

theorem exists_linearMomentum_packet (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff)
    (U G : Packet)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (d.slice (chart y)))
    (hG : ∀ᵐ y ∂vol, G y = complexAffineVelocity (d.momentum (chart y, d.time))) :
    ∃ z₂ : Packet, RepresentsFourierSobolev 2 U z₂ ∧
      ∀ᵐ y ∂vol, (G - d.linearMomentum U z₂) y = complexAffineVelocity
        (d.pressureSource (chart y) - d.lowTaylor (chart y) + d.shellSource (chart y) -
          d.highConvection (chart y) + d.lowProjectionError (chart y) + d.rateSource (chart y)) := by
  have h := exists_periodicTerminalWeightedAnnularCutoff_packet_source_split
    d.viscosity d.lowRadius d.scale d.origin d.time d.modes d.weight d.weightRate
    d.frame d.center d.cutoff hχ hc d.velocity U G hU hG
  simpa only [linearMomentum, pressureSource, lowTaylor, shellSource, highConvection,
    lowProjectionError, rateSource, cutoffLift, read, lowConvection, lowDrift, cutoffPressure,
    cutoffOneForm, pressure, oneForm, weightedVelocity, coefficients, periodicSlice,
    position, cutoffSpace, frameRate, lowVelocity, clockRate, parabolic, clock] using h

theorem negative_high_eq (hT : d.clock d.time ∈ Ico 0 T)
    {u₀ : Space → Space} {p : Pressure} (hu : SolvesOn (before T) d.viscosity u₀ d.velocity p)
    (hO : ∀ k, -k ∈ d.modes ↔ k ∈ d.modes)
    (hg : ∀ k, d.weight d.time (-k) = d.weight d.time k) (x : Space) :
    -d.highConvection x = -d.comparableConvection x + d.exteriorSource x := by
  have h := hu.periodicTerminalWeightedAnnularHigh_eq_comparable_add_input_complement
    (M := d.lowRadius) (t := d.time) (origin := d.origin)
    d.scale d.modes hO (d.weight d.time) hg d.frame d.center hT (d.cutoffSpace) x
  simpa only [highConvection, comparableConvection, exteriorSource, cutoffLift, read,
    lowConvection, retainedCoefficients, lowVelocity, weightedVelocity, coefficients,
    periodicSlice, position, clockRate, parabolic, clock] using h

end WeightedAnnularCutoffChart

#print axioms WeightedAnnularCutoffChart.exists_linearMomentum_packet
#print axioms WeightedAnnularCutoffChart.negative_high_eq

end NavierStokes
