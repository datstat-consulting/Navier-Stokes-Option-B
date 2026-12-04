import CompactChartTimeChange
import PeriodicAffineLowCutoffMomentum
import PeriodicAffineChartContinuation

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The explicit right side of the cutoff one-form equation on the
    periodic low-frequency chart. -/
noncomputable def periodicAffineLowCutoffMomentumSource
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let P := affinePressure clock center B p
  let Vcut : Velocity := fun q => χ q.1 • W q
  let Q : Pressure := fun q => χ q.1 * P q
  let e := F z.2
  let a : ℝ := scale
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
  let A := fderiv ℝ U (center z.2)
  let L := spatialTranspose (a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)))
  let low := parabolicAffineRemainderDrift a e U (center z.2)
  let high := u (affineSpacetime clock center B z) - U (affineSpacetime clock center B z).1
  L (Vcut z) + ν • affineDiffusion e Vcut z - a⁻¹ ^ 2 • spatialPressureGradient Q z -
    spatialFDeriv Vcut z (χ z.1 • low z.1) -
    χ z.1 • spatialFDeriv W z (a⁻¹ • e.symm high) +
    affineLowFrequencyCutoffResidual e ν (a⁻¹ ^ 2) χ W P low z

set_option maxHeartbeats 6000000 in
/-- On a compact chart region, the exact pointwise equation integrates
    against a fixed spatial test. Continuity of the two tested functions
    is stated explicitly for subsequent verification from the chart data. -/
theorem SolvesOn.periodicAffineLowCutoffMomentum_weak_time_change
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (K : Set V) (hK : IsCompact K) (Φ : V → Space) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let Vcut : Velocity := fun z => χ z.1 • W z
    let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χ u p
    let f (z : V × ℝ) := dotVelocity (Φ z.1) (Vcut (chart z.1, z.2))
    let g (z : V × ℝ) := dotVelocity (Φ z.1) (R (chart z.1, z.2))
    ContinuousOn f (K ×ˢ Icc a b) → ContinuousOn g (K ×ˢ Icc a b) →
      (∫ x in K, f (x, b)) - (∫ x in K, f (x, a)) =
        ∫ t in a..b, ∫ x in K, g (x, t) := by
  intro clock B W Vcut R f g hf hg
  apply compactChart_integral_time_change hK hab f g hf hg
  intro y _ t ht
  have hpt := hu.parabolicOneForm_lowFrequency_cutoff_hasDerivWithinAt
    scale F center ht hclock (hchart t ht).1 (hchart t ht).2 χ hχ (chart y)
  change HasDerivWithinAt (fun s => Vcut (chart y, s)) (R (chart y, t)) (Icc a b) t at hpt
  change HasDerivWithinAt (fun s => dotVelocity (Φ y) (Vcut (chart y, s)))
    (dotVelocity (Φ y) (R (chart y, t))) (Icc a b) t
  simp only [dotVelocity]
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact ((hasDerivWithinAt_pi.mp hpt) i).const_mul (Φ y i)

end NavierStokes
