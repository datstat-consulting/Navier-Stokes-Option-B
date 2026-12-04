import PeriodicAffinePressureIntegrable
import PeriodicAffineCutoffNonPressureSource
import PeriodicAffineCutoffWholeChart
import CompactChartIntegrable

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

private theorem dotVelocity_add_right (v w z : Space) :
    dotVelocity v (w + z) = dotVelocity v w + dotVelocity v z := by
  simp [dotVelocity, mul_add, Finset.sum_add_distrib]

private theorem dotVelocity_smul_right (c : ℝ) (v w : Space) :
    dotVelocity v (c • w) = c * dotVelocity v w := by
  simp [dotVelocity, Finset.mul_sum, mul_left_comm]

set_option maxHeartbeats 8000000 in
/-- The integrated cutoff momentum equation after a test whose pressure
    pairing is integrable and vanishes. The pressure cutoff shell remains
    in the non-pressure source. -/
theorem SolvesOn.periodicAffineLowCutoffMomentum_pressureFree_movingTest
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Φ Φ' : V × ℝ → Space)
    (hΦ : ContinuousOn Φ (tsupport χ ×ˢ Icc a b))
    (hΦ' : ContinuousOn Φ' (tsupport χ ×ˢ Icc a b))
    (hΦderiv : ∀ y ∈ tsupport χ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t)
    (hpressure : ∀ t ∈ Icc a b,
      let Q : Pressure := fun z => χ (chart.symm z.1) *
        affinePressure (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) p z
      Integrable (fun y : V => dotVelocity (Φ (y, t)) (spatialPressureGradient Q (chart y, t))) ∧
        (∫ y : V, dotVelocity (Φ (y, t)) (spatialPressureGradient Q (chart y, t))) = 0) :
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    let Vcut (z : V × ℝ) := χS (chart z.1) • W (chart z.1, z.2)
    let f (z : V × ℝ) := dotVelocity (Φ z) (Vcut z)
    let g (z : V × ℝ) := dotVelocity (Φ' z) (Vcut z) + dotVelocity (Φ z) (N (chart z.1, z.2))
    (∫ y, f (y, b)) - (∫ y, f (y, a)) = ∫ t in a..b, ∫ y, g (y, t) := by
  intro χS W N Vcut f g
  let K := tsupport χ
  let σ := (scale : ℝ)⁻¹ ^ 2
  let P := affinePressure (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) p
  let Q : Pressure := fun z => χS z.1 * P z
  let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p
  let q (z : V × ℝ) := dotVelocity (Φ z) (spatialPressureGradient Q (chart z.1, z.2))
  let d (z : V × ℝ) := dotVelocity (Φ' z) (Vcut z) + dotVelocity (Φ z) (R (chart z.1, z.2))
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχzero (y : V) (hy : y ∉ K) : χS (chart y) = 0 := by
    change χ (chart.symm (chart y)) = 0
    rw [chart.symm_apply_apply]
    exact image_eq_zero_of_notMem_tsupport hy
  have hRzero (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ K) : R (chart y, t) = 0 := by
    change periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p (chart y, t) = 0
    rw [hu.periodicAffineLowCutoffMomentumSource_eq_chain hab scale F center hclock hchart χS hχS (chart y) ht]
    change χS (chart y) • _ = 0
    rw [hχzero y hy, zero_smul]
  have hV : ContinuousOn Vcut (K ×ˢ Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    have h := hu.continuousOn_periodicAffineLowCutoff_testField scale F center hclock hchart χS hχS.continuous
      K (fun _ => basis i) continuousOn_const
    change ContinuousOn (fun z : V × ℝ => dotVelocity (basis i) (Vcut z)) (K ×ˢ Icc a b) at h
    simpa [dotVelocity, basis, Pi.single_apply] using h
  have hR : ContinuousOn (fun z : V × ℝ => R (chart z.1, z.2)) (K ×ˢ Icc a b) :=
    hu.continuousOn_periodicAffineLowCutoffMomentumSource hν hM hab scale F center hclock hchart χS hχS K
  have hpair (A B : V × ℝ → Space) (hA : ContinuousOn A (K ×ˢ Icc a b))
      (hB : ContinuousOn B (K ×ˢ Icc a b)) :
      ContinuousOn (fun z => dotVelocity (A z) (B z)) (K ×ˢ Icc a b) := by
    unfold dotVelocity
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hA).mul ((continuous_apply i).comp_continuousOn hB)
  have hd : ContinuousOn d (K ×ˢ Icc a b) := (hpair Φ' Vcut hΦ' hV).add (hpair Φ _ hΦ hR)
  have hdzero (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ K) : d (y, t) = 0 := by
    change dotVelocity (Φ' (y, t)) (χS (chart y) • W (chart y, t)) +
      dotVelocity (Φ (y, t)) (R (chart y, t)) = 0
    rw [hχzero y hy, zero_smul, hRzero t ht y hy]
    simp [dotVelocity]
  have hdint (t : ℝ) (ht : t ∈ Icc a b) : Integrable (fun y : V => d (y, t)) := by
    have hslice : ContinuousOn (fun y : V => d (y, t)) K :=
      hd.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy, ht⟩)
    exact integrable_of_compact_continuousOn_zero_off hc hslice (hdzero t ht)
  have hsum (t : ℝ) (ht : t ∈ Icc a b) : (∫ y : V, d (y, t)) = ∫ y : V, g (y, t) := by
    obtain ⟨hqint, hqzero⟩ := hpressure t ht
    change Integrable (fun y : V => q (y, t)) at hqint
    change (∫ y : V, q (y, t)) = 0 at hqzero
    have heq : (fun y : V => g (y, t)) = fun y => d (y, t) + σ * q (y, t) := by
      funext y
      have hs := periodicAffineLowCutoffMomentumSource_add_pressure ν M scale origin F center χS u p (chart y, t)
      change R (chart y, t) + σ • spatialPressureGradient Q (chart y, t) = N (chart y, t) at hs
      change dotVelocity (Φ' (y, t)) (Vcut (y, t)) + dotVelocity (Φ (y, t)) (N (chart y, t)) = _
      rw [← hs, dotVelocity_add_right,
        dotVelocity_smul_right σ (Φ (y, t)) (spatialPressureGradient Q (chart y, t))]
      dsimp only [d, q]
      ring
    have hintegral : (∫ y : V, g (y, t)) = ∫ y : V, d (y, t) := by
      rw [heq, integral_add (hdint t ht) (hqint.const_mul σ), integral_const_mul, hqzero, mul_zero, add_zero]
    exact hintegral.symm
  have hweak := hu.periodicAffineLowCutoffMomentum_wholeChart_movingTest hν hM hab scale F center hclock hchart
    χ hχ hc Φ Φ' hΦ hΦ' hΦderiv
  change (∫ y : V, f (y, b)) - (∫ y : V, f (y, a)) = ∫ t in a..b, ∫ y : V, d (y, t) at hweak
  calc
    _ = ∫ t in a..b, ∫ y : V, d (y, t) := hweak
    _ = ∫ t in a..b, ∫ y : V, g (y, t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hsum t (by simpa only [uIcc_of_le hab.le] using ht)

end NavierStokes
