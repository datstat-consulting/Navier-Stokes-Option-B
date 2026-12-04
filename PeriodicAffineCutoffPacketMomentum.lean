import CompactSupportL2PacketMomentum
import PeriodicAffineCutoffSourceContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

attribute [local irreducible] periodicAffineLowCutoffMomentumSource affineOneForm periodicLowFrequencyVelocity

set_option maxHeartbeats 7000000 in
/-- The cutoff of the actual periodic one-form and the explicit cutoff
    momentum source give one packet and its exact derivative on this strip. -/
theorem SolvesOn.exists_periodicAffineLowCutoff_packet_momentum
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p
    let J := Icc a b
    ∃ U G : ℝ → Packet, ContinuousOn G J ∧
      (∀ t ∈ J, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (χS (chart y) • W (chart y, t))) ∧
      (∀ t ∈ J, ∀ᵐ y ∂vol, G t y = complexAffineVelocity (R (chart y, t))) ∧
      ∀ t ∈ J, HasDerivAt U (G t) t := by
  intro χS W R J
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  let field (z : ℝ × V) := χS (chart z.2) • W (chart z.2, z.1)
  let source (z : ℝ × V) := R (chart z.2, z.1)
  have hFieldSwap : ContinuousOn (fun z : V × ℝ => field (z.2, z.1)) (univ ×ˢ J) := by
    apply continuousOn_pi.mpr
    intro i
    have h := hu.continuousOn_periodicAffineLowCutoff_testField scale F center hclock hchart χS hχS.continuous
      univ (fun _ => basis i) continuousOn_const
    change ContinuousOn (fun z : V × ℝ => dotVelocity (basis i) (field (z.2, z.1))) _ at h
    simpa [dotVelocity, basis, Pi.single_apply] using h
  have hField : ContinuousOn field (J ×ˢ univ) := hFieldSwap.comp continuous_swap.continuousOn
    (fun _ hz => ⟨hz.2, hz.1⟩)
  have hRswap := hu.continuousOn_periodicAffineLowCutoffMomentumSource hν hM hab scale F center hclock hchart χS hχS univ
  have hSource : ContinuousOn source (J ×ˢ univ) := hRswap.comp continuous_swap.continuousOn
    (fun _ hz => ⟨hz.2, hz.1⟩)
  have hχZero (y : V) (hy : y ∉ tsupport χ) : χS (chart y) = 0 := by
    simpa only [χS, chart.symm_apply_apply] using image_eq_zero_of_notMem_tsupport hy
  have hPointwise (t : ℝ) (ht : t ∈ J) (y : V) :
      HasDerivWithinAt (fun s => field (s, y)) (source (t, y)) J t := by
    have h := hu.parabolicOneForm_lowFrequency_cutoff_hasDerivWithinAt
      scale F center ht hclock (hchart t ht).1 (hchart t ht).2 χS hχS (chart y)
    change HasDerivWithinAt (fun s => χS (chart y) • W (chart y, s))
      (periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p (chart y, t)) J t
    unfold periodicAffineLowCutoffMomentumSource
    exact h
  have hFieldZero (t : ℝ) (y : V) (hy : y ∉ tsupport χ) : field (t, y) = 0 := by
    simp only [field, hχZero y hy, zero_smul]
  have hSourceZero (t : ℝ) (ht : t ∈ J) (y : V) (hy : y ∉ tsupport χ) :
      source (t, y) = 0 := by
    have hc : HasDerivWithinAt (fun _ : ℝ => (0 : Space)) 0 J t := hasDerivWithinAt_const _ _ _
    have hf : HasDerivWithinAt (fun _ : ℝ => (0 : Space)) (source (t, y)) J t := by
      simpa only [hFieldZero _ y hy] using hPointwise t ht y
    have h := congrArg (fun A : ℝ →L[ℝ] Space => A 1) ((uniqueDiffOn_Icc hab).eq ht hf hc)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h
  exact exists_packet_timeDerivative_of_compactSupported_realField hab.le χ hc field source
    hField hSource (fun t _ y => hFieldZero t y) hSourceZero (fun t ht y _ => hPointwise t ht y)

#print axioms SolvesOn.exists_periodicAffineLowCutoff_packet_momentum

end NavierStokes
