import PeriodicAffineCutoffSourceContinuity
import CompactChartIntegrable

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 2000000 in
/-- The full tested cutoff momentum source is integrable on a regular
    chart slice. -/
theorem SolvesOn.integrable_periodicAffineLowCutoffRaw_movingTest
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Φ Φ' : V → Space) (hΦ : ContinuousOn Φ (tsupport χ)) (hΦ' : ContinuousOn Φ' (tsupport χ))
    {t : ℝ} (ht : t ∈ Icc a b) :
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p
    Integrable (fun y : V => dotVelocity (Φ' y) (χS (chart y) • W (chart y, t)) +
      dotVelocity (Φ y) (R (chart y, t))) := by
  intro χS W R
  let K := tsupport χ
  let Vcut (y : V) := χS (chart y) • W (chart y, t)
  let d (y : V) := dotVelocity (Φ' y) (Vcut y) + dotVelocity (Φ y) (R (chart y, t))
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχzero (y : V) (hy : y ∉ K) : χS (chart y) = 0 := by
    change χ (chart.symm (chart y)) = 0
    rw [chart.symm_apply_apply]
    exact image_eq_zero_of_notMem_tsupport hy
  have hRzero (y : V) (hy : y ∉ K) : R (chart y, t) = 0 := by
    change periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p (chart y, t) = 0
    rw [hu.periodicAffineLowCutoffMomentumSource_eq_chain hab scale F center hclock hchart χS hχS (chart y) ht]
    change χS (chart y) • _ = 0
    rw [hχzero y hy, zero_smul]
  have hpath : Continuous (fun y : V => (y, t)) := continuous_id.prodMk continuous_const
  have hmap : MapsTo (fun y : V => (y, t)) K (K ×ˢ Icc a b) := fun y hy => ⟨hy, ht⟩
  have hV : ContinuousOn Vcut K := by
    apply continuousOn_pi.mpr
    intro i
    have h := hu.continuousOn_periodicAffineLowCutoff_testField scale F center hclock hchart χS hχS.continuous
      K (fun _ => basis i) continuousOn_const
    have hslice : ContinuousOn (fun y : V => dotVelocity (basis i) (Vcut y)) K :=
      h.comp hpath.continuousOn hmap
    simpa [dotVelocity, basis, Pi.single_apply] using hslice
  have hR : ContinuousOn (fun y : V => R (chart y, t)) K := by
    have h : ContinuousOn (fun z : V × ℝ => R (chart z.1, z.2)) (K ×ˢ Icc a b) :=
      hu.continuousOn_periodicAffineLowCutoffMomentumSource hν hM hab scale F center hclock hchart χS hχS K
    have hs : ContinuousOn ((fun z : V × ℝ => R (chart z.1, z.2)) ∘ (fun y : V => (y, t))) K :=
      h.comp hpath.continuousOn hmap
    simpa only [Function.comp_def] using hs
  have hpair (A B : V → Space) (hA : ContinuousOn A K) (hB : ContinuousOn B K) :
      ContinuousOn (fun y => dotVelocity (A y) (B y)) K := by
    unfold dotVelocity
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hA).mul ((continuous_apply i).comp_continuousOn hB)
  have hd : ContinuousOn d K := (hpair Φ' Vcut hΦ' hV).add (hpair Φ _ hΦ hR)
  have hdzero (y : V) (hy : y ∉ K) : d y = 0 := by
    change dotVelocity (Φ' y) (χS (chart y) • W (chart y, t)) + dotVelocity (Φ y) (R (chart y, t)) = 0
    rw [hχzero y hy, zero_smul, hRzero y hy]
    simp [dotVelocity]
  exact integrable_of_compact_continuousOn_zero_off hc hd hdzero

end NavierStokes
