import PeriodicAffineCutoffFixedIntervalSource
import PeriodicAffineHighSourceWindowBound
import PeriodicAffineHighSourceWindowSupport
import PeriodicAffinePhysicalWorkIntervalTimeChange
import RootLocalSourceFirstHit

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _
noncomputable local instance : InnerProductSpace ℝ PhysicalPeriodicSource := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ PhysicalPeriodicSource :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ PhysicalPeriodicSource).toInner

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 9000000 in
/-- Charged cutoff high-convection work gives a strict physical source
    first hit. The transposed test keeps its high-input support and is
    normalized in L² on the selected ownership prefix. -/
theorem SolvesOn.exists_cutoffAdjoint_owned_highSource_firstCrossing_with_kernel
    {K : Set V} (hK : IsCompact K) {R E T ν M origin a b q lower C B bound δ : ℝ}
    (hR : 0 ≤ R) (hKball : K ⊆ Metric.closedBall (0 : V) R) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hq : q ∈ Ioo a b) (hlower : lower ≤ M)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hFc : ContinuousOn (fun τ => (F τ).toContinuousLinearMap) (Icc a b))
    (hFic : ContinuousOn (fun τ => (F τ).symm.toContinuousLinearMap) (Icc a b))
    (hframe : ∀ τ ∈ Icc a b, ‖(F τ).toContinuousLinearMap‖ ≤ E ∧
      ‖(F τ).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ τ ∈ Icc a b, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1)
    (center : ℝ → Space) (hcenter : ContinuousOn center (Icc a b)) (corner : ℝ → Space)
    (hcore : ∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center τ) (F τ) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)})
    (htime : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hmean : ∀ τ ∈ Icc a b, velocityFourierCoeff
      (fun x => u (x, physicalTime scale origin τ)) 0 = 0)
    (w : ℝ → Packet) (hw : ∀ τ ∈ Icc a b, w τ ∈ packetFourierBand K)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b))
    (hrep : ∀ τ ∈ Icc a b, (fun y => Ψ (y, τ)) =ᵐ[volume] (w τ : V → C³))
    (hwi : IntervalIntegrable (fun τ => ‖w τ‖ ^ 2) volume q b)
    (hwbudget : (∫ τ in q..b, ‖w τ‖ ^ 2) ≤ B)
    (hbound : 0 < bound) (hbudget : C * B ≤ bound ^ 2) (hδ : 0 < δ) :
    let high (τ : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, τ)))
      (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))
    let clock := physicalTime scale origin
    let source := normalizedFourierSourceAt hu zero_lt_one 0
    δ < |∫ τ in q..b, high τ| →
    ∃ g : ℝ → PhysicalPeriodicSource,
      (∀ s ∈ Icc q b,
        (∫ x in clock q..clock s,
          (⟪(((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x), source x⟫_ℂ).re) =
          ∫ τ in q..s, high τ) ∧
      (∀ τ ∈ Icc a b,
        AffineHighDerivativeSourceBundle scale (F τ) (center τ)
          (fun x => χ (chart.symm x) • complexPacketRealVelocity (Ψ (chart.symm x, τ)))
          {n | M < frequencyMagnitude n} (g τ)) ∧
      ∃ t ∈ Ioo (clock q) (clock b), ∃ k : ℝ, 1 ≤ k ∧
        let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
        let μ := ownershipTimeMeasure (clock q) t
        (∃ hG : MemLp G 2 μ, ‖hG.toLp G‖ = bound) ∧
        (∀ x ∈ Ioc (clock q) t, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
          physicalPeriodicSourceBasis.repr (G x) m = 0) ∧
        |∫ x in clock q..t, (⟪G x, source x⟫_ℂ).re| = k * δ ∧
        (∀ s ∈ Ico (clock q) t, |∫ x in clock q..s, (⟪G x, source x⟫_ℂ).re| < k * δ) := by
  intro high clock source hCharge
  have hab : a ≤ b := hq.1.le.trans hq.2.le
  have hq' : q ∈ Icc a b := ⟨hq.1.le, hq.2.le⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨g, hgBound, hgSupport, hgMem, hgKernel, hPair⟩ :=
    hu.exists_cutoffAdjoint_fixedSource_on_interval_with_kernel hK hR hKball hE χ hχ hc C hC hsourceBound
      scale hscale hq' hb hq.2.le hlower F hFc hFic hframe hdet center hcenter corner hcore htime hmean
      w hw Ψ hΨ hrep hwi
  let test (x : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x)
  have hqtime : clock q ≤ clock b := physicalTime_monotone _ _ hq.2.le
  have hCapSq := norm_sq_physicalTime_source_window_le_square_budget scale hscale hq' hb hq.2.le hC
    w g hgBound hwi (by simpa only [intervalIntegral.integral_of_le hq.2.le] using hwbudget) hgMem
  have hCap : (eLpNorm test 2 (ownershipTimeMeasure (clock q) (clock b))).toReal ≤ bound := by
    have hNorm : ‖hgMem.toLp test‖ = (eLpNorm test 2 (ownershipTimeMeasure (clock q) (clock b))).toReal := by
      rw [Lp.norm_toLp]
    rw [← hNorm]
    have hSq : ‖hgMem.toLp test‖ ^ 2 ≤ bound ^ 2 := hCapSq.trans hbudget
    exact (sq_le_sq₀ (norm_nonneg _) hbound.le).mp hSq
  have hExact (s : ℝ) (hs : s ∈ Icc q b) :
      (∫ x in clock q..clock s, (⟪test x, source x⟫_ℂ).re) = ∫ τ in q..s, high τ := by
    have hs' : s ∈ Icc a b := ⟨hq.1.le.trans hs.1, hs.2⟩
    have hTime : clock q ≤ clock s := physicalTime_monotone _ _ hs.1
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hTime]
    exact
      integral_physicalTime_source_eq_work_on_interval scale hscale hq' hs' hs.1 high g source hPair
  have hReal (v w : PhysicalPeriodicSource) : ⟪v, w⟫_ℝ = (⟪w, v⟫_ℂ).re :=
    (real_inner_eq_re_inner ℂ v w).trans (inner_re_symm (𝕜 := ℂ) v w)
  have hSourceMem : MemLp source 2 (ownershipTimeMeasure (clock q) (clock b)) :=
    hu.memLp_physicalPeriodicSource (htime hq').1 (htime hb).2
  have hIntegrable : IntervalIntegrable (fun x => ⟪source x, test x⟫_ℝ) volume (clock q) (clock b) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hqtime).mpr
    have hPairInt : Integrable (fun x => ⟪test x, source x⟫_ℂ)
        (ownershipTimeMeasure (clock q) (clock b)) := by
      refine (L2.integrable_inner (𝕜 := ℂ) (hgMem.toLp test) (hSourceMem.toLp source)).congr ?_
      filter_upwards [hgMem.coeFn_toLp, hSourceMem.coeFn_toLp] with x htest hsource
      rw [htest, hsource]
    simpa only [hReal] using hPairInt.re
  have hCharge' : δ < |∫ x in clock q..clock b, ⟪source x, test x⟫_ℝ| := by
    simp only [hReal]
    rwa [hExact b ⟨hq.2.le, le_rfl⟩]
  obtain ⟨t, ht, k, hk, hOwn, hHit, hBefore⟩ :=
    exists_first_ownershipNormalized_source_crossing_of_intervalIntegrable hqtime hδ hbound
      source test hIntegrable hgMem hCap hCharge'
  refine ⟨g, hExact, hgKernel, t, ht, k, hk, hOwn, ?_, ?_, ?_⟩
  · intro x hx m hm
    have hx' : x ∈ Ioc (clock q) (clock b) := ⟨hx.1, hx.2.trans ht.2.le⟩
    have hz := physicalTime_source_window_preserves_firstInput_support scale hq' hb g hgSupport x hx' m hm
    change physicalPeriodicSourceBasis.repr ((k : ℂ) • test x) m = 0
    rw [map_smul]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change (k : ℂ) * physicalPeriodicSourceBasis.repr (test x) m = 0
    rw [hz, mul_zero]
  · simpa only [hReal] using hHit
  · intro s hs
    simpa only [hReal] using hBefore s hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7500000 in
theorem SolvesOn.exists_cutoffAdjoint_owned_highSource_firstCrossing
    {K : Set V} (hK : IsCompact K) {R E T ν M origin a b q lower C B bound δ : ℝ}
    (hR : 0 ≤ R) (hKball : K ⊆ Metric.closedBall (0 : V) R) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hq : q ∈ Ioo a b) (hlower : lower ≤ M)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hFc : ContinuousOn (fun τ => (F τ).toContinuousLinearMap) (Icc a b))
    (hFic : ContinuousOn (fun τ => (F τ).symm.toContinuousLinearMap) (Icc a b))
    (hframe : ∀ τ ∈ Icc a b, ‖(F τ).toContinuousLinearMap‖ ≤ E ∧
      ‖(F τ).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ τ ∈ Icc a b, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1)
    (center : ℝ → Space) (hcenter : ContinuousOn center (Icc a b)) (corner : ℝ → Space)
    (hcore : ∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center τ) (F τ) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)})
    (htime : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hmean : ∀ τ ∈ Icc a b, velocityFourierCoeff
      (fun x => u (x, physicalTime scale origin τ)) 0 = 0)
    (w : ℝ → Packet) (hw : ∀ τ ∈ Icc a b, w τ ∈ packetFourierBand K)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b))
    (hrep : ∀ τ ∈ Icc a b, (fun y => Ψ (y, τ)) =ᵐ[volume] (w τ : V → C³))
    (hwi : IntervalIntegrable (fun τ => ‖w τ‖ ^ 2) volume q b)
    (hwbudget : (∫ τ in q..b, ‖w τ‖ ^ 2) ≤ B)
    (hbound : 0 < bound) (hbudget : C * B ≤ bound ^ 2) (hδ : 0 < δ) :
    let high (τ : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, τ)))
      (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))
    let clock := physicalTime scale origin
    let source := normalizedFourierSourceAt hu zero_lt_one 0
    ContinuousOn high (Icc a b) → δ < |∫ τ in q..b, high τ| →
    ∃ g : ℝ → PhysicalPeriodicSource,
      (∀ s ∈ Icc q b,
        (∫ x in clock q..clock s,
          (⟪(((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x), source x⟫_ℂ).re) =
          ∫ τ in q..s, high τ) ∧
      ∃ t ∈ Ioo (clock q) (clock b), ∃ k : ℝ, 1 ≤ k ∧
        let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
        let μ := ownershipTimeMeasure (clock q) t
        (∃ hG : MemLp G 2 μ, ‖hG.toLp G‖ = bound) ∧
        (∀ x ∈ Ioc (clock q) t, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
          physicalPeriodicSourceBasis.repr (G x) m = 0) ∧
        |∫ x in clock q..t, (⟪G x, source x⟫_ℂ).re| = k * δ ∧
        (∀ s ∈ Ico (clock q) t, |∫ x in clock q..s, (⟪G x, source x⟫_ℂ).re| < k * δ) := by
  intro high clock source _hHigh hCharge
  obtain ⟨g, hExact, _, hHit⟩ :=
    hu.exists_cutoffAdjoint_owned_highSource_firstCrossing_with_kernel hK hR hKball hE χ hχ hc hC hsourceBound
      scale hscale hq hlower F hFc hFic hframe hdet center hcenter corner hcore htime hmean
      w hw Ψ hΨ hrep hwi hwbudget hbound hbudget hδ hCharge
  exact ⟨g, hExact, hHit⟩

#print axioms SolvesOn.exists_cutoffAdjoint_owned_highSource_firstCrossing_with_kernel
#print axioms SolvesOn.exists_cutoffAdjoint_owned_highSource_firstCrossing

end NavierStokes
