import PeriodicAffineCutoffOwnedHighSource

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The work identity and first-hit data for the given transposed source. -/
def OwnedHighConvectionSourceHitData
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (origin q b floor bound threshold : ℝ)
    (high : ℝ → ℝ) (g : ℝ → PhysicalPeriodicSource) : Prop :=
  let clock := physicalTime scale origin
  let source := normalizedFourierSourceAt hu zero_lt_one 0
  (∀ r ∈ Icc q b,
      (∫ t in clock q..clock r, (⟪(((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin t), source t⟫_ℂ).re) =
        ∫ t in q..r, high t) ∧
    ∃ t ∈ Ioo (clock q) (clock b), ∃ k : ℝ, 1 ≤ k ∧
      let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
      let μ := ownershipTimeMeasure (clock q) t
      (∃ hG : MemLp G 2 μ, ‖hG.toLp G‖ = bound) ∧
      (∀ x ∈ Ioc (clock q) t, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < floor →
        physicalPeriodicSourceBasis.repr (G x) m = 0) ∧
      |∫ x in clock q..t, (⟪G x, source x⟫_ℂ).re| = k * threshold ∧
      ∀ r ∈ Ico (clock q) t, |∫ x in clock q..r, (⟪G x, source x⟫_ℂ).re| < k * threshold

/-- The physical first hit of a cutoff high-convection source, including
    its exact work on each earlier prefix of the normalized window. -/
def OwnedHighConvectionSourceHit
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (origin q b floor bound threshold : ℝ)
    (high : ℝ → ℝ) : Prop :=
  ∃ g, OwnedHighConvectionSourceHitData hu scale origin q b floor bound threshold high g

/-- The owned physical first hit has the same test and charge on the
    prefix ending at its normalized time. -/
theorem OwnedHighConvectionSourceHitData.exists_normalized_prefix
    {T ν origin q b floor bound threshold : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {scale : ℝˣ}
    {high : ℝ → ℝ} {g : ℝ → PhysicalPeriodicSource}
    (h : OwnedHighConvectionSourceHitData hu scale origin q b floor bound threshold high g) :
    let clock := physicalTime (scale : ℝ) origin
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    ∃ s ∈ Ioo q b, ∃ k : ℝ, 1 ≤ k ∧
      let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
      (∃ hG : MemLp G 2 (ownershipTimeMeasure (clock q) (clock s)), ‖hG.toLp G‖ = bound) ∧
      (∀ x ∈ Ioc (clock q) (clock s), ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < floor →
        physicalPeriodicSourceBasis.repr (G x) m = 0) ∧
      |∫ x in Ioc (clock q) (clock s), (⟪G x, F x⟫_ℂ).re| = k * threshold ∧
      ∀ t ∈ Ico q s, |∫ x in Ioc (clock q) (clock t), (⟪G x, F x⟫_ℂ).re| < k * threshold := by
  intro clock F
  obtain ⟨_, t, ht, k, hk, hG, hSupport, hHit, hBefore⟩ := h
  let s := normalizedTime (scale : ℝ) origin t
  have hst : clock s = t := physicalTime_normalizedTime (Units.ne_zero scale) origin t
  have hMono := physicalTime_monotone (scale : ℝ) origin
  have hs : s ∈ Ioo q b :=
    ⟨lt_of_not_ge fun hsq => ht.1.not_ge (hst.symm.trans_le (hMono hsq)),
      lt_of_not_ge fun hbs => ht.2.not_ge ((hMono hbs).trans_eq hst)⟩
  refine ⟨s, hs, k, hk, ?_, ?_, ?_, ?_⟩
  · rw [hst]
    exact hG
  · simpa only [hst] using hSupport
  · rw [hst, ← intervalIntegral.integral_of_le ht.1.le]
    exact hHit
  · intro r hr
    have hqr : clock q ≤ clock r := hMono hr.1
    have hrs : clock r < clock s := add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left hr.2 (sq_pos_of_ne_zero (inv_ne_zero (Units.ne_zero scale)))) le_rfl
    rw [← intervalIntegral.integral_of_le hqr]
    exact hBefore (clock r) ⟨hqr, hrs.trans_eq hst⟩

theorem scalar_threeWork_charge {gap terminal crossing main shell leak : ℝ}
    (hgap : gap ≤ |terminal| - |crossing|)
    (hbalance : terminal - crossing = main + shell + leak) :
    gap / 4 ≤ |shell| ∨ gap / 4 ≤ |leak| ∨ gap / 2 ≤ |main| := by
  have habs : gap ≤ |main + shell + leak| := by
    rw [← hbalance]
    exact hgap.trans ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _))
  have hsum : gap ≤ |main| + |shell| + |leak| :=
    habs.trans ((abs_add_le (main + shell) leak).trans (add_le_add (abs_add_le main shell) le_rfl))
  rcases le_or_gt (gap / 4) |shell| with hs | hs
  · exact Or.inl hs
  rcases le_or_gt (gap / 4) |leak| with hl | hl
  · exact Or.inr (Or.inl hl)
  exact Or.inr (Or.inr (by linarith only [hsum, hs, hl]))

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 6500000 in
/-- The cutoff mild balance charges shell work, metric leakage, or the
    high source with its exact derivative kernel on the owned window. -/
theorem SolvesOn.cutoffAdjoint_threeWork_of_lastLower_balance_with_kernel
    {K : Set V} (hK : IsCompact K) {R E T ν M origin a b q floor C B bound lower upper : ℝ}
    (hR : 0 ≤ R) (hKball : K ⊆ Metric.closedBall (0 : V) R) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hq : q ∈ Ioo a b) (hfloor : floor ≤ M)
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
    (hbound : 0 < bound) (hbudget : C * B ≤ bound ^ 2)
    (hfrontier : lower < upper) {terminal crossing shell leak : ℝ}
    (hupper : upper ≤ |terminal|) (hlower : |crossing| = lower) :
    let high (τ : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, τ)))
      (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))
    terminal - crossing = (∫ τ in q..b, high τ) + shell + leak →
    (upper - lower) / 4 ≤ |shell| ∨ (upper - lower) / 4 ≤ |leak| ∨
      ∃ g, OwnedHighConvectionSourceHitData hu scale origin q b floor bound ((upper - lower) / 4) high g ∧
        ∀ τ ∈ Icc a b, AffineHighDerivativeSourceBundle scale (F τ) (center τ)
          (fun x => χ (chart.symm x) • complexPacketRealVelocity (Ψ (chart.symm x, τ)))
          {n | M < frequencyMagnitude n} (g τ) := by
  intro high hbalance
  have hgap : upper - lower ≤ |terminal| - |crossing| := by rw [hlower]; exact sub_le_sub_right hupper _
  rcases scalar_threeWork_charge hgap hbalance with hs | hl | hm
  · exact Or.inl hs
  · exact Or.inr (Or.inl hl)
  · right
    right
    have hδ : 0 < (upper - lower) / 4 := div_pos (sub_pos.mpr hfrontier) (by norm_num)
    obtain ⟨g, hExact, hKernel, hFirst⟩ :=
      hu.exists_cutoffAdjoint_owned_highSource_firstCrossing_with_kernel hK hR hKball hE χ hχ hc hC hsourceBound
        scale hscale hq hfloor F hFc hFic hframe hdet center hcenter corner hcore htime hmean
        w hw Ψ hΨ hrep hwi hwbudget hbound hbudget hδ (by linarith only [hm, hfrontier])
    exact ⟨g, ⟨hExact, hFirst⟩, hKernel⟩

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 6500000 in
/-- The same balance with only the physical first-hit data in the high-source case. -/
theorem SolvesOn.cutoffAdjoint_threeWork_of_lastLower_balance
    {K : Set V} (hK : IsCompact K) {R E T ν M origin a b q floor C B bound lower upper : ℝ}
    (hR : 0 ≤ R) (hKball : K ⊆ Metric.closedBall (0 : V) R) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hq : q ∈ Ioo a b) (hfloor : floor ≤ M)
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
    (hbound : 0 < bound) (hbudget : C * B ≤ bound ^ 2)
    (hfrontier : lower < upper) {terminal crossing shell leak : ℝ}
    (hupper : upper ≤ |terminal|) (hlower : |crossing| = lower) :
    let high (τ : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, τ)))
      (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))
    ContinuousOn high (Icc a b) →
    terminal - crossing = (∫ τ in q..b, high τ) + shell + leak →
    (upper - lower) / 4 ≤ |shell| ∨ (upper - lower) / 4 ≤ |leak| ∨
      OwnedHighConvectionSourceHit hu scale origin q b floor bound ((upper - lower) / 4) high := by
  intro high _hHigh hbalance
  rcases hu.cutoffAdjoint_threeWork_of_lastLower_balance_with_kernel hK hR hKball hE χ hχ hc hC hsourceBound
    scale hscale hq hfloor F hFc hFic hframe hdet center hcenter corner hcore htime hmean
    w hw Ψ hΨ hrep hwi hwbudget hbound hbudget hfrontier hupper hlower hbalance with hs | hl | ⟨g, hg, _⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl hl)
  · exact Or.inr (Or.inr ⟨g, hg⟩)

#print axioms SolvesOn.cutoffAdjoint_threeWork_of_lastLower_balance_with_kernel
#print axioms SolvesOn.cutoffAdjoint_threeWork_of_lastLower_balance
#print axioms OwnedHighConvectionSourceHitData.exists_normalized_prefix

end NavierStokes
