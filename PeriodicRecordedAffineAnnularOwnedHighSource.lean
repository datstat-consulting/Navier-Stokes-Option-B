import PeriodicAffineOwnedThreeWorkWindow
import PeriodicRecordedAffineAnnularHighSource
import PeriodicRecordedAffineAnnularFactoredForces

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _
noncomputable local instance : InnerProductSpace ℝ PhysicalPeriodicSource := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ PhysicalPeriodicSource :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ PhysicalPeriodicSource).toInner

private def annularOutputGate (O : Finset WaveVector) (k : WaveVector) : ℝ :=
  if k ∈ O then 1 else 0

private theorem annularOutputGate_mem_Icc (O : Finset WaveVector) (k : WaveVector) :
    annularOutputGate O k ∈ Icc (0 : ℝ) 1 := by
  by_cases hk : k ∈ O <;> simp [annularOutputGate, hk]

/-- The physical source projection onto the retained sum frequency. -/
noncomputable def physicalAnnularOutputProjection (O : Finset WaveVector) :
    PhysicalPeriodicSource →L[ℂ] PhysicalPeriodicSource :=
  physicalSourceOutputRealMultiplier (annularOutputGate O) (annularOutputGate_mem_Icc O)

theorem norm_physicalAnnularOutputProjection_le (O : Finset WaveVector) (g : PhysicalPeriodicSource) :
    ‖physicalAnnularOutputProjection O g‖ ≤ ‖g‖ :=
  norm_physicalSourceOutputRealMultiplier_le (annularOutputGate O) (annularOutputGate_mem_Icc O) g

/-- In the physical source basis, the weight is sampled at the sum of
    the two input frequencies. -/
theorem physicalPeriodicSourceBasis_repr_outputRealMultiplier
    (w : WaveVector → ℝ) (hw : ∀ q, w q ∈ Icc (0 : ℝ) 1)
    (g : PhysicalPeriodicSource) (m : PeriodicSourceIndex) :
    physicalPeriodicSourceBasis.repr (physicalSourceOutputRealMultiplier w hw g) m =
      (w (m.1.1 + m.2.1) : ℂ) * physicalPeriodicSourceBasis.repr g m := by
  let μ := (normalizedFrequencyMeasure (1 : ℝ)).prod (normalizedFrequencyMeasure (1 : ℝ))
  let v (z : PeriodicSourceIndex) := w (z.1.1 + z.2.1)
  have hv : ∀ z, |v z| ≤ 1 := fun z =>
    (abs_of_nonneg (hw (z.1.1 + z.2.1)).1).trans_le (hw (z.1.1 + z.2.1)).2
  have hae : (physicalSourceOutputRealMultiplier w hw g : PeriodicSourceIndex → ℂ) =ᵐ[μ]
      fun z => (v z : ℂ) * g z := coeFn_realL2Multiplier (measurable_of_countable v) hv g
  have hm : physicalSourceOutputRealMultiplier w hw g m = (v m : ℂ) * g m := by
    by_contra hn
    have hzero := ae_iff.mp hae
    have hsub : ({m} : Set PeriodicSourceIndex) ⊆
        {z | ¬ physicalSourceOutputRealMultiplier w hw g z = (v z : ℂ) * g z} := by
      intro z hz
      exact (mem_singleton_iff.mp hz).symm ▸ hn
    have hmass : μ ({m} : Set PeriodicSourceIndex) = 1 := by
      rw [show ({m} : Set PeriodicSourceIndex) = {m.1} ×ˢ {m.2} by ext; simp [Prod.ext_iff],
        Measure.prod_prod]
      simp [normalizedFrequencyMeasure]
    have hle := measure_mono (μ := μ) hsub
    rw [hmass, hzero] at hle
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ≥0∞) < 1)) hle
  simpa only [physicalPeriodicSourceBasis_repr, v] using hm

/-- The annular projection retains the source coordinate exactly when its
    summed frequency lies in the physical section. -/
theorem physicalPeriodicSourceBasis_repr_annularOutputProjection (O : Finset WaveVector)
    (g : PhysicalPeriodicSource) (m : PeriodicSourceIndex) :
    physicalPeriodicSourceBasis.repr (physicalAnnularOutputProjection O g) m =
      if m.1.1 + m.2.1 ∈ O then physicalPeriodicSourceBasis.repr g m else 0 := by
  unfold physicalAnnularOutputProjection
  rw [physicalPeriodicSourceBasis_repr_outputRealMultiplier]
  by_cases h : m.1.1 + m.2.1 ∈ O <;> simp [annularOutputGate, h]

/-- A moving output weight with a common finite guard is the finite sum
    of the corresponding fixed single-output projections. -/
theorem physicalSourceOutputRealMultiplier_eq_sum_annularOutput
    (O : Finset WaveVector) (w : WaveVector → ℝ) (hw : ∀ q, w q ∈ Icc (0 : ℝ) 1)
    (hO : ∀ q ∉ O, w q = 0) (g : PhysicalPeriodicSource) :
    physicalSourceOutputRealMultiplier w hw g =
      ∑ q ∈ O, (w q : ℂ) • physicalAnnularOutputProjection {q} g := by
  classical
  apply physicalPeriodicSourceBasis.repr.injective
  apply lp.ext
  funext z
  simp only [physicalPeriodicSourceBasis_repr_outputRealMultiplier, map_sum, map_smul,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    physicalPeriodicSourceBasis_repr_annularOutputProjection, Finset.mem_singleton]
  let k := z.1.1 + z.2.1
  let a := physicalPeriodicSourceBasis.repr g z
  change (w k : ℂ) * a = ∑ q ∈ O, (w q : ℂ) * (if k = q then a else 0)
  by_cases hk : k ∈ O
  · rw [Finset.sum_eq_single_of_mem k hk (fun q _ hq => by simp [Ne.symm hq])]
    simp
  · rw [hO k hk, Complex.ofReal_zero, zero_mul]
    apply (Finset.sum_eq_zero (fun q hq => by simp [show k ≠ q from fun heq => hk (heq.symm ▸ hq)])).symm

/-- On a common output guard the moving source multiplier preserves
    continuity of the underlying physical source path. -/
theorem continuousOn_physicalSourceOutputRealMultiplier_of_finset
    {X : Type*} [TopologicalSpace X] (J : Set X) (O : Finset WaveVector)
    (w : X → WaveVector → ℝ) (hw : ∀ t q, w t q ∈ Icc (0 : ℝ) 1)
    (hO : ∀ t ∈ J, ∀ q ∉ O, w t q = 0)
    (hW : ∀ q ∈ O, ContinuousOn (fun t => w t q) J)
    (g : X → PhysicalPeriodicSource) (hg : ContinuousOn g J) :
    ContinuousOn (fun t => physicalSourceOutputRealMultiplier (w t) (hw t) (g t)) J := by
  have h : ContinuousOn (fun t => ∑ q ∈ O, (w t q : ℂ) • physicalAnnularOutputProjection {q} (g t)) J :=
    continuousOn_finset_sum O fun q hq => (Complex.continuous_ofReal.comp_continuousOn (hW q hq)).smul
      ((physicalAnnularOutputProjection {q}).continuous.comp_continuousOn hg)
  exact h.congr fun t ht => physicalSourceOutputRealMultiplier_eq_sum_annularOutput O (w t) (hw t) (hO t ht) (g t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
/-- The signed cutoff work in the preprojected equation is the pairing
    with the annular projection of its exact high-first-input source test. -/
theorem SolvesOn.annularCutoffHigh_work_eq_gatedSource
    {T ν M origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (O : Finset WaveVector) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (ht : physicalTime scale origin t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0)
    (χ : V → ℝ) (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (Ψ : V → C³) (hΨ : ContDiff ℝ 1 Ψ) (g : PhysicalPeriodicSource)
    (hg : AffineHighDerivativeSourceBundle scale (F t) (center t)
      (fun x => χ (chart.symm x) • complexPacketRealVelocity (Ψ (chart.symm x)))
      {n | M < frequencyMagnitude n} g) :
    (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
      (periodicTerminalAnnularCutoffHigh M scale origin O F center (fun x => χ (chart.symm x)) u (chart y, t))) =
        (⟪physicalAnnularOutputProjection O g, normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re := by
  let χS (x : Space) := χ (chart.symm x)
  let θ (x : Space) := χS x • complexPacketRealVelocity (Ψ (chart.symm x))
  let A : Space →L[ℝ] Space := (scale : ℝ)⁻¹ • (F t).toContinuousLinearMap
  let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
  let cLow := velocityFourierCoeff (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
  let C := fullConvection c c - fullConvection cLow c
  let S (x : Space) := spatialTranspose A ((scale : ℝ)⁻¹ ^ 2 • periodicTerminalSectionRead O C (A x + center t))
  have hθ : ContDiff ℝ 1 θ := (hχ.comp chart.symm.contDiff).smul
    (complexPacketRealVelocity.contDiff.comp (hΨ.comp chart.symm.contDiff))
  have hθc : HasCompactSupport θ := (hc.comp_homeomorph chart.symm.toHomeomorph).smul_right
  have hsource := hu.inner_annularOutput_affineHighSource_re_eq_physical ht hmean hθ hθc hg O
  change (⟪physicalAnnularOutputProjection O g,
    normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re =
      -(∫ x, dotVelocity (θ x) (S x)) at hsource
  rw [hsource]
  have hchart : MeasurePreserving (chart : V → Space) (volume : Measure V) volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  rw [← integral_neg, ← hchart.integral_comp chart.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hforce (x : Space) : periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (x, t) =
      -(χS x • S x) := by
    simp only [periodicTerminalAnnularCutoffHigh, parabolicFrame_toCLM, parabolicFrame_apply, S, A, C, c, cLow,
      ContinuousLinearMap.smul_apply]
    rfl
  change dotVelocity (complexPacketRealVelocity (Ψ y))
    (periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t)) = -dotVelocity (θ (chart y)) (S (chart y))
  rw [hforce]
  simp only [θ, χS, chart.symm_apply_apply, dotVelocity, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 7800000 in
/-- A charge in the actual annular high work selects a physical first hit
    inside the given window with both the first-input floor and the output
    section retained by its source test. The raw bundle is constructed at
    the given cutoff while the owned budget uses its annular projection. -/
theorem SolvesOn.exists_cutoffAdjoint_owned_annularHighSource_firstCrossing_of_projectedBudget
    {K : Set V} (hK : IsCompact K) {R E T ν M origin a b q lower C Cprojected B bound δ : ℝ}
    (hR : 0 ≤ R) (hKball : K ⊆ Metric.closedBall (0 : V) R) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (O : Finset WaveVector) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (hCprojected : 0 ≤ Cprojected)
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
    (hProjected : ∀ τ ∈ Icc a b, ∀ g₀ : PhysicalPeriodicSource,
      AffineHighDerivativeSourceBundle scale (F τ) (center τ)
        (fun x => χ (chart.symm x) • complexPacketRealVelocity (Ψ (chart.symm x, τ)))
        {n | M < frequencyMagnitude n} g₀ →
      (scale : ℝ) ^ 2 * ‖g₀‖ ^ 2 ≤ C * ‖w τ‖ ^ 2 →
      (scale : ℝ) ^ 2 * ‖physicalAnnularOutputProjection O g₀‖ ^ 2 ≤ Cprojected * ‖w τ‖ ^ 2)
    (hwi : IntervalIntegrable (fun τ => ‖w τ‖ ^ 2) volume q b)
    (hwbudget : (∫ τ in q..b, ‖w τ‖ ^ 2) ≤ B)
    (hbound : 0 < bound) (hbudget : Cprojected * B ≤ bound ^ 2) (hδ : 0 < δ) :
    let high (τ : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, τ)))
      (periodicTerminalAnnularCutoffHigh M scale origin O F center (fun x => χ (chart.symm x)) u (chart y, τ))
    δ < |∫ τ in q..b, high τ| →
    ∃ g : ℝ → PhysicalPeriodicSource,
      OwnedHighConvectionSourceHitData hu scale origin q b lower bound δ high g ∧
      (∀ τ m, m.1.1 + m.2.1 ∉ O → physicalPeriodicSourceBasis.repr (g τ) m = 0) ∧
      ∃ g₀ : ℝ → PhysicalPeriodicSource, g = physicalAnnularOutputProjection O ∘ g₀ ∧
        ∀ τ ∈ Icc a b, AffineHighDerivativeSourceBundle scale (F τ) (center τ)
          (fun x => χ (chart.symm x) • complexPacketRealVelocity (Ψ (chart.symm x, τ)))
          {n | M < frequencyMagnitude n} (g₀ τ) := by
  intro high hCharge
  let clock := physicalTime scale origin
  let source := normalizedFourierSourceAt hu zero_lt_one 0
  have hab : a ≤ b := hq.1.le.trans hq.2.le
  have hq' : q ∈ Icc a b := ⟨hq.1.le, hq.2.le⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨g₀, hRawBound, hRawSupport, hRawMem, hKernel, _⟩ :=
    hu.exists_cutoffAdjoint_fixedSource_on_interval_with_kernel hK hR hKball hE χ hχ hc C hC hsourceBound
      scale hscale hq' hb hq.2.le hlower F hFc hFic hframe hdet center hcenter corner hcore htime hmean
      w hw Ψ hΨ hrep hwi
  let Q := physicalAnnularOutputProjection O
  let g := Q ∘ g₀
  let test (x : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x)
  have htimeOrder : clock q ≤ clock b := physicalTime_monotone _ _ hq.2.le
  have hTestMem : MemLp test 2 (ownershipTimeMeasure (clock q) (clock b)) := by
    have hTest : test = Q ∘ (fun x => (((scale : ℝ) : ℂ) ^ 2) • g₀ (normalizedTime scale origin x)) :=
      funext fun x => (Q.map_smul _ _).symm
    rw [hTest]
    exact Q.comp_memLp' hRawMem
  have hgBound (τ : ℝ) (hτ : τ ∈ Icc a b) : (scale : ℝ) ^ 2 * ‖g τ‖ ^ 2 ≤ Cprojected * ‖w τ‖ ^ 2 :=
    hProjected τ hτ (g₀ τ) (hKernel τ hτ) (hRawBound τ hτ)
  have hCapSq := norm_sq_physicalTime_source_window_le_square_budget scale hscale hq' hb hq.2.le hCprojected
    w g hgBound hwi (by simpa only [intervalIntegral.integral_of_le hq.2.le] using hwbudget) hTestMem
  have hCap : (eLpNorm test 2 (ownershipTimeMeasure (clock q) (clock b))).toReal ≤ bound := by
    rw [← Lp.norm_toLp test hTestMem]
    exact (sq_le_sq₀ (norm_nonneg _) hbound.le).mp (hCapSq.trans hbudget)
  have hPair (τ : ℝ) (hτ : τ ∈ Icc a b) : high τ = (⟪g τ, source (clock τ)⟫_ℂ).re := by
    have hΨc : Continuous (fun y : V => Ψ (y, τ)) := by
      apply continuousOn_univ.mp
      exact hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, hτ⟩)
    have hΨs := continuous_representative_of_compact_packetBand_smooth hK (hw τ hτ) hΨc (hrep τ hτ)
    exact hu.annularCutoffHigh_work_eq_gatedSource O scale F center (htime hτ) (hmean τ hτ)
      χ (hχ.of_le (by simp)) hc (fun y => Ψ (y, τ)) (hΨs.of_le (by simp)) (g₀ τ) (hKernel τ hτ)
  have hExact (s : ℝ) (hs : s ∈ Icc q b) :
      (∫ x in clock q..clock s, (⟪test x, source x⟫_ℂ).re) = ∫ τ in q..s, high τ := by
    have hs' : s ∈ Icc a b := ⟨hq.1.le.trans hs.1, hs.2⟩
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le (physicalTime_monotone _ _ hs.1)]
    exact integral_physicalTime_source_eq_work_on_interval scale hscale hq' hs' hs.1 high g source hPair
  have hReal (v z : PhysicalPeriodicSource) : ⟪v, z⟫_ℝ = (⟪z, v⟫_ℂ).re :=
    (real_inner_eq_re_inner ℂ v z).trans (inner_re_symm (𝕜 := ℂ) v z)
  have hSourceMem : MemLp source 2 (ownershipTimeMeasure (clock q) (clock b)) :=
    hu.memLp_physicalPeriodicSource (htime hq').1 (htime hb).2
  have hIntegrable : IntervalIntegrable (fun x => ⟪source x, test x⟫_ℝ) volume (clock q) (clock b) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le htimeOrder).mpr
    have hPairInt : Integrable (fun x => ⟪test x, source x⟫_ℂ) (ownershipTimeMeasure (clock q) (clock b)) := by
      refine (L2.integrable_inner (𝕜 := ℂ) (hTestMem.toLp test) (hSourceMem.toLp source)).congr ?_
      filter_upwards [hTestMem.coeFn_toLp, hSourceMem.coeFn_toLp] with x htest hsource
      rw [htest, hsource]
    simpa only [hReal] using hPairInt.re
  have hCharge' : δ < |∫ x in clock q..clock b, ⟪source x, test x⟫_ℝ| := by
    simpa only [hReal, hExact b ⟨hq.2.le, le_rfl⟩] using hCharge
  obtain ⟨t, ht, k, hk, hOwn, hHit, hBefore⟩ :=
    exists_first_ownershipNormalized_source_crossing_of_intervalIntegrable htimeOrder hδ hbound
      source test hIntegrable hTestMem hCap hCharge'
  have hgSupp (τ : ℝ) (hτ : τ ∈ Icc a b) (m : PeriodicSourceIndex) (hm : frequencyMagnitude m.1.1 < lower) :
      physicalPeriodicSourceBasis.repr (g τ) m = 0 := by
    change physicalPeriodicSourceBasis.repr (physicalAnnularOutputProjection O (g₀ τ)) m = 0
    rw [physicalPeriodicSourceBasis_repr_annularOutputProjection, hRawSupport τ hτ m hm, ite_self]
  refine ⟨g, ⟨hExact, t, ht, k, hk, hOwn, ?_, ?_, ?_⟩, ?_, g₀, rfl, hKernel⟩
  · intro x hx m hm
    have hx' : x ∈ Ioc (clock q) (clock b) := ⟨hx.1, hx.2.trans ht.2.le⟩
    have hz := physicalTime_source_window_preserves_firstInput_support scale hq' hb g hgSupp x hx' m hm
    change physicalPeriodicSourceBasis.repr ((k : ℂ) • test x) m = 0
    rw [map_smul]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change (k : ℂ) * physicalPeriodicSourceBasis.repr (test x) m = 0
    rw [hz, mul_zero]
  · simpa only [hReal] using hHit
  · intro s hs
    simpa only [hReal] using hBefore s hs
  · intro τ m hm
    change physicalPeriodicSourceBasis.repr (physicalAnnularOutputProjection O (g₀ τ)) m = 0
    rw [physicalPeriodicSourceBasis_repr_annularOutputProjection, if_neg hm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
/-- The full derivative-bundle bound also controls its annular projection
    by contractivity. -/
theorem SolvesOn.exists_cutoffAdjoint_owned_annularHighSource_firstCrossing
    {K : Set V} (hK : IsCompact K) {R E T ν M origin a b q lower C B bound δ : ℝ}
    (hR : 0 ≤ R) (hKball : K ⊆ Metric.closedBall (0 : V) R) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (O : Finset WaveVector) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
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
      (periodicTerminalAnnularCutoffHigh M scale origin O F center (fun x => χ (chart.symm x)) u (chart y, τ))
    δ < |∫ τ in q..b, high τ| →
    ∃ g : ℝ → PhysicalPeriodicSource,
      OwnedHighConvectionSourceHitData hu scale origin q b lower bound δ high g ∧
      (∀ τ m, m.1.1 + m.2.1 ∉ O → physicalPeriodicSourceBasis.repr (g τ) m = 0) ∧
      ∃ g₀ : ℝ → PhysicalPeriodicSource, g = physicalAnnularOutputProjection O ∘ g₀ ∧
        ∀ τ ∈ Icc a b, AffineHighDerivativeSourceBundle scale (F τ) (center τ)
          (fun x => χ (chart.symm x) • complexPacketRealVelocity (Ψ (chart.symm x, τ)))
          {n | M < frequencyMagnitude n} (g₀ τ) := by
  apply hu.exists_cutoffAdjoint_owned_annularHighSource_firstCrossing_of_projectedBudget
    hK hR hKball hE O χ hχ hc hC hsourceBound hC scale hscale hq hlower F hFc hFic hframe hdet
    center hcenter corner hcore htime hmean w hw Ψ hΨ hrep _ hwi hwbudget hbound hbudget hδ
  intro τ _ g₀ _ hg
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_physicalAnnularOutputProjection_le O g₀) 2) (sq_nonneg _)).trans hg

#print axioms SolvesOn.exists_cutoffAdjoint_owned_annularHighSource_firstCrossing_of_projectedBudget
#print axioms SolvesOn.exists_cutoffAdjoint_owned_annularHighSource_firstCrossing

end NavierStokes
