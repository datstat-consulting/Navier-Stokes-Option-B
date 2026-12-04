import AffineCutoffEnergyLimit
import AffineCutoffGradientProduct

/-!
# Ancient rigidity from coherent affine Galerkin limits

The fixed-cutoff energy passage and the gradient identification use the
same weak tensor limits. Exhaustion supplies the metric energy inequality,
and the spatial slices of the product limits identify the distributional
gradient on the ancient orbit.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private noncomputable abbrev timeVolume (a b : ℝ) := (volume : Measure ℝ).restrict (Ioc a b)
private noncomputable abbrev rootVolume (a b : ℝ) := (timeVolume a b).prod (volume : Measure V)
private noncomputable abbrev cutoff (χ : Space → ℝ) (k : ℕ) := scaledCutoff (↑(k + 1) : ℝ) χ

private theorem exists_affineCutoffTraceOperator {χ : Space → ℝ} (hχ : Continuous χ)
    (hχb : ∀ x, |χ x| ≤ 1) :
    ∃ J : AffinePacketVectorL2 → Lp V 2 ((volume : Measure Space).restrict (tsupport χ)),
      Continuous J ∧ ∀ (q : AffinePacketVectorL2) (w : Space → Space),
        (∀ᵐ x ∂volume, q x = complexAffineVelocity (w (chart x))) →
        ∀ᵐ x ∂(volume : Measure Space).restrict (tsupport χ), chart (J q x) = χ x • w x := by
  let μ := (volume : Measure Space).restrict (tsupport χ)
  have hμ : μ ≤ volume := Measure.restrict_le_self
  let e := chart.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving (chart.symm : Space → V) volume volume :=
    MeasurePreserving.symm e (PiLp.volume_preserving_ofLp (Fin 3))
  let pull := Lp.compMeasurePreservingₗᵢ ℝ chart.symm he (E := C³) (p := 2)
  let coordinates : C³ →ₗ[ℝ] Space :=
    { toFun := fun z i => (z.ofLp i).re
      map_add' := fun z y => funext fun i => Complex.add_re (z.ofLp i) (y.ofLp i)
      map_smul' := fun a z => funext fun i => Complex.reCLM.map_smul a (z.ofLp i) }
  let re : C³ →L[ℝ] V := chart.symm.toContinuousLinearMap.comp coordinates.toContinuousLinearMap
  have hre (w : Space) : chart (re (complexAffineVelocity w)) = w := by
    rw [show re (complexAffineVelocity w) = chart.symm (fun i => Complex.re (w i : ℂ)) from rfl,
      ContinuousLinearEquiv.apply_symm_apply]
    exact funext fun i => Complex.ofReal_re (w i)
  let A (x : Space) := χ x • re
  have hA : AEStronglyMeasurable A μ := (hχ.smul continuous_const).aestronglyMeasurable
  have hnorm : ∀ᵐ x ∂μ, ‖A x‖ ≤ ‖re‖ := Eventually.of_forall fun x => by
    rw [show A x = χ x • re from rfl, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχb x)
  let P := pointwiseL2Operator A hA (norm_nonneg _) hnorm
  refine ⟨fun q => P (restrictL2 hμ (pull q)), P.continuous.comp ((continuous_restrictL2 hμ).comp pull.continuous), ?_⟩
  intro q w hw
  filter_upwards [coeFn_pointwiseL2Operator hA (norm_nonneg _) hnorm (restrictL2 hμ (pull q)),
    restrictL2_ae hμ (pull q), ae_mono hμ (Lp.coeFn_compMeasurePreserving q he),
    ae_mono hμ (he.quasiMeasurePreserving.ae hw)] with x hP hres hpull hx
  change chart (P (restrictL2 hμ (pull q)) x) = _
  rw [hP, hres]
  change pull q x = q (chart.symm x) at hpull
  rw [hpull, hx, ContinuousLinearEquiv.apply_symm_apply]
  change chart (χ x • re (complexAffineVelocity (w x))) = _
  rw [map_smul, hre]

set_option maxHeartbeats 1900000 in
/-- Signed cutoff balances and coherent velocity and gradient limits
    force a precompact ancient orbit to vanish. Uniform convergence of
    spatial snapshots supplies both spacetime and endpoint limits. -/
theorem ancient_zero_of_affine_galerkin_product_limits_of_signed_balances_of_spatial_slices
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν M D : ℝ} (hν : 0 < ν)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {snapshots : ℕ → ℝ → AffinePacketVectorL2} {u : ℝ → AffinePacketVectorL2}
    {W : Velocity} {g : Spacetime → SpatialGradientTensor}
    {F : ℝ → Space ≃L[ℝ] Space} {frame : ℕ → ℝ → Space ≃L[ℝ] Space}
    {w R : ℕ → Velocity} {B : ℝ → ℝ → ℝ}
    {localTensor : ∀ (s t : ℝ) (k : ℕ), Lp SpatialGradientTensor 2
      (affineCutoffCylinderMeasure (cutoff χ k) s t)}
    {sourceTensor : ∀ (s t : ℝ), t ≤ 0 → ∀ (k : ℕ), ℕ → Lp SpatialGradientTensor 2
      (affineCutoffCylinderMeasure (cutoff χ k) s t)}
    (hu : Continuous u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hsnapshots : ∀ n, Continuous (snapshots n))
    (hsnapshotLimit : ∀ k : ℕ, TendstoUniformlyOn snapshots u atTop (Icc (-(k : ℝ)) 0))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hWmeas : Measurable W)
    (hg : Measurable g)
    (hd : Measurable fun z : Spacetime =>
      ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
    (hwMeas : ∀ n, Measurable (w n))
    (hw : ∀ n t, t ≤ 0 → ContDiff ℝ ∞ (fun x : Space => w n (x, t)))
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hFM : ∀ n t, t ≤ 0 → ‖(frame n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(frame n t).symm.toContinuousLinearMap‖ ≤ M)
    (hInv : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n,
      ContinuousOn (fun r => (frame n r).symm.toContinuousLinearMap) (Icc s t))
    (hlimFc : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ContinuousOn (fun r => (F r).symm.toContinuousLinearMap) (Icc s t))
    (hframes : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s t,
      ‖(frame n r).toContinuousLinearMap - (F r).toContinuousLinearMap‖ < ε)
    (hsnapshotRep : ∀ n t, t ≤ 0 → ∀ᵐ x ∂volume,
      snapshots n t x = complexAffineVelocity (w n (chart x, t)))
    (hlocalTensor : ∀ s t k, s ≤ t → t ≤ 0 → ∀ᵐ z ∂affineCutoffCylinderMeasure (cutoff χ k) s t,
      localTensor s t k z = cutoff χ k z.1 • g z)
    (hsourceTensor : ∀ s t (ht : t ≤ 0) k n,
      (fun z => sourceTensor s t ht k n z) =ᵐ[affineCutoffCylinderMeasure (cutoff χ k) s t]
        fun z => cutoff χ k z.1 • spatialGradientTensor (spatialFDeriv (w n) z))
    (hweak : ∀ s t : ℝ, s ≤ t → ∀ (ht : t ≤ 0) k z,
      Tendsto (fun n => ⟪z, sourceTensor s t ht k n⟫_ℝ) atTop (𝓝 ⟪z, localTensor s t k⟫_ℝ))
    (hResidualWork : ∀ s t, s ≤ t → t ≤ 0 → ∀ k,
      Tendsto (fun n => ∫ r in s..t, ∫ x,
        cutoff χ k x ^ 2 * dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) atTop (𝓝 0))
    (hSigned : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) t + ν *
        (∫ r in s..t, ∫ x, cutoff χ k x ^ 2 * affineOneFormDissipation (frame n r) (w n) (x, r)) ≤
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) s +
        (∫ r in s..t, ∫ x, cutoff χ k x ^ 2 *
          dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) +
        (2 * (((↑(k + 1) : ℝ)⁻¹) * D)) * B s t) :
    ∀ t ≤ 0, u t = 0 := by
  have hL2 (s t : ℝ) (f : ℝ → AffinePacketVectorL2) (hf : Continuous f) : MemLp f 2 (timeVolume s t) := by
    letI : IsFiniteMeasure (timeVolume s t) := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s t) hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hC r (Ioc_subset_Icc_self hr))
  have huni (s t : ℝ) (ht : t ≤ 0) : TendstoUniformlyOn snapshots u atTop (Icc s t) := by
    obtain ⟨k, hk⟩ := exists_nat_ge (-s)
    exact (hsnapshotLimit k).mono fun _ hr => ⟨(neg_le_of_neg_le hk).trans hr.1, hr.2.trans ht⟩
  let physical (q : Velocity) (z : ℝ × V) := complexAffineVelocity (q (chart z.2, z.1))
  have hmeas (q : Velocity) (hq : Measurable q) : Measurable (physical q) := by
    have hc : Continuous complexAffineVelocity := (EuclideanSpace.equiv (Fin 3) ℂ).symm.continuous.comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
    exact hc.measurable.comp (hq.comp ((chart.continuous.measurable.comp measurable_snd).prodMk measurable_fst))
  have hproducts (s t : ℝ) (ht : t ≤ 0) :
      ∃ (v : ℕ → Lp C³ 2 (rootVolume s t)) (U : Lp C³ 2 (rootVolume s t)),
        (∀ n, (v n : ℝ × V → C³) =ᵐ[rootVolume s t] physical (w n)) ∧
        (U : ℝ × V → C³) =ᵐ[rootVolume s t] physical W ∧ Tendsto v atTop (𝓝 U) := by
    letI : IsFiniteMeasure (timeVolume s t) := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have htimes := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := s) (b := t))
    exact exists_productL2_limit_of_uniform_snapshots (htimes.mono fun _ hr => Ioc_subset_Icc_self hr)
      (fun n => hL2 s t _ (hsnapshots n)) (hL2 s t u hu)
      (fun n => (hmeas (w n) (hwMeas n)).aestronglyMeasurable) (hmeas W hWmeas).aestronglyMeasurable
      (fun n => htimes.mono fun r hr => hsnapshotRep n r (hr.2.trans ht))
      (htimes.mono fun r hr => hW r (hr.2.trans ht)) (huni s t ht)
  choose velocityProduct limitProduct hphysical hlimit hstrong using hproducts
  choose trace htraceCont htraceRep using fun k => exists_affineCutoffTraceOperator
    (contDiff_expandingCutoff hχ k).continuous (fun x => hχb ((↑(k + 1) : ℝ)⁻¹ • x))
  let endpoint (k : ℕ) (r : ℝ) := trace k (u r)
  have htraceLimit (k : ℕ) (r : ℝ) (hr : r ≤ 0) :
      Tendsto (fun n => affineCutoffSnapshotLp (contDiff_expandingCutoff hχ k).continuous
        (hasCompactSupport_expandingCutoff hχc k)
        (hw n r hr).continuous)
        atTop (𝓝 (endpoint k r)) := by
    refine ((htraceCont k).continuousAt.tendsto.comp ((huni r 0 le_rfl).tendsto_at ⟨le_rfl, hr⟩)).congr ?_
    intro n
    apply Lp.ext
    have hae := htraceRep k (snapshots n r) (fun x => w n (x, r)) (hsnapshotRep n r hr)
    have hcut : ∀ᵐ x ∂(volume : Measure Space).restrict (tsupport (cutoff χ k)),
        affineCutoffSnapshotLp (contDiff_expandingCutoff hχ k).continuous (hasCompactSupport_expandingCutoff hχc k)
          (hw n r hr).continuous x =
        chart.symm (cutoff χ k x • w n (x, r)) := by
      unfold affineCutoffSnapshotLp
      exact MemLp.coeFn_toLp _
    filter_upwards [hae, hcut] with x hx hcx
    change trace k (snapshots n r) x = _
    rw [hcx, ← hx, ContinuousLinearEquiv.symm_apply_apply]
  let density (z : Spacetime) := ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2
  let energy (t : ℝ) := ∫ x, affineOneFormEnergy (F t) (W (x, t))
  obtain ⟨c, C, hc, _, hpoint⟩ := exists_affineOneFormEnergy_bounds M
  have henergy (r : ℝ) (hr : r ≤ 0) : Integrable (fun x => affineOneFormEnergy (F r) (W (x, r))) volume :=
    (integrable_and_bounds_affineOneFormEnergy_of_snapshot (e := F r) (u := u r)
      (w := fun x => W (x, r)) hc.le (fun x => hpoint (F r) x (hframe r hr).1 (hframe r hr).2) (hW r hr)).1
  have hbalance (s t : ℝ) (hst : s ≤ t) (ht : t ≤ 0) :
      let μ := (volume : Measure Space).prod (timeVolume s t)
      Integrable density μ ∧ energy t + ν * (∫ z, density z ∂μ) ≤ energy s := by
    have hs := hst.trans ht
    refine integrable_and_affine_energy_balance_of_scaledCutoff_limits
      (a := s) (b := t) (F := F) (g := g) (D := D) (B := B s t)
      (w₀ := fun k => endpoint k s) (w₁ := fun k => endpoint k t) (G := localTensor s t)
      hν hχ.continuous hχb hχone (henergy s hs) (henergy t ht) hd
      (fun k => htraceRep k (u s) (fun x => W (x, s)) (hW s hs))
      (fun k => htraceRep k (u t) (fun x => W (x, t)) (hW t ht))
      (fun k => hlocalTensor s t k hst ht) ?_
    intro k
    exact affineCutoffEnergy_le_of_signed_balances_weak_gradient_limit_of_rep hst hν
      (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k)
      (fun n => (hw n s hs).continuous) (fun n => (hw n t ht).continuous)
      (sourceTensor s t ht k) (hsourceTensor s t ht k)
      (hInv s t hst ht) (fun n r hr => hFM n r (hr.2.trans ht))
      (fun r hr => (hframe r (hr.2.trans ht)).2) (hlimFc s t hst ht) (hframes s t hst ht)
      (htraceLimit k s hs) (htraceLimit k t ht)
      (hweak s t hst ht k) (hResidualWork s t hst ht k) (hSigned s t hst ht k)
  obtain ⟨G, hrow⟩ := exists_ancient_affineGradientRows_of_metric_dissipation
    (fun t ht => (hframe t ht).1) hg (fun s t hst ht => (hbalance s t hst ht).1)
  have hgrad : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (u t)) = Lp.toTemperedDistribution (G t i) := by
    apply ae_ancient_of_ae_finite_strips
    intro k
    let s := -(k : ℝ)
    have hs : s ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
    have hrowStrip := ae_mono
      (Measure.restrict_mono (Ioc_subset_Iic_self : Ioc s (0 : ℝ) ⊆ Iic 0) le_rfl) hrow
    have hframeStrip : ∀ᵐ r ∂timeVolume s 0, ‖(F r).toContinuousLinearMap‖ ≤ M :=
      (ae_restrict_mem measurableSet_Ioc).mono fun r hr => (hframe r hr.2).1
    have hwStrip (n : ℕ) : ∀ᵐ r ∂timeVolume s 0, ContDiff ℝ ∞ (fun x : Space => w n (x, r)) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun r hr => hw n r hr.2
    obtain ⟨Gstrip, hGstrip⟩ := exists_uncut_affineGradientRows_of_product_limits_of_spatial_slices
      hχ hχc hD hχb hχone hwStrip (hsourceTensor s 0 le_rfl)
      (hphysical s 0 le_rfl) (hstrong s 0 le_rfl)
      hframeStrip hg (hbalance s 0 hs le_rfl).1 (fun j => hlocalTensor s 0 j hs le_rfl)
      (hweak s 0 hs le_rfl)
    filter_upwards [hGstrip, hrowStrip, represents_productL2Slices (limitProduct s 0 le_rfl),
      Measure.ae_ae_of_ae_prod (hlimit s 0 le_rfl), ae_restrict_mem measurableSet_Ioc]
      with r hgr hr hrep hphys htime i
    have he : productL2Slices (limitProduct s 0 le_rfl) r = u r := by
      apply Lp.ext
      exact Filter.EventuallyEq.trans (Filter.EventuallyEq.trans hrep hphys)
        (Filter.EventuallyEq.symm (hW r htime.2))
    have hG : Gstrip r i = G r i :=
      Lp.ext (Filter.EventuallyEq.trans (hgr i).2 (Filter.EventuallyEq.symm (hr i)))
    exact he ▸ hG ▸ (hgr i).1
  exact ancient_zero_of_affine_metric_energy hν hframe hu.measurable hcompact hW hgrad hrow hbalance

set_option maxHeartbeats 950000 in
/-- Smooth approximants give the signed-balance rigidity statement with
    the classical cutoff gradient representative. -/
theorem ancient_zero_of_affine_galerkin_product_limits_of_signed_balances
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν M D : ℝ} (hν : 0 < ν)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {snapshots : ℕ → ℝ → AffinePacketVectorL2} {u : ℝ → AffinePacketVectorL2}
    {W : Velocity} {g : Spacetime → SpatialGradientTensor}
    {F : ℝ → Space ≃L[ℝ] Space} {frame : ℕ → ℝ → Space ≃L[ℝ] Space}
    {w R : ℕ → Velocity} {B : ℝ → ℝ → ℝ}
    {localTensor : ∀ (s t : ℝ) (k : ℕ), Lp SpatialGradientTensor 2
      (affineCutoffCylinderMeasure (cutoff χ k) s t)}
    (hu : Continuous u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hsnapshots : ∀ n, Continuous (snapshots n))
    (hsnapshotLimit : ∀ k : ℕ, TendstoUniformlyOn snapshots u atTop (Icc (-(k : ℝ)) 0))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hWmeas : Measurable W)
    (hg : Measurable g)
    (hd : Measurable fun z : Spacetime =>
      ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
    (hw : ∀ n, ContDiff ℝ ∞ (w n))
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hFM : ∀ n t, t ≤ 0 → ‖(frame n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(frame n t).symm.toContinuousLinearMap‖ ≤ M)
    (hInv : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n,
      ContinuousOn (fun r => (frame n r).symm.toContinuousLinearMap) (Icc s t))
    (hlimFc : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ContinuousOn (fun r => (F r).symm.toContinuousLinearMap) (Icc s t))
    (hframes : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s t,
      ‖(frame n r).toContinuousLinearMap - (F r).toContinuousLinearMap‖ < ε)
    (hsnapshotRep : ∀ n t, t ≤ 0 → ∀ᵐ x ∂volume,
      snapshots n t x = complexAffineVelocity (w n (chart x, t)))
    (hlocalTensor : ∀ s t k, s ≤ t → t ≤ 0 → ∀ᵐ z ∂affineCutoffCylinderMeasure (cutoff χ k) s t,
      localTensor s t k z = cutoff χ k z.1 • g z)
    (hweak : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k z, Tendsto (fun n => ⟪z, affineCutoffGradientLp
        (contDiff_expandingCutoff hχ k).continuous (hasCompactSupport_expandingCutoff hχc k)
        (hw n) s t⟫_ℝ) atTop (𝓝 ⟪z, localTensor s t k⟫_ℝ))
    (hResidualWork : ∀ s t, s ≤ t → t ≤ 0 → ∀ k,
      Tendsto (fun n => ∫ r in s..t, ∫ x,
        cutoff χ k x ^ 2 * dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) atTop (𝓝 0))
    (hSigned : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) t + ν *
        (∫ r in s..t, ∫ x, cutoff χ k x ^ 2 * affineOneFormDissipation (frame n r) (w n) (x, r)) ≤
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) s +
        (∫ r in s..t, ∫ x, cutoff χ k x ^ 2 *
          dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) +
        (2 * (((↑(k + 1) : ℝ)⁻¹) * D)) * B s t) :
    ∀ t ≤ 0, u t = 0 :=
  ancient_zero_of_affine_galerkin_product_limits_of_signed_balances_of_spatial_slices hχ hχc hν hD hχb hχone
    hu hcompact hsnapshots hsnapshotLimit hW hWmeas hg hd
    (fun n => (hw n).continuous.measurable) (fun n _ _ => (hw n).comp (contDiff_id.prodMk contDiff_const))
    hframe hFM hInv hlimFc hframes hsnapshotRep hlocalTensor
    (fun s t _ k n => ae_affineCutoffGradientLp_eq (contDiff_expandingCutoff hχ k).continuous
      (hasCompactSupport_expandingCutoff hχc k) (hw n) s t)
    hweak hResidualWork hSigned

set_option maxHeartbeats 1400000 in
/-- The smooth forced equation supplies the signed balances for the
    physical residual-work version of the Galerkin limit. -/
theorem ancient_zero_of_affine_galerkin_product_limits_of_residualWork
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν γ M D : ℝ} (hν : 0 < ν)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {snapshots : ℕ → ℝ → AffinePacketVectorL2} {u : ℝ → AffinePacketVectorL2}
    {W : Velocity} {g : Spacetime → SpatialGradientTensor}
    {F : ℝ → Space ≃L[ℝ] Space} {frame : ℕ → ℝ → Space ≃L[ℝ] Space}
    {frameDerivative : ℕ → ℝ → Space →L[ℝ] Space}
    {w v R : ℕ → Velocity} {p : ℕ → Pressure} {B : ℝ → ℝ → ℝ}
    {localTensor : ∀ (s t : ℝ) (k : ℕ), Lp SpatialGradientTensor 2
      (affineCutoffCylinderMeasure (cutoff χ k) s t)}
    (hu : Continuous u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hsnapshots : ∀ n, Continuous (snapshots n))
    (hsnapshotLimit : ∀ k : ℕ, TendstoUniformlyOn snapshots u atTop (Icc (-(k : ℝ)) 0))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hWmeas : Measurable W)
    (hg : Measurable g)
    (hd : Measurable fun z : Spacetime =>
      ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hp : ∀ n, ContDiff ℝ ∞ (p n)) (hR : ∀ n, Continuous (R n))
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hFM : ∀ n t, t ≤ 0 → ‖(frame n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(frame n t).symm.toContinuousLinearMap‖ ≤ M)
    (hF : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n r, r ∈ Icc s t →
      HasDerivWithinAt (fun q => (frame n q).toContinuousLinearMap) (frameDerivative n r) (Icc s t) r)
    (hlimFc : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ContinuousOn (fun r => (F r).symm.toContinuousLinearMap) (Icc s t))
    (hframes : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s t,
      ‖(frame n r).toContinuousLinearMap - (F r).toContinuousLinearMap‖ < ε)
    (hdiv : ∀ n t, t ≤ 0 → ∀ x, spatialDivergence (fun y => v n (y, t)) x = 0)
    (hsharp : ∀ n t, t ≤ 0 → ∀ x,
      spatialDivergence (fun y => affineSharp (frame n t) (w n (y, t))) x = 0)
    (hEq : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n r, r ∈ Icc s t → ∀ x,
      HasDerivWithinAt (fun q => w n (x, q))
        (spatialTranspose (frameDerivative n r)
          (spatialTranspose (frame n r).symm.toContinuousLinearMap (w n (x, r))) +
          (ν • affineDiffusion (frame n r) (w n) (x, r) - spatialFDeriv (w n) (x, r) (v n (x, r)) -
            γ • spatialPressureGradient (p n) (x, r) + R n (x, r))) (Icc s t) r)
    (hsnapshotRep : ∀ n t, t ≤ 0 → ∀ᵐ x ∂volume,
      snapshots n t x = complexAffineVelocity (w n (chart x, t)))
    (hlocalTensor : ∀ s t k, s ≤ t → t ≤ 0 → ∀ᵐ z ∂affineCutoffCylinderMeasure (cutoff χ k) s t,
      localTensor s t k z = cutoff χ k z.1 • g z)
    (hweak : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k z, Tendsto (fun n => ⟪z, affineCutoffGradientLp
        (contDiff_expandingCutoff hχ k).continuous (hasCompactSupport_expandingCutoff hχc k)
        (hw n) s t⟫_ℝ) atTop (𝓝 ⟪z, localTensor s t k⟫_ℝ))
    (hResidualWork : ∀ s t, s ≤ t → t ≤ 0 → ∀ k,
      Tendsto (fun n => ∫ r in s..t, ∫ x,
        cutoff χ k x ^ 2 * dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) atTop (𝓝 0))
    (hboundary : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      (∫ r in s..t, ∫ x, affineCutoffBoundaryWork (cutoff χ k) (frame n) (w n) (v n) (p n) ν γ (x, r)) ≤
        (2 * (((↑(k + 1) : ℝ)⁻¹) * D)) * B s t) :
    ∀ t ≤ 0, u t = 0 := by
  refine ancient_zero_of_affine_galerkin_product_limits_of_signed_balances (B := B) hχ hχc
    hν hD hχb hχone hu hcompact hsnapshots hsnapshotLimit hW hWmeas hg hd hw hframe hFM
    (fun s t hst ht n r hr => (affineFrame_symm_hasDerivWithinAt (hF s t hst ht n r hr)).continuousWithinAt)
    hlimFc hframes hsnapshotRep hlocalTensor hweak hResidualWork ?_
  intro s t hst ht k
  filter_upwards [hboundary s t hst ht k] with n hn
  have h := affineCutoffEnergy_balance hst (contDiff_expandingCutoff hχ k)
    (hasCompactSupport_expandingCutoff hχc k) (hw n) (hv n) (hp n) (hR n)
    (hF s t hst ht n) (fun r hr => hdiv n r (hr.2.trans ht))
    (fun r hr => hsharp n r (hr.2.trans ht)) (hEq s t hst ht n)
  linarith [h, hn]

set_option maxHeartbeats 1100000 in
/-- Sobolev residual control supplies the physical cutoff work required
    by the coherent Galerkin limit. -/
theorem ancient_zero_of_affine_galerkin_product_limits
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν γ M D : ℝ} (hν : 0 < ν)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {snapshots : ℕ → ℝ → AffinePacketVectorL2} {u : ℝ → AffinePacketVectorL2}
    {W : Velocity} {g : Spacetime → SpatialGradientTensor}
    {F : ℝ → Space ≃L[ℝ] Space} {frame : ℕ → ℝ → Space ≃L[ℝ] Space}
    {frameDerivative : ℕ → ℝ → Space →L[ℝ] Space}
    {w v R : ℕ → Velocity} {p : ℕ → Pressure} {B : ℝ → ℝ → ℝ}
    {localTensor : ∀ (s t : ℝ) (k : ℕ), Lp SpatialGradientTensor 2
      (affineCutoffCylinderMeasure (cutoff χ k) s t)}
    (hu : Continuous u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hsnapshots : ∀ n, Continuous (snapshots n))
    (hsnapshotLimit : ∀ k : ℕ, TendstoUniformlyOn snapshots u atTop (Icc (-(k : ℝ)) 0))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hWmeas : Measurable W)
    (hg : Measurable g)
    (hd : Measurable fun z : Spacetime =>
      ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hp : ∀ n, ContDiff ℝ ∞ (p n)) (hR : ∀ n, Continuous (R n))
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hFM : ∀ n t, t ≤ 0 → ‖(frame n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(frame n t).symm.toContinuousLinearMap‖ ≤ M)
    (hF : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n r, r ∈ Icc s t →
      HasDerivWithinAt (fun q => (frame n q).toContinuousLinearMap) (frameDerivative n r) (Icc s t) r)
    (hlimFc : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ContinuousOn (fun r => (F r).symm.toContinuousLinearMap) (Icc s t))
    (hframes : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s t,
      ‖(frame n r).toContinuousLinearMap - (F r).toContinuousLinearMap‖ < ε)
    (hdiv : ∀ n t, t ≤ 0 → ∀ x, spatialDivergence (fun y => v n (y, t)) x = 0)
    (hsharp : ∀ n t, t ≤ 0 → ∀ x,
      spatialDivergence (fun y => affineSharp (frame n t) (w n (y, t))) x = 0)
    (hEq : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n r, r ∈ Icc s t → ∀ x,
      HasDerivWithinAt (fun q => w n (x, q))
        (spatialTranspose (frameDerivative n r)
          (spatialTranspose (frame n r).symm.toContinuousLinearMap (w n (x, r))) +
          (ν • affineDiffusion (frame n r) (w n) (x, r) - spatialFDeriv (w n) (x, r) (v n (x, r)) -
            γ • spatialPressureGradient (p n) (x, r) + R n (x, r))) (Icc s t) r)
    (hsnapshotRep : ∀ n t, t ≤ 0 → ∀ᵐ x ∂volume,
      snapshots n t x = complexAffineVelocity (w n (chart x, t)))
    (hlocalTensor : ∀ s t k, s ≤ t → t ≤ 0 → ∀ᵐ z ∂affineCutoffCylinderMeasure (cutoff χ k) s t,
      localTensor s t k z = cutoff χ k z.1 • g z)
    (hweak : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k z, Tendsto (fun n => ⟪z, affineCutoffGradientLp
        (contDiff_expandingCutoff hχ k).continuous (hasCompactSupport_expandingCutoff hχc k)
        (hw n) s t⟫_ℝ) atTop (𝓝 ⟪z, localTensor s t k⟫_ℝ))
    (hSobolev : ∀ s t, s ≤ t → t ≤ 0 → ∀ k, AffineCutoffSobolevControl (cutoff χ k) s t w R)
    (hboundary : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      (∫ r in s..t, ∫ x, affineCutoffBoundaryWork (cutoff χ k) (frame n) (w n) (v n) (p n) ν γ (x, r)) ≤
        (2 * (((↑(k + 1) : ℝ)⁻¹) * D)) * B s t) :
    ∀ t ≤ 0, u t = 0 := by
  refine ancient_zero_of_affine_galerkin_product_limits_of_residualWork hχ hχc hν hD hχb hχone
    hu hcompact hsnapshots hsnapshotLimit hW hWmeas hg hd hw hv hp hR hframe hFM hF hlimFc hframes
    hdiv hsharp hEq hsnapshotRep hlocalTensor hweak ?_ hboundary
  intro s t hst ht k
  exact (hSobolev s t hst ht k).tendsto_residualWork_zero (contDiff_expandingCutoff hχ k)
    (hasCompactSupport_expandingCutoff hχc k) hst ((norm_nonneg _).trans (hFM 0 t ht).2)
    (fun n r hr => (affineFrame_symm_hasDerivWithinAt (hF s t hst ht n r hr)).continuousWithinAt)
    (fun n r hr => (hFM n r (hr.2.trans ht)).2)

end NavierStokes
