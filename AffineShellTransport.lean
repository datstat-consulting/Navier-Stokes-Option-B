import AffineShellDiffusion
import AffineCutoffDriftResidual

/-!
# Transport at the spatial cutoff shell

The drift commutator multiplies the physical velocity by the derivative
of the cutoff in the drift direction. The coefficient and its norm bound
only use the drift on the cutoff shell.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp

private theorem velocityScalarTower : IsScalarTower ℝ ℂ C³ :=
  IsScalarTower.restrictScalars ℝ ℂ C³

private noncomputable abbrev snapshot := @negativeBesselSnapshotCLM C³ _ _ _ velocityScalarTower
private noncomputable abbrev basisDirection := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem hasCompactSupport_dilatedCutoffDerivative (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ) (d : V) :
    HasCompactSupport (⇑(∂ₛ d (dilatedRealSpatialCutoff χ R hR.ne') : 𝓢(V, ℝ))) := by
  apply (isCompact_affineCutoffShell R).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl)
  intro x hx
  by_contra hxs
  exact hx (dilatedRealSpatialCutoff_derivatives_zero χ hR hplateau houter d x hxs).1

/-- The real Schwartz coefficient `b · ∇χ_R`, formed from spatial slices of the drift. -/
noncomputable def affineShellTransportCoefficient (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ)
    (b : V → V) (hb : ContDiff ℝ ∞ b) : 𝓢(V, ℝ) :=
  ∑ i : Fin 3,
    let a : 𝓢(V, ℝ) := ∂ₛ (basisDirection i) (dilatedRealSpatialCutoff χ R hR.ne')
    schwartzCutoffDrift a (a.smooth ⊤)
      (hasCompactSupport_dilatedCutoffDerivative χ hR hplateau houter (basisDirection i)) b hb i

theorem affineShellTransportCoefficient_apply (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ)
    (b : V → V) (hb : ContDiff ℝ ∞ b) (x : V) :
    affineShellTransportCoefficient χ hR hplateau houter b hb x =
      fderiv ℝ (dilatedRealSpatialCutoff χ R hR.ne') x (b x) := by
  let χR := dilatedRealSpatialCutoff χ R hR.ne'
  rw [affineShellTransportCoefficient, SchwartzMap.sum_apply]
  calc
    _ = ∑ i : Fin 3, b x i • fderiv ℝ χR x (basisDirection i) := by
      apply Finset.sum_congr rfl
      intro i _
      change (∂ₛ (basisDirection i) χR) x * b x i = _
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, mul_comm]
    _ = _ := by
      simp_rw [← map_smul]
      rw [← map_sum]
      congr 1
      simpa only [basisDirection, EuclideanSpace.basisFun_repr] using basisDirection.sum_repr (b x)

private theorem smoothShellDriftSlice {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y × V → V} (hb : ContDiff ℝ ∞ b) (y : Y) : ContDiff ℝ ∞ (fun x => b (y, x)) :=
  hb.comp (contDiff_const.prodMk contDiff_id)

theorem continuous_affineShellTransportCoefficient {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {τ : X → Y} (hτ : Continuous τ)
    (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ)
    {b : Y × V → V} (hb : ContDiff ℝ ∞ b) :
    Continuous fun t => affineShellTransportCoefficient χ hR hplateau houter
      (fun x => b (τ t, x)) (smoothShellDriftSlice hb (τ t)) := by
  apply continuous_finset_sum
  intro i _
  let a : 𝓢(V, ℝ) := ∂ₛ (basisDirection i) (dilatedRealSpatialCutoff χ R hR.ne')
  exact (continuous_apply i).comp (continuous_schwartzCutoffDrift hτ a (a.smooth ⊤)
    (hasCompactSupport_dilatedCutoffDerivative χ hR hplateau houter (basisDirection i)) hb)

/-- The cutoff commutator of directional transport is exactly multiplication by `b · ∇χ_R`. -/
theorem affineShellTransportCoefficient_commutator_apply (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ)
    (b : V → V) (hb : ContDiff ℝ ∞ b) (f : 𝓢(V, C³)) (x : V) :
    let χR := dilatedRealSpatialCutoff χ R hR.ne'
    fderiv ℝ (schwartzCoefficientMul χR f) x (b x) - χR x • fderiv ℝ f x (b x) =
      schwartzCoefficientMul (affineShellTransportCoefficient χ hR hplateau houter b hb) f x := by
  intro χR
  simp only [schwartzCoefficientMul_apply, affineShellTransportCoefficient_apply]
  rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv, lineDerivOp_schwartzCoefficientMul]
  simp only [χR, SchwartzMap.add_apply, schwartzCoefficientMul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    add_sub_cancel_left]

/-- The transport part of the shell source in a negative Fourier Sobolev coordinate. -/
noncomputable def affineShellTransportResidual (σ : ℝ) (hσ : 0 ≤ σ)
    (a : 𝓢(V, ℝ)) (u : Packet) : Packet :=
  snapshot σ hσ (schwartzRealL2Multiplier a u)

theorem affineShellTransportResidual_schwartz (σ : ℝ) (hσ : 0 ≤ σ)
    (a : 𝓢(V, ℝ)) (f : 𝓢(V, C³)) :
    affineShellTransportResidual σ hσ a (f.toLp 2 vol) =
      negativeBesselSnapshot σ hσ ((schwartzCoefficientMul a f).toLp 2 vol) := by
  rw [affineShellTransportResidual, schwartzRealL2Multiplier_schwartz]
  rfl

/-- Only the values of the drift and velocity on the shell enter the transport estimate. -/
theorem norm_affineShellTransportResidual_le {σ : ℝ} (hσ : 0 ≤ σ)
    (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ)
    (b : V → V) (hb : ContDiff ℝ ∞ b) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ x ∈ affineCutoffShell R, ‖b x‖ ≤ D) (u : Packet) :
    ‖affineShellTransportResidual σ hσ (affineShellTransportCoefficient χ hR hplateau houter b hb) u‖ ≤
      R⁻¹ * SchwartzMap.seminorm ℝ 0 1 χ * D * ‖cutoffL2 (measurableSet_affineCutoffShell R) u‖ := by
  let a := affineShellTransportCoefficient χ hR hplateau houter b hb
  have hzero (x : V) (hx : x ∉ affineCutoffShell R) : a x = 0 := by
    rw [affineShellTransportCoefficient_apply, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact (dilatedRealSpatialCutoff_derivatives_zero χ hR hplateau houter (b x) x hx).1
  let C := R⁻¹ * SchwartzMap.seminorm ℝ 0 1 χ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have habs (x : V) : |a x| ≤ C * D := by
    by_cases hx : x ∈ affineCutoffShell R
    · rw [affineShellTransportCoefficient_apply, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact (abs_dilatedRealSpatialCutoff_lineDeriv_le χ hR (b x) x).trans
        (mul_le_mul_of_nonneg_left (hbound x hx) hC)
    · rw [hzero x hx, abs_zero]
      exact mul_nonneg hC hD
  have hsnap : ‖snapshot σ hσ (schwartzRealL2Multiplier a u)‖ ≤ ‖schwartzRealL2Multiplier a u‖ := by
    simpa only [one_mul] using (snapshot σ hσ).le_of_opNorm_le
      (@norm_negativeBesselSnapshotCLM_le_one C³ _ _ _ velocityScalarTower σ hσ) (schwartzRealL2Multiplier a u)
  exact hsnap.trans (norm_schwartzRealL2Multiplier_le_of_zero_off a (measurableSet_affineCutoffShell R)
    hzero (mul_nonneg hC hD) habs u)

/-- A bound on `‖b‖ / R` on the shell suffices for the transport part of the source. -/
theorem norm_affineShellTransportResidual_le_of_normalized_drift {σ : ℝ} (hσ : 0 ≤ σ)
    (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ)
    (b : V → V) (hb : ContDiff ℝ ∞ b) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ x ∈ affineCutoffShell R, ‖b x‖ ≤ R * D) (u : Packet) :
    ‖affineShellTransportResidual σ hσ (affineShellTransportCoefficient χ hR hplateau houter b hb) u‖ ≤
      SchwartzMap.seminorm ℝ 0 1 χ * D * ‖cutoffL2 (measurableSet_affineCutoffShell R) u‖ := by
  refine (norm_affineShellTransportResidual_le hσ χ hR hplateau houter b hb
    (mul_nonneg hR.le hD) hbound u).trans_eq ?_
  have heq : R⁻¹ * SchwartzMap.seminorm ℝ 0 1 χ * (R * D) =
      SchwartzMap.seminorm ℝ 0 1 χ * D := by
    calc
      _ = (R⁻¹ * R) * (SchwartzMap.seminorm ℝ 0 1 χ * D) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hR.ne', one_mul]
  rw [heq]

/-- Translation and linear motion of the chart give a radius-independent bound on normalized drift. -/
theorem norm_affineDrift_le_on_cutoffShell {R : ℝ} (hR : 1 ≤ R)
    (c : V) (B : V →L[ℝ] V) {x : V} (hx : x ∈ affineCutoffShell R) :
    ‖c + B x‖ ≤ R * (‖c‖ + 2 * ‖B‖) := by
  have hx₂ : ‖x‖ ≤ 2 * R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
  calc
    _ ≤ ‖c‖ + ‖B x‖ := norm_add_le _ _
    _ ≤ ‖c‖ + ‖B‖ * (2 * R) := add_le_add le_rfl ((B.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx₂ (norm_nonneg _)))
    _ ≤ R * ‖c‖ + ‖B‖ * (2 * R) :=
      add_le_add (le_mul_of_one_le_left (norm_nonneg c) hR) le_rfl
    _ = _ := by ring

set_option maxHeartbeats 750000 in
set_option maxRecDepth 2300 in
/-- The combined diffusion and transport source passes through the moving projected mask
    and outer annular operator with a bound by the time norm of the velocity on the shell. -/
theorem memLp_eLpNorm_annularShellResidual_le
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : Measure X} {p : ℝ≥0∞} {σ : ℝ} (hσ : 1 ≤ σ)
    {A : X → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun t => (A t).toContinuousLinearMap)
    (hAi : Continuous fun t => (A t).symm.toContinuousLinearMap)
    {L I : ℝ} (hL : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
    (hI : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
    {G : X → C³ ≃L[ℂ] C³} (hG : Continuous fun t => (G t).toContinuousLinearMap)
    (hGi : Continuous fun t => (G t).symm.toContinuousLinearMap)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (m : ℕ)
    (U : Packet →L[ℝ] Packet) {N : ℝ} (hN : 0 ≤ N)
    (hQ : ∀ᵐ t ∂μ, ‖movingProjectedNegativeBesselAntiWick ψ hψ σ (zero_le_one.trans hσ)
      (A t) (hdet t) (G t) m‖ ≤ N)
    (ν : ℝ) (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ)
    {τ : X → Y} (hτ : Continuous τ) {b : Y × V → V} (hb : ContDiff ℝ ∞ b)
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ᵐ t ∂μ, ∀ x ∈ affineCutoffShell R, ‖b (τ t, x)‖ ≤ R * D)
    {u : X → Packet} (hu : AEStronglyMeasurable u μ) :
    let w (t : X) := cutoffL2 (measurableSet_affineCutoffShell R) (u t)
    let a (t : X) := affineShellTransportCoefficient χ hR hplateau houter
      (fun x => b (τ t, x)) (smoothShellDriftSlice hb (τ t))
    let Q (t : X) := movingProjectedNegativeBesselAntiWick ψ hψ σ (zero_le_one.trans hσ) (A t) (hdet t) (G t) m
    let F (t : X) := U (Q t (affineShellDiffusionResidual σ hσ (A t) ν (dilatedRealSpatialCutoff χ R hR.ne') (u t) +
      affineShellTransportResidual σ (zero_le_one.trans hσ) (a t) (u t)))
    let Cdiff := 3 * |ν| * I ^ 2 * (2 * (3 * (2 * Real.pi)) * (R⁻¹ * SchwartzMap.seminorm ℝ 0 1 χ) +
      R⁻¹ ^ 2 * SchwartzMap.seminorm ℝ 0 2 χ)
    let Ctr := SchwartzMap.seminorm ℝ 0 1 χ * D
    MemLp w p μ → MemLp F p μ ∧ eLpNorm F p μ ≤ ENNReal.ofReal (‖U‖ * N * (Cdiff + Ctr)) * eLpNorm w p μ := by
  intro w a Q F Cdiff Ctr hw
  let χR := dilatedRealSpatialCutoff χ R hR.ne'
  let T (q : X × Packet) := affineShellTransportResidual σ (zero_le_one.trans hσ) (a q.1) q.2
  let S (q : X × Packet) := affineShellDiffusionResidual σ hσ (A q.1) ν χR q.2 + T q
  have ha : Continuous a := continuous_affineShellTransportCoefficient hτ χ hR hplateau houter hb
  have hT : Continuous T := (snapshot σ (zero_le_one.trans hσ)).continuous.comp
    ((continuous_schwartzRealL2Multiplier (ha.comp continuous_fst)).clm_apply continuous_snd)
  have hS : Continuous S := (continuous_affineShellDiffusionResidual
    (A := fun q : X × Packet => A q.1) hσ (hAi.comp continuous_fst) ν χR continuous_snd).add hT
  have hproj : Continuous fun q : X × Packet => Q q.1 (S q) :=
    continuous_movingProjectedNegativeBesselAntiWick_apply ψ hψ (zero_le_one.trans hσ)
      (A := fun q : X × Packet => A q.1) (fun q => hdet q.1)
      (hA.comp continuous_fst) (hAi.comp continuous_fst) (fun q => hL q.1) (fun q => hI q.1)
      (D := fun q : X × Packet => G q.1) (hG.comp continuous_fst) (hGi.comp continuous_fst) m hS
  have hH : Continuous fun q : X × Packet => U (Q q.1 (S q)) := U.continuous.comp hproj
  have hpair : AEStronglyMeasurable (fun t : X => (t, u t)) μ :=
    (aestronglyMeasurable_id (μ := μ)).prodMk hu
  have hF : AEStronglyMeasurable F μ := by
    have hcomp := hH.comp_aestronglyMeasurable hpair
    simpa only [F, S, T, χR, Function.comp_def] using hcomp
  let C := ‖U‖ * N * (Cdiff + Ctr)
  have hC : 0 ≤ C := by dsimp [C, Cdiff, Ctr]; positivity
  have hle : ∀ᵐ t ∂μ, ‖F t‖ ≤ ‖(C • w) t‖ := by
    filter_upwards [hQ, hbound] with t ht hd
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
    let r := S (t, u t)
    have hsq : ‖(A t).symm.toContinuousLinearMap‖ ^ 2 ≤ I ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hI t) 2
    have hdiff : ‖affineShellDiffusionResidual σ hσ (A t) ν χR (u t)‖ ≤ Cdiff * ‖w t‖ := by
      refine (norm_dilatedAffineShellDiffusionResidual_le hσ (A t) ν χ hR (u t) hplateau houter).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)) (norm_nonneg _)
    have htr : ‖T (t, u t)‖ ≤ Ctr * ‖w t‖ := norm_affineShellTransportResidual_le_of_normalized_drift
      (zero_le_one.trans hσ) χ hR hplateau houter _ (smoothShellDriftSlice hb (τ t)) hD hd (u t)
    have hr : ‖r‖ ≤ (Cdiff + Ctr) * ‖w t‖ := by
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add hdiff htr)
    change ‖U (Q t r)‖ ≤ C * ‖w t‖
    calc
      _ ≤ ‖U‖ * (N * ‖r‖) := (U.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((Q t).le_of_opNorm_le ht r) (norm_nonneg _))
      _ ≤ ‖U‖ * (N * ((Cdiff + Ctr) * ‖w t‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hN) (norm_nonneg _)
      _ = _ := by dsimp only [C]; simp only [mul_assoc]
  refine ⟨(hw.const_smul C).of_le hF hle, ?_⟩
  have h := eLpNorm_mono_ae (p := p) hle
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC] at h

theorem norm_cutoffL2_affineCutoffShell_le_exterior (R : ℝ) (u : Packet) :
    ‖cutoffL2 (measurableSet_affineCutoffShell R) u‖ ≤
      ‖cutoffL2 (Metric.isOpen_ball.measurableSet.compl : MeasurableSet (Metric.ball (0 : V) R)ᶜ) u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ae_cutoffL2_eq (measurableSet_affineCutoffShell R) u,
    ae_cutoffL2_eq (Metric.isOpen_ball.measurableSet.compl : MeasurableSet (Metric.ball (0 : V) R)ᶜ) u]
    with x hx hy
  rw [hx, hy]
  by_cases hs : x ∈ affineCutoffShell R
  · have hcomp : x ∈ (Metric.ball (0 : V) R)ᶜ := hs.2
    rw [indicator_of_mem hs, indicator_of_mem hcomp]
  · rw [indicator_of_notMem hs, norm_zero]
    exact norm_nonneg _

/-- On a finite time strip the `L²` exterior tail controls the `L^(4/3)` shell norm. -/
theorem memLp_eLpNorm_cutoffShell_fourThirds_le_of_exterior
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (R : ℝ) {u : X → Packet} (hu : AEStronglyMeasurable u μ) :
    let exterior (t : X) := cutoffL2
      (Metric.isOpen_ball.measurableSet.compl : MeasurableSet (Metric.ball (0 : V) R)ᶜ) (u t)
    let shell (t : X) := cutoffL2 (measurableSet_affineCutoffShell R) (u t)
    MemLp exterior 2 μ →
      MemLp shell (4 / 3) μ ∧ eLpNorm shell (4 / 3) μ ≤ eLpNorm exterior 2 μ * μ univ ^ (1 / 4 : ℝ) := by
  intro exterior shell hExt
  have hp : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  have hsm : AEStronglyMeasurable shell μ :=
    (continuous_cutoffL2 (measurableSet_affineCutoffShell R)).comp_aestronglyMeasurable hu
  have hnorm : ∀ᵐ t ∂μ, ‖shell t‖ ≤ ‖exterior t‖ := .of_forall fun t =>
    norm_cutoffL2_affineCutoffShell_le_exterior R (u t)
  have htime := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hExt.aestronglyMeasurable
  have hpower : 1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  rw [hpower] at htime
  exact ⟨(hExt.mono_exponent hp).of_le hsm hnorm,
    (eLpNorm_mono_ae (p := (4 / 3 : ℝ≥0∞)) hnorm).trans htime⟩

end NavierStokes
