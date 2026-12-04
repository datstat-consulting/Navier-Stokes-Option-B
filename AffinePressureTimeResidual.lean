import AffinePressureExterior
import AffineBesselDirection
import GradientPlancherel
import L2ProductSlices

/-!
# The exterior pressure residual in the time norm

The exterior pressure is normalized by the velocity and spatial scaling,
then pulled back as a covector. On a fixed spatial cutoff its affine-jet
remainder tends to zero in the negative Sobolev coordinate of the momentum
equation.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance pressureTimeScalarTower : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private noncomputable abbrev pressureTimeChart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem cellEnergy_center_eq {v : Space → Space} (hv : Continuous v) (hp : PeriodicField v)
    (c : Space) : cellEnergy c v = cellEnergy 0 v := by
  have hsplit (a : Space) : cellEnergy a v = ∑ i : Fin 3, cellIntegral a (fun z => (v z i) ^ 2) :=
    cellIntegral_sum a _ fun i => ((continuous_apply i).comp hv).pow 2
  rw [hsplit c, hsplit 0]
  apply Finset.sum_congr rfl
  intro i _
  let f (z : Space) : ℂ := v z i
  have hf : Continuous f := Complex.ofRealCLM.continuous.comp ((continuous_apply i).comp hv)
  have hfper (z : Space) (j : Fin 3) : f (z + basis j) = f z := congrArg (fun w : Space => (w i : ℂ)) (hp z j)
  simpa only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (periodicFourierCoeff_hasSum_sq hf hfper c).unique (periodicFourierCoeff_hasSum_sq hf hfper 0)

private noncomputable def affineExteriorPressureGradientJet (i j k : Fin 3) (R : ℝ)
    (c : Space) (A : Space ≃L[ℝ] Space) (v : Space → Space) (x : V) : ℝ :=
  let G := affineExteriorPressureGradient i j k (R ^ 2) c A R (fun z => v z j * v z i)
  G x - G 0 - fderiv ℝ G 0 x

/-- The affine-covector pressure force after subtraction of the exterior jet. -/
noncomputable def affineExteriorPressureResidual (R : ℝ) (c : Space)
    (A : Space ≃L[ℝ] Space) (v : Space → Space) (x : V) : C³ :=
  complexAffineVelocity (spatialTranspose A.toContinuousLinearMap
    (fun k => ∑ a : Fin 3 × Fin 3, affineExteriorPressureGradientJet a.1 a.2 k R c A v x))

private theorem continuous_complexAffineVelocity : Continuous complexAffineVelocity :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

private theorem norm_complexAffineVelocity_le (v : Space) :
    ‖complexAffineVelocity v‖ ≤ 3 * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ i : Fin 3, ‖v i‖ ^ 2 := by
      simp only [complexAffineVelocity, WithLp.ofLp_toLp, Complex.norm_real]
    _ ≤ ∑ _ : Fin 3, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = 3 * ‖v‖ ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by nlinarith [sq_nonneg ‖v‖]

set_option maxHeartbeats 500000 in
/-- On fixed interior balls the localized covector remainder inherits the
    inverse fourth power of the exterior cutoff from the physical energy. -/
theorem exists_norm_affineExteriorPressureResidual_le (L M N r : ℝ)
    (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {T t ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure},
      SolvesOn (before T) ν u₀ u p → 0 ≤ ν → 0 < T → t ∈ Ico 0 T →
      ∀ {R : ℝ}, 1 ≤ R → r < R → ∀ (c : Space) (A : Space ≃L[ℝ] Space),
      LinearMap.det A.toLinearEquiv.toLinearMap = 1 → ‖A.toContinuousLinearMap‖ ≤ L →
      ‖(euclideanPressureFrame A).toContinuousLinearMap‖ ≤ M →
      ‖(euclideanPressureFrame A).symm.toContinuousLinearMap‖ ≤ N →
      ∀ x : V, ‖x‖ ≤ r →
        ‖affineExteriorPressureResidual R c A (fun z => u (z, t)) x‖ ≤ C * cellEnergy 0 u₀ * R⁻¹ ^ 4 := by
  classical
  choose C hC hjet using fun q : Fin 3 × (Fin 3 × Fin 3) =>
    exists_affineExteriorPressureGradient_jet_bound_of_periodic_energy q.2.1 q.2.2 q.1
  let K := ∑ k : Fin 3, ∑ a : Fin 3 × Fin 3, C (k, a)
  let B := M ^ 2 * N ^ 6 * (4 * L + 3) ^ 3 * r ^ 2 / 4
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => hC (k, a)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨3 * ‖spatialTranspose‖ * L * K * B, by positivity, ?_⟩
  intro T t ν u₀ u p hu hν hT ht R hR hrR c A hA hLA hMA hNA x hx
  let D := euclideanPressureFrame A
  let v (z : Space) := u (z, t)
  let Z (k : Fin 3) := ∑ a : Fin 3 × Fin 3, affineExteriorPressureGradientJet a.1 a.2 k R c A v x
  let E := cellEnergy 0 u₀
  have hE : 0 ≤ E := cellEnergy_nonneg 0 u₀
  have hu₀ : u₀ = fun z => u (z, 0) := funext fun z => (hu.initial z).symm
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hEeq : cellEnergy c u₀ = E := by
    rw [show E = cellEnergy 0 u₀ from rfl, hu₀]
    exact cellEnergy_center_eq (smooth_space_slice hu.velocitySmooth h0).continuous
      (fun z a => hu.velocityPeriodic (z, 0) ((mem_before (z, 0) T).mpr h0) a) c
  have hentry (k : Fin 3) (a : Fin 3 × Fin 3) :
      ‖affineExteriorPressureGradientJet a.1 a.2 k R c A v x‖ ≤ C (k, a) * (B * E * R⁻¹ ^ 4) := by
    have h := (hjet (k, a) hu hν ht hR c A hA hLA x (hx.trans_lt hrR)).2.2.1
    change ‖affineExteriorPressureGradientJet a.1 a.2 k R c A v x‖ ≤ _ at h
    have hC₀ := hC (k, a)
    refine h.trans ?_
    rw [hEeq]
    calc
      _ ≤ (C (k, a) * M ^ 2 * N ^ 6 * ((4 * L + 3) ^ 3 * E * R⁻¹ ^ 4 / 4)) * r ^ 2 := by
        gcongr
      _ = _ := by dsimp only [B]; ring
  have hZ : ‖Z‖ ≤ K * (B * E * R⁻¹ ^ 4) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    calc
      ‖Z k‖ ≤ ∑ a : Fin 3 × Fin 3, ‖affineExteriorPressureGradientJet a.1 a.2 k R c A v x‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin 3 × Fin 3, C (k, a) * (B * E * R⁻¹ ^ 4) := Finset.sum_le_sum fun a _ => hentry k a
      _ = (∑ a : Fin 3 × Fin 3, C (k, a)) * (B * E * R⁻¹ ^ 4) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun a _ => hC (j, a)) (Finset.mem_univ k))
          (by positivity)
  change ‖complexAffineVelocity (spatialTranspose A.toContinuousLinearMap Z)‖ ≤ _
  calc
    _ ≤ 3 * ‖spatialTranspose A.toContinuousLinearMap Z‖ := norm_complexAffineVelocity_le _
    _ ≤ 3 * ((‖spatialTranspose‖ * L) * (K * (B * E * R⁻¹ ^ 4))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      refine mul_le_mul ?_ hZ (norm_nonneg _) (by positivity)
      exact (spatialTranspose.le_opNorm _).trans (mul_le_mul_of_nonneg_left hLA (norm_nonneg _))
    _ = _ := by ring

private theorem measurable_clm_evaluation {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology (E →L[ℝ] F)] {A : X → E →L[ℝ] F} {x : X → E}
    (hA : Measurable A) (hx : Measurable x) : Measurable (fun t => A t (x t)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hx)

private theorem measurable_euclideanPressureFrame {X : Type*} [MeasurableSpace X]
    {A : X → Space ≃L[ℝ] Space} (hA : Measurable (fun t => (A t).toContinuousLinearMap)) :
    Measurable (fun t => (euclideanPressureFrame (A t)).toContinuousLinearMap) := by
  let P := (ContinuousLinearMap.compL ℝ V Space Space).flip pressureTimeChart.toContinuousLinearMap
  let Q := ContinuousLinearMap.compL ℝ V Space V pressureTimeChart.symm.toContinuousLinearMap
  change Measurable (fun t => Q (P (A t).toContinuousLinearMap))
  exact Q.continuous.measurable.comp (P.continuous.measurable.comp hA)

private theorem measurable_affinePressureStressPullback_family {X : Type*} [MeasurableSpace X]
    (scale : ℝ) {c : X → Space} {A : X → Space ≃L[ℝ] Space} {S : X → Space → ℝ}
    (hc : Measurable c) (hA : Measurable (fun t => (A t).toContinuousLinearMap))
    (hS : Measurable (Function.uncurry S)) :
    Measurable (fun z : X × V => affinePressureStressPullback scale (c z.1) (A z.1) (S z.1) z.2) := by
  have h₀ : Measurable (fun z : X × V => A z.1 (pressureTimeChart z.2)) :=
    measurable_clm_evaluation (hA.comp measurable_fst)
      (pressureTimeChart.continuous.measurable.comp measurable_snd)
  have hP : Measurable (fun z : X × V => affinePosition scale (c z.1) (A z.1) (pressureTimeChart z.2)) :=
    (measurable_const.smul h₀).add (hc.comp measurable_fst)
  exact measurable_const.mul (hS.comp (measurable_fst.prodMk hP))

private theorem measurable_affineExteriorPressureGradient_family {X : Type*} [MeasurableSpace X]
    (i j k : Fin 3) (scale R : ℝ) {c : X → Space} {A : X → Space ≃L[ℝ] Space} {S : X → Space → ℝ}
    (hc : Measurable c) (hA : Measurable (fun t => (A t).toContinuousLinearMap))
    (hS : Measurable (Function.uncurry S)) :
    Measurable (fun z : X × V => affineExteriorPressureGradient i j k scale (c z.1) (A z.1) R (S z.1) z.2) := by
  let F (z : X × V) (y : V) := affinePressureStressPullback scale (c z.1) (A z.1) (S z.1) y *
    newtonPressureGradientKernel i j k (euclideanPressureFrame (A z.1) (z.2 - y))
  have hF : Measurable (Function.uncurry F) := by
    have hD := measurable_euclideanPressureFrame hA
    have hw : Measurable (fun q : (X × V) × V =>
        affinePressureStressPullback scale (c q.1.1) (A q.1.1) (S q.1.1) q.2) :=
      (measurable_affinePressureStressPullback_family scale hc hA hS).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hK : Measurable (fun q : (X × V) × V =>
        newtonPressureGradientKernel i j k (euclideanPressureFrame (A q.1.1) (q.1.2 - q.2))) :=
      (measurable_newtonPressureGradientKernel i j k).comp (measurable_clm_evaluation
        (hD.comp (measurable_fst.comp measurable_fst)) ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact hw.mul hK
  change Measurable (fun z : X × V => ∫ y in (Metric.ball (0 : V) (2 * R))ᶜ, F z y)
  exact hF.stronglyMeasurable.integral_prod_right.measurable

private theorem measurable_fderiv_affineExteriorPressureGradient_family_zero
    {X : Type*} [MeasurableSpace X] (i j k : Fin 3) (scale : ℝ) {R : ℝ} (hR : 0 < R)
    {c : X → Space} {A : X → Space ≃L[ℝ] Space} {S : X → Space → ℝ}
    (hc : Measurable c) (hA : Measurable (fun t => (A t).toContinuousLinearMap))
    (hS : Measurable (Function.uncurry S)) (hSc : ∀ t, Continuous (S t))
    (hper : ∀ t, PeriodicScalar (S t)) :
    Measurable (fun t => fderiv ℝ (affineExteriorPressureGradient i j k scale (c t) (A t) R (S t)) 0) := by
  let H (t : X) (y : V) : V →L[ℝ] ℝ :=
    affinePressureStressPullback scale (c t) (A t) (S t) y •
      ((fderiv ℝ (newtonPressureGradientKernel i j k) (euclideanPressureFrame (A t) (0 - y))).comp
        (euclideanPressureFrame (A t)).toContinuousLinearMap)
  have heq : (fun t => fderiv ℝ (affineExteriorPressureGradient i j k scale (c t) (A t) R (S t)) 0) =
      fun t => ∫ y in (Metric.ball (0 : V) (2 * R))ᶜ, H t y :=
    funext fun t => fderiv_affineExteriorPressureGradient i j k scale (c t) (A t) hR (hSc t) (hper t)
      (by simpa only [norm_zero] using hR)
  have hH : Measurable (Function.uncurry H) := by
    have hD := (measurable_euclideanPressureFrame hA).comp (measurable_fst : Measurable (Prod.fst : X × V → X))
    have hK : Measurable (fun q : X × V => fderiv ℝ (newtonPressureGradientKernel i j k)
        (euclideanPressureFrame (A q.1) (0 - q.2))) :=
      (measurable_fderiv_newtonPressureGradientKernel i j k).comp
        (measurable_clm_evaluation hD (measurable_const.sub measurable_snd))
    have hcomp := measurable_clm_evaluation
      ((ContinuousLinearMap.compL ℝ V V ℝ).continuous.measurable.comp hK) hD
    exact (measurable_affinePressureStressPullback_family scale hc hA hS).smul hcomp
  rw [heq]
  exact hH.stronglyMeasurable.integral_prod_right.measurable

/-- Regular time slices have a jointly measurable exterior pressure residual. -/
theorem SolvesOn.measurable_affineExteriorPressureResidual
    {X : Type*} [MeasurableSpace X] {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) {τ : X → ℝ} (hτ : Measurable τ) (hreg : ∀ t, τ t ∈ Ico 0 T)
    {R : ℝ} (hR : 0 < R) {c : X → Space} {A : X → Space ≃L[ℝ] Space}
    (hc : Measurable c) (hA : Measurable (fun t => (A t).toContinuousLinearMap)) :
    Measurable (fun z : X × V => affineExteriorPressureResidual R (c z.1) (A z.1)
      (fun y => u (y, τ z.1)) z.2) := by
  classical
  let v (t : X) (y : Space) := u (y, τ t)
  let S (i j : Fin 3) (t : X) (y : Space) := v t y j * v t y i
  have hv : Measurable (Function.uncurry v) := by
    let w := (before T).piecewise u (fun _ => 0)
    have hw : Measurable w := hu.velocitySmooth.continuousOn.measurable_piecewise continuousOn_const
      (MeasurableSet.univ.prod measurableSet_Ico)
    have heq : Function.uncurry v = w ∘ (fun z : X × Space => (z.2, τ z.1)) := by
      funext z
      exact (Set.piecewise_eq_of_mem (before T) u (fun _ => 0)
        ((mem_before (z.2, τ z.1) T).mpr (hreg z.1))).symm
    rw [heq]
    exact hw.comp (measurable_snd.prodMk (hτ.comp measurable_fst))
  have hS (i j : Fin 3) : Measurable (Function.uncurry (S i j)) :=
    ((measurable_pi_apply j).comp hv).mul ((measurable_pi_apply i).comp hv)
  have hSc (i j : Fin 3) (t : X) : Continuous (S i j t) := by
    have h := (smooth_space_slice hu.velocitySmooth (hreg t)).continuous
    exact ((continuous_apply j).comp h).mul ((continuous_apply i).comp h)
  have hper (i j : Fin 3) (t : X) : PeriodicScalar (S i j t) := fun y a =>
    congrArg (fun w : Space => w j * w i) (hu.velocityPeriodic (y, τ t) ((mem_before (y, τ t) T).mpr (hreg t)) a)
  have hJ (i j k : Fin 3) :
      Measurable (fun z : X × V => affineExteriorPressureGradientJet i j k R (c z.1) (A z.1) (v z.1) z.2) := by
    have hG := measurable_affineExteriorPressureGradient_family i j k (R ^ 2) R hc hA (hS i j)
    have hG₀ : Measurable (fun z : X × V =>
        affineExteriorPressureGradient i j k (R ^ 2) (c z.1) (A z.1) R (S i j z.1) 0) :=
      hG.comp (measurable_fst.prodMk measurable_const)
    have hG' := measurable_fderiv_affineExteriorPressureGradient_family_zero i j k (R ^ 2)
      hR hc hA (hS i j) (hSc i j) (hper i j)
    exact (hG.sub hG₀).sub (measurable_clm_evaluation (hG'.comp measurable_fst) measurable_snd)
  let J (z : X × V) : Space := fun k =>
    ∑ a : Fin 3 × Fin 3, affineExteriorPressureGradientJet a.1 a.2 k R (c z.1) (A z.1) (v z.1) z.2
  have hsum : Measurable J := measurable_pi_lambda _ fun k =>
    Finset.measurable_fun_sum Finset.univ fun a _ => hJ a.1 a.2 k
  exact continuous_complexAffineVelocity.measurable.comp (measurable_clm_evaluation
    (spatialTranspose.continuous.measurable.comp (hA.comp measurable_fst)) hsum)

set_option maxHeartbeats 650000 in
private theorem exists_localized_negativeBessel_coordinate_of_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 0 ≤ σ) {r B : ℝ} (hB : 0 ≤ B)
    {f : X × V → C³} (hf : Measurable f)
    (hbound : ∀ z, ‖f z‖ ≤ (Metric.closedBall (0 : V) r).indicator (fun _ => B) z.2) :
    ∃ q d : X → Packet,
      (∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure V), q t x = f (t, x)) ∧
      (∀ᵐ t ∂μ, RepresentsFourierSobolev (-σ) (q t) (d t)) ∧ MemLp d (4 / 3) μ ∧
      eLpNorm d (4 / 3) μ ≤ ENNReal.ofReal B * (volume (Metric.closedBall (0 : V) r)) ^ (1 / 2 : ℝ) *
        μ univ ^ (1 / (4 / 3 : ℝ≥0∞).toReal) := by
  let U := Metric.closedBall (0 : V) r
  let w := U.indicator (fun _ : V => B)
  have hU : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hfin : (volume : Measure V) U < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hw : MemLp w 2 (volume : Measure V) := memLp_indicator_const 2 hU B (Or.inr hfin.ne)
  have hp : MemLp f 2 (μ.prod (volume : Measure V)) :=
    (hw.comp_snd μ).mono' hf.aestronglyMeasurable (.of_forall hbound)
  let P := hp.toLp f
  let q (t : X) := productL2Slices P t
  let d (t : X) := negativeBesselSnapshot σ hσ (q t)
  have hs : ∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure V), q t x = P (t, x) :=
    represents_productL2Slices P
  have hsp : ∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure V), P (t, x) = f (t, x) :=
    Measure.ae_ae_of_ae_prod hp.coeFn_toLp
  have hq : ∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure V), q t x = f (t, x) :=
    (hs.and hsp).mono fun _ h => (h.1.and h.2).mono fun _ hx => hx.1.trans hx.2
  have hqbound : ∀ᵐ t ∂μ, ‖q t‖ ≤ (eLpNorm w 2 (volume : Measure V)).toReal := hq.mono fun t ht => by
    have h := eLpNorm_mono_ae (f := (q t : V → C³)) (g := w) (p := 2) (μ := (volume : Measure V))
      (ht.mono fun x hx => by rw [hx]; exact (hbound (t, x)).trans (le_abs_self _))
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono hw.eLpNorm_lt_top.ne h
  have hdmeas : AEStronglyMeasurable d μ := (continuous_negativeBesselSnapshot σ hσ).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (productL2Slices P))
  let b := (eLpNorm w 2 (volume : Measure V)).toReal
  have hdq (t : X) : ‖d t‖ ≤ ‖q t‖ := by
    let J := @negativeBesselSnapshotCLM C³ _ _ _ pressureTimeScalarTower σ hσ
    change ‖J (q t)‖ ≤ ‖q t‖
    simpa only [one_mul] using J.le_of_opNorm_le
      (@norm_negativeBesselSnapshotCLM_le_one C³ _ _ _ pressureTimeScalarTower σ hσ) (q t)
  have hb : ∀ᵐ t ∂μ, ‖d t‖ ≤ b := hqbound.mono fun t ht => (hdq t).trans ht
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hd : MemLp d (4 / 3) μ := (memLp_const b).mono' hdmeas hb
  refine ⟨q, d, hq, .of_forall fun t => represents_negativeBesselSnapshot σ hσ (q t), hd, ?_⟩
  by_cases hμ : μ = 0
  · simp [hμ]
  have ht := eLpNorm_mono_ae (f := d) (g := fun _ : X => b) (p := 4 / 3) (μ := μ)
    (hb.mono fun t ht => ht.trans (le_abs_self b))
  calc
    _ ≤ eLpNorm (fun _ : X => b) (4 / 3) μ := ht
    _ = eLpNorm w 2 (volume : Measure V) * μ univ ^ (1 / (4 / 3 : ℝ≥0∞).toReal) := by
      rw [eLpNorm_const _ (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0) hμ, ← ofReal_norm,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw.eLpNorm_lt_top.ne]
    _ = _ := by
      rw [eLpNorm_indicator_const hU (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
        ← ofReal_norm, Real.norm_of_nonneg hB]
      norm_num [U]

set_option maxHeartbeats 550000 in
/-- The exterior pressure residual on any fixed spatial cutoff vanishes in
    `L^(4/3)` time with values in the negative Bessel coordinate. -/
theorem exists_affineExteriorPressureResidual_coordinates_tendsto_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 ≤ σ) {r L M N : ℝ} (hL : 0 ≤ L)
    {χ : V → ℝ} (hχ : Measurable χ) (hχbound : ∀ x, ‖χ x‖ ≤ 1)
    (hχsupp : ∀ x ∉ Metric.closedBall (0 : V) r, χ x = 0)
    {T : ℕ → ℝ} {ν : ℝ} (hν : 0 ≤ ν) (hT : ∀ n, 0 < T n)
    {u₀ : Space → Space} {u : ℕ → Velocity} {p : ℕ → Pressure}
    (hu : ∀ n, SolvesOn (before (T n)) ν u₀ (u n) (p n))
    {τ : ℕ → X → ℝ} (hτ : ∀ n, Measurable (τ n)) (hreg : ∀ n t, τ n t ∈ Ico 0 (T n))
    {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n) (hrR : ∀ n, r < R n) (hRlim : Tendsto R atTop atTop)
    {c : ℕ → X → Space} (hc : ∀ n, Measurable (c n)) {A : ℕ → X → Space ≃L[ℝ] Space}
    (hA : ∀ n, Measurable (fun t => (A n t).toContinuousLinearMap))
    (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hLA : ∀ n t, ‖(A n t).toContinuousLinearMap‖ ≤ L)
    (hMA : ∀ n t, ‖(euclideanPressureFrame (A n t)).toContinuousLinearMap‖ ≤ M)
    (hNA : ∀ n t, ‖(euclideanPressureFrame (A n t)).symm.toContinuousLinearMap‖ ≤ N) :
    ∃ K ≥ (0 : ℝ), ∃ q d : ℕ → X → Packet,
      (∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure V), q n t x =
        χ x • affineExteriorPressureResidual (R n) (c n t) (A n t) (fun y => u n (y, τ n t)) x) ∧
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-σ) (q n t) (d n t)) ∧
      (∀ n, MemLp (d n) (4 / 3) μ) ∧
      (∀ n, (eLpNorm (d n) (4 / 3) μ).toReal ≤ K * (R n)⁻¹ ^ 4) ∧
      Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  obtain ⟨C, hC, hpoint⟩ := exists_norm_affineExteriorPressureResidual_le L M N r hL
  let E := cellEnergy 0 u₀
  let B (n : ℕ) := C * E * (R n)⁻¹ ^ 4
  let f (n : ℕ) (z : X × V) := χ z.2 •
    affineExteriorPressureResidual (R n) (c n z.1) (A n z.1) (fun y => u n (y, τ n z.1)) z.2
  have hE : 0 ≤ E := cellEnergy_nonneg 0 u₀
  have hB (n : ℕ) : 0 ≤ B n := by dsimp only [B]; positivity
  have hf (n : ℕ) : Measurable (f n) := by
    have h := ((Complex.continuous_ofReal.measurable.comp hχ).comp measurable_snd).smul
      ((hu n).measurable_affineExteriorPressureResidual (hτ n) (hreg n)
        (zero_lt_one.trans_le (hR n)) (hc n) (hA n))
    simpa only [f, RCLike.real_smul_eq_coe_smul (K := ℂ)] using h
  have hbound (n : ℕ) (z : X × V) :
      ‖f n z‖ ≤ (Metric.closedBall (0 : V) r).indicator (fun _ => B n) z.2 := by
    by_cases hz : z.2 ∈ Metric.closedBall (0 : V) r
    · rw [indicator_of_mem hz]
      have hx : ‖z.2‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      calc
        _ ≤ ‖affineExteriorPressureResidual (R n) (c n z.1) (A n z.1)
            (fun y => u n (y, τ n z.1)) z.2‖ := by
          change ‖χ z.2 • _‖ ≤ _
          exact (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hχbound _))
        _ ≤ _ := hpoint (hu n) hν (hT n) (hreg n z.1) (hR n) (hrR n) (c n z.1) (A n z.1)
          (hdet n z.1) (hLA n z.1) (hMA n z.1) (hNA n z.1) _ hx
    · rw [indicator_of_notMem hz]
      change ‖χ z.2 • _‖ ≤ 0
      exact (norm_smul_le _ _).trans_eq (by rw [hχsupp z.2 hz, norm_zero, zero_mul])
  choose q d hq hd hLp hnorm using fun n =>
    exists_localized_negativeBessel_coordinate_of_bound (μ := μ) hσ (hB n) (hf n) (hbound n)
  let V₀ := (volume (Metric.closedBall (0 : V) r)) ^ (1 / 2 : ℝ)
  let V₁ := μ univ ^ (1 / (4 / 3 : ℝ≥0∞).toReal)
  let K := C * E * V₀.toReal * V₁.toReal
  have hfinite : ∀ n, (ENNReal.ofReal (B n) * V₀ * V₁) ≠ ⊤ := fun n =>
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (isCompact_closedBall _ _).measure_lt_top.ne).ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top _ _)).ne)
  have hpoint' (n : ℕ) : (eLpNorm (d n) (4 / 3) μ).toReal ≤ K * (R n)⁻¹ ^ 4 := by
    have h := ENNReal.toReal_mono (hfinite n) (hnorm n)
    change _ ≤ (ENNReal.ofReal (B n) * V₀ * V₁).toReal at h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hB n)] at h
    exact h.trans_eq (by dsimp only [B, K]; ring)
  have hinv : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have htend : Tendsto (fun n => K * (R n)⁻¹ ^ 4) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (4 : ℕ) ≠ 0), mul_zero] using
      (((hinv.comp hRlim).pow 4).const_mul K)
  exact ⟨K, by dsimp only [K]; positivity, q, d, hq, hd, hLp, hpoint',
    squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) (.of_forall hpoint') htend⟩

end NavierStokes
