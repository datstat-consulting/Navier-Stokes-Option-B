import PeriodicRecordedAffineWeightedAnnularMovingMask
import AffineCoreMovingCommutator
import RootThirteenCoreResidual

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "J₃" => affineMomentumSnapshot
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem smooth_lowDrift (d : WeightedAnnularCutoffChart) : ContDiff ℝ ∞ d.lowDrift := by
  let U := d.lowVelocity d.time
  let F := d.frame d.time
  let x := d.center d.time
  have hU : ContDiff ℝ ∞ U := smooth_periodicLowFrequencyVelocity d.lowRadius (d.periodicSlice d.time)
  have hr : ContDiff ℝ ∞ (spatialAffineRemainder U x) :=
    ((hU.comp (show ContDiff ℝ ∞ (fun y : Space => x + y) from contDiff_const.add contDiff_id)).sub
      contDiff_const).sub (fderiv ℝ U x).contDiff
  exact (F.symm.contDiff.comp (hr.comp (F.contDiff.const_smul ((d.scale : ℝ)⁻¹)))).const_smul _

/-- The nonaffine drift in the weighted cutoff momentum, as a Schwartz coefficient. -/
noncomputable def WeightedAnnularCutoffChart.coreDrift (d : WeightedAnnularCutoffChart)
    (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff) : Fin 3 → 𝓢(V, ℝ) :=
  schwartzCutoffDrift d.cutoff hχ hc (fun y => chart.symm (d.lowDrift (chart y)))
    (chart.symm.contDiff.comp ((smooth_lowDrift d).comp chart.contDiff))

/-- The material, drift, and diffusion terms in the core's order-minus-three coordinate. -/
noncomputable def affineCoreMaterialMomentum (ν : ℝ) (A : V ≃L[ℝ] V)
    (T : Packet →L[ℝ] Packet) (material v z₁ : Packet) : Packet :=
  J₃ material + T v - ν • affineBesselMetricDiffusion 3 (by norm_num) A z₁

private theorem affineMomentumSnapshot_apply (v : Packet) :
    J₃ v = negativeBesselSnapshot 3 (by norm_num) v :=
  @negativeBesselSnapshotCLM_apply C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num) v

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
/-- The spatially projected material commutator in the core coordinate. The
    input rate is in the reference frame. Covariance pairs it with the same
    fixed mask that appears in the derivative of the moving packet. -/
theorem affineCoreMaterialMomentum_commutator
    (ν : ℝ) (P : Packet →L[ℝ] Packet) (F : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det (affineEuclideanFrame F).toLinearEquiv.toLinearMap = 1)
    (n : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (v v' z₁ : Packet) (hz₁ : RepresentsFourierSobolev 1 v z₁) :
    let A := affineEuclideanFrame F
    let D := affineFrameInverseTranspose F
    let push := affinePacketCovectorPullback A hdet D
    let Q := transportedAffineProjectedShortTimeAntiWick A hdet D n ψ hψ
    let Q₀ := referenceProjectedShortTimeAntiWick n ψ hψ
    let Q₁ := transportedAffineProjectedPositiveBesselAntiWick A hdet D n ψ hψ 1 zero_le_one
    let Q₃ := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet D n
    let T := besselSchwartzDrift 3 (by norm_num) ρ hM hB hρ hdiv
    let commutatorAt (x : Packet) : Prop :=
      let dw := affineCoreMaterialMomentum ν A T (push (Q₀ v')) (Q x) (Q₁ z₁)
      let dv := affineCoreMaterialMomentum ν A T (push v') x z₁
      P (dw - Q₃ dv) = P (transportedAffineBesselDriftCommutator 3 (by norm_num)
        A hdet D n ψ hψ ρ hM hB hρ hdiv x - ν •
        transportedAffineProjectedBesselDiffusion 3 (by norm_num) A hdet D n ψ hψ z₁)
    commutatorAt v := by
  intro A D push Q Q₀ Q₁ Q₃ T commutatorAt
  let back := affinePacketCovectorPullback A.symm (affine_frame_det_symm_eq_one A hdet) D.symm
  let path (t : ℝ) := back v + t • v'
  have hPath : HasDerivWithinAt path v' univ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add (back v)
    simpa only [one_smul, id_eq] using h.hasDerivWithinAt (s := univ)
  have hStart : push (path 0) = v := by
    dsimp only [path, push, back]
    rw [zero_smul, add_zero]
    exact affinePacketCovectorPullback_inverse_apply A.symm
      (affine_frame_det_symm_eq_one A hdet) D.symm v
  have hz : RepresentsFourierSobolev 1 (push (path 0)) z₁ := hStart.symm ▸ hz₁
  have hFreq (ξ : V) : D (affineFrequencyCovector ξ) =
      affineFrequencyCovector (A.symm.toContinuousLinearMap.adjoint ξ) :=
    affineFrameInverseTranspose_frequency F ξ
  have h : commutatorAt (push (path 0)) := by
    simp only [commutatorAt, affineCoreMaterialMomentum, affineMomentumSnapshot_apply]
    with_reducible exact (affineCoreMovingCommutator_eq_drift_sub_diffusion (σ := 3) (ν := ν)
      (by norm_num) P (A := fun _ => A) (G := fun _ => D) (fun _ => hdet)
      (fun _ => hFreq) n ψ hψ ρ hM hB hρ hdiv hPath hz).2.2
  have hResult : commutatorAt v := Eq.mp (congrArg commutatorAt hStart) h
  exact hResult

private theorem masked_balance_under_material_transport (Q : Packet →L[ℝ] Packet)
    (dv du convection low low₀ high shell pressure : Packet)
    (hBalance : dv + low₀ = du + low)
    (hMomentum : Q (du + convection) = Q (low₀ + high + shell + pressure)) :
    Q (dv + convection) = Q (low + high + shell + pressure) := by
  have h : Q (dv + convection) + Q low₀ = Q (low + high + shell + pressure) + Q low₀ := by
    calc
      Q (dv + convection) + Q low₀ = Q ((dv + low₀) + convection) := by
        simp only [map_add]
        abel
      _ = Q (du + convection) + Q low := by
        rw [hBalance]
        simp only [map_add]
        abel
      _ = Q (low + high + shell + pressure) + Q low₀ := by
        rw [hMomentum]
        simp only [map_add]
        abel
  exact add_right_cancel h

/-- The thirteen-term momentum equation in the material convention. The low
    source carries the change from the chart time derivative to the material
    derivative, the drift moved to the left, and the sampled weight rate. -/
noncomputable def WeightedAnnularCoreSourcePackets.MaterialCoreEquation
    {d : WeightedAnnularCutoffChart} {u g : Packet} (s : WeightedAnnularCoreSourcePackets d u g)
    (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff)
    (P : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (hdet : LinearMap.det (affineEuclideanFrame (d.frame d.time)).toLinearEquiv.toLinearMap = 1)
    (n : ℕ) (referenceRate : Packet)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |d.coreDrift hχ hc i x| ≤ M)
    (hdiv : ∀ x, |schwartzDriftDivergence (d.coreDrift hχ hc) x| ≤ B)
    (interior : Packet → Packet := schwartzCutoffL2 p) : Prop :=
    let F := d.frame d.time
    let A := affineEuclideanFrame F
    let D := affineFrameInverseTranspose F
    let push := affinePacketCovectorPullback A hdet D
    let Q := transportedAffineProjectedShortTimeAntiWick A hdet D n ψ hψ
    let Q₀ := referenceProjectedShortTimeAntiWick n ψ hψ
    let Q₁ := transportedAffineProjectedPositiveBesselAntiWick A hdet D n ψ hψ 1 zero_le_one
    let Q₃ := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet D n
    let ℬ := affineBesselConvectionL1 D d.inverseMetric
    let z₁ := lowerFourierSobolev 1 2 (by norm_num) s.z₂
    let ρ := d.coreDrift hχ hc
    let T := besselSchwartzDrift 3 (by norm_num) ρ hM hB hρ hdiv
    let w := Q u
    let z := u - w
    let y := affineAnnularVelocity p w
    let c := w - y
    let dv := affineCoreMaterialMomentum d.viscosity A T (push referenceRate) u z₁
    let dw := affineCoreMaterialMomentum d.viscosity A T (push (Q₀ referenceRate)) w (Q₁ z₁)
    let dy := interior dw
    let dc := dw - dy
    let low := J₃ (s.low + (push referenceRate - g +
      affineFramePacketStretch F (d.frameRate d.time) u + s.rate)) + T u
    let first := P (transportedAffineBesselDriftCommutator 3 (by norm_num)
      A hdet D n ψ hψ ρ hM hB hρ hdiv u - d.viscosity •
      transportedAffineProjectedBesselDiffusion 3 (by norm_num) A hdet D n ψ hψ z₁)
    RepresentsFourierSobolev 1 w (Q₁ z₁) ∧ P (dw - Q₃ dv) = first ∧
    P (dy + ℬ y y) = rootSignedCoreResidual
      ![first, P (Q₃ (ℬ w w) - ℬ w w), P (Q₃ (ℬ w z)), P (Q₃ (ℬ z w)), P (Q₃ (ℬ z z)),
        P (Q₃ low), P (Q₃ (J₃ s.high)), P (Q₃ (J₃ s.shell)), P (Q₃ (J₃ s.pressure)),
        P dc, P (ℬ y c), P (ℬ c y), P (ℬ c c)]

set_option maxRecDepth 3200 in
set_option maxHeartbeats 3200000 in
theorem WeightedAnnularCoreSourcePackets.thirteenResiduals_of_materialDerivative
    {d : WeightedAnnularCutoffChart} {u g : Packet} (s : WeightedAnnularCoreSourcePackets d u g)
    (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff)
    (P : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (hdet : LinearMap.det (affineEuclideanFrame (d.frame d.time)).toLinearEquiv.toLinearMap = 1)
    (n : ℕ) (referenceRate : Packet)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |d.coreDrift hχ hc i x| ≤ M)
    (hdiv : ∀ x, |schwartzDriftDivergence (d.coreDrift hχ hc) x| ≤ B)
    (interior : Packet → Packet := schwartzCutoffL2 p) :
    s.MaterialCoreEquation hχ hc P p ψ hψ hdet n referenceRate hM hB hρ hdiv interior := by
  unfold MaterialCoreEquation
  intro F A D push Q Q₀ Q₁ Q₃ ℬ z₁ ρ T w z y c dv dw dy dc low first
  have hz₁ : RepresentsFourierSobolev 1 u z₁ := s.sobolev.lower (by norm_num)
  have hFirst : P (dw - Q₃ dv) = first := by
    with_reducible exact
      (affineCoreMaterialMomentum_commutator d.viscosity P F hdet n ψ hψ ρ hM hB hρ hdiv u referenceRate z₁ hz₁)
  refine ⟨hz₁.transportedAffineProjected zero_le_one A hdet D n ψ hψ, hFirst, ?_⟩
  let du := J₃ (g - d.linearMomentum u s.z₂ - s.rate)
  have hDiff : affineBesselMetricDiffusion 3 (by norm_num) A z₁ =
      J₃ (affinePhysicalMetricDiffusion A s.z₂) := by
    rw [affineMomentumSnapshot_apply]
    exact (represents_affineBesselMetricDiffusion_of_orderTwo (by norm_num : (1 : ℝ) ≤ 3) A hz₁ s.sobolev).unique
      (represents_negativeBesselSnapshot 3 (by norm_num) (affinePhysicalMetricDiffusion A s.z₂))
  have hBalance : dv + J₃ s.low = du + low := by
    dsimp only [dv, du, low, affineCoreMaterialMomentum, WeightedAnnularCutoffChart.linearMomentum]
    rw [hDiff]
    simp only [map_add, map_sub, map_smul]
    abel
  let high := J₃ s.high
  let shell := J₃ s.shell
  let pressure := J₃ s.pressure
  have hMomentum₀ : Q₃ (du + ℬ u u) = Q₃ (J₃ s.low + high + shell + pressure) := by
    have h := s.maskedMomentum ψ hψ A hdet n
    simp only [WeightedAnnularCutoffChart.vectorFrame] at h
    with_reducible exact h
  have hMomentum : Q₃ (dv + ℬ u u) = Q₃ (low + high + shell + pressure) := by
    with_reducible exact
      (masked_balance_under_material_transport Q₃ dv du (ℬ u u) low (J₃ s.low) high shell pressure
        hBalance hMomentum₀)
  have hLinear : dw = dy + dc := by dsimp only [dc]; abel
  have hEquation :
      P (dy + ℬ y y) = P (dw - Q₃ dv) - P (Q₃ (ℬ w w) - ℬ w w) - P (Q₃ (ℬ w z)) -
        P (Q₃ (ℬ z w)) - P (Q₃ (ℬ z z)) + P (Q₃ low) + P (Q₃ high) + P (Q₃ shell) +
        P (Q₃ pressure) - P dc - P (ℬ y c) - P (ℬ c y) - P (ℬ c c) := by
    with_reducible exact (affineCoreEquation_thirteen_signedResiduals_of_maskedMomentum P p ψ hψ A hdet
      D d.inverseMetric n u dv dw dy dc low high shell pressure hMomentum hLinear)
  let signedWithFirst (r : Packet) := r - P (Q₃ (ℬ w w) - ℬ w w) - P (Q₃ (ℬ w z)) -
    P (Q₃ (ℬ z w)) - P (Q₃ (ℬ z z)) + P (Q₃ low) + P (Q₃ high) + P (Q₃ shell) +
    P (Q₃ pressure) - P dc - P (ℬ y c) - P (ℬ c y) - P (ℬ c c)
  have hSigned : P (dy + ℬ y y) = signedWithFirst first :=
    hEquation.trans (congrArg signedWithFirst hFirst)
  with_reducible exact hSigned.trans (rootSignedCoreResidual_vector
    first (P (Q₃ (ℬ w w) - ℬ w w)) (P (Q₃ (ℬ w z))) (P (Q₃ (ℬ z w))) (P (Q₃ (ℬ z z)))
    (P (Q₃ low)) (P (Q₃ high)) (P (Q₃ shell)) (P (Q₃ pressure)) (P dc)
    (P (ℬ y c)) (P (ℬ c y)) (P (ℬ c c))).symm

end NavierStokes
