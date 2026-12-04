import RootSignedLedgerWeakMomentum
import AffineCoreQuadraticResidual
import AffineProjectedBesselDiffusion
import Mathlib.Topology.UniformSpace.Compact

open Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem affineFramePacketStretch_zero_derivative (F : Space ≃L[ℝ] Space) (w : Packet) :
    affineFramePacketStretch F 0 w = 0 := by
  simp only [affineFramePacketStretch, map_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_apply]

/-- The coefficient derivative occurs only in the stretch term of the
    signed order-minus-three equation. -/
theorem rootAffineMomentumPrincipal_eq_stretch_add
    (ν : ℝ) (F : Space ≃L[ℝ] Space) (dF : Space →L[ℝ] Space) (w : Packet) :
    rootAffineMomentumPrincipal ν F dF w =
      negativeBesselSnapshot 3 (by norm_num) (affineFramePacketStretch F dF w) +
        rootAffineMomentumPrincipal ν F 0 w := by
  let N := @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num)
  change rootAffineMomentumPrincipal ν F dF w = N (affineFramePacketStretch F dF w) + _
  unfold rootAffineMomentumPrincipal
  dsimp only
  simp only [affineFramePacketStretch_zero_derivative, map_zero, zero_add]
  change N (affineFramePacketStretch F dF w) + _ - _ = N (affineFramePacketStretch F dF w) + (_ - _)
  abel

/-- The diffusion and quadratic terms of the affine root equation depend
    continuously on the frame and on the velocity in the order-minus-three
    coordinate. The velocity topology is the physical `L²` topology. -/
theorem continuous_rootAffineMomentumPrincipal_zeroFrameDerivative
    {X : Type*} [TopologicalSpace X] (ν : ℝ)
    (F : X → Space ≃L[ℝ] Space) (w : X → Packet)
    (hF : Continuous fun x => (F x).toContinuousLinearMap)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (hw : Continuous w) : Continuous fun x => rootAffineMomentumPrincipal ν (F x) 0 (w x) := by
  let D (x : X) := affineFrameInverseTranspose (F x)
  let M (x : X) := (D x).toContinuousLinearMap.adjoint.comp (D x).toContinuousLinearMap
  let A (x : X) := affineEuclideanFrame (F x)
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hD : Continuous fun x => (D x).toContinuousLinearMap :=
    complexAffineOperator.continuous.comp (spatialTranspose.continuous.comp hFi)
  have hDi : Continuous fun x => (D x).symm.toContinuousLinearMap :=
    complexAffineOperator.continuous.comp (spatialTranspose.continuous.comp hF)
  have hM : Continuous M := (ContinuousLinearMap.adjoint.continuous.comp hD).clm_comp hD
  have hAi : Continuous fun x => (A x).symm.toContinuousLinearMap := by
    change Continuous fun x => e.symm.toContinuousLinearMap.comp
      ((F x).symm.toContinuousLinearMap.comp e.toContinuousLinearMap)
    exact continuous_const.clm_comp (hFi.clm_comp continuous_const)
  have hDiff := (continuous_affineBesselMetricDiffusion (by norm_num : (1 : ℝ) ≤ 2) hAi).clm_apply
    ((Lp.fourierTransformₗᵢ V C³).continuous.comp hw)
  have hConv := continuous_affineBesselConvectionL1 hD hDi hM hw hw
  simpa only [rootAffineMomentumPrincipal, affineFramePacketStretch_zero_derivative, map_zero, zero_add, A, D, M] using
    (hDiff.const_smul ν).sub hConv

#print axioms continuous_rootAffineMomentumPrincipal_zeroFrameDerivative
#print axioms rootAffineMomentumPrincipal_eq_stretch_add

set_option maxHeartbeats 1800000 in
/-- Strong stripwise convergence of the velocities and uniform convergence
    of both frame maps pass the diffusion and projected quadratic term in
    the weak momentum coordinate on the same strip. -/
theorem tendstoUniformlyOn_rootAffineMomentumPrincipal_zeroFrameDerivative
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (ν : ℝ)
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).toContinuousLinearMap)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) (limitFrame : ℝ → X)
    (u : ℕ → ℝ → Packet) (w : ℝ → Packet) {J : Set ℝ} {K : Set Packet} (hK : IsCompact K)
    (hK₁ : ∀ n t, t ∈ J → u n t ∈ K) (hK₂ : ∀ t ∈ J, w t ∈ K)
    (hLimFrame : TendstoUniformlyOn
      (fun n t => ((F (frame n t)).toContinuousLinearMap, (F (frame n t)).symm.toContinuousLinearMap))
      (fun t => ((F (limitFrame t)).toContinuousLinearMap, (F (limitFrame t)).symm.toContinuousLinearMap))
      atTop J) (hLimVelocity : TendstoUniformlyOn u w atTop J) :
    TendstoUniformlyOn (fun n t => rootAffineMomentumPrincipal ν (F (frame n t)) 0 (u n t))
      (fun t => rootAffineMomentumPrincipal ν (F (limitFrame t)) 0 (w t)) atTop J := by
  let encode (x : X) := ((F x).toContinuousLinearMap, (F x).symm.toContinuousLinearMap)
  let Frames := (range encode : Set _)
  have hFrames : IsCompact Frames := isCompact_range (hF.prodMk hFi)
  letI : CompactSpace Frames := isCompact_iff_compactSpace.mp hFrames
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := Frames × K
  let decode (e : Frames) := F (Classical.choose e.property)
  have hEncode (e : Frames) : ((decode e).toContinuousLinearMap, (decode e).symm.toContinuousLinearMap) = e.val :=
    Classical.choose_spec e.property
  have hF₁ : (fun z : S => (decode z.1).toContinuousLinearMap) = fun z => z.1.val.1 :=
    funext fun z => congrArg Prod.fst (hEncode z.1)
  have hF₂ : (fun z : S => (decode z.1).symm.toContinuousLinearMap) = fun z => z.1.val.2 :=
    funext fun z => congrArg Prod.snd (hEncode z.1)
  have hSame (x : X) : decode ⟨encode x, mem_range_self _⟩ = F x := by
    apply ContinuousLinearEquiv.ext
    exact congrArg (fun e : (Space →L[ℝ] Space) × (Space →L[ℝ] Space) => (e.1 : Space → Space))
      (hEncode ⟨encode x, mem_range_self _⟩)
  let H (z : S) := rootAffineMomentumPrincipal ν (decode z.1) 0 z.2.val
  have hDecode : Continuous (fun z : S => (decode z.1).toContinuousLinearMap) := by
    rw [hF₁]
    exact (continuous_fst.comp continuous_subtype_val).comp continuous_fst
  have hDecodeInv : Continuous (fun z : S => (decode z.1).symm.toContinuousLinearMap) := by
    rw [hF₂]
    exact (continuous_snd.comp continuous_subtype_val).comp continuous_fst
  have hH : Continuous H := continuous_rootAffineMomentumPrincipal_zeroFrameDerivative ν
    (fun z : S => decode z.1) (fun z => z.2.val) hDecode hDecodeInv
    (continuous_subtype_val.comp continuous_snd)
  have hU := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hH)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hDist⟩ := hU ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLimFrame δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hLimVelocity δ hδ] with n hn hw t ht
  let y : S := (⟨encode (limitFrame t), mem_range_self _⟩, ⟨w t, hK₂ t ht⟩)
  let x : S := (⟨encode (frame n t), mem_range_self _⟩, ⟨u n t, hK₁ n t ht⟩)
  have hxy : dist y x < δ := by
    rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, max_lt_iff]
    exact ⟨hn t ht, hw t ht⟩
  have h := hDist hxy
  simpa only [H, x, y, hSame] using h

#print axioms tendstoUniformlyOn_rootAffineMomentumPrincipal_zeroFrameDerivative

end NavierStokes
