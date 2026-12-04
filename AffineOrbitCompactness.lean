import VectorPacketL2
import AncientGradient
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Compactness under affine one-form pullback

Determinant-one frames in a bounded set of endomorphisms stay in a compact
set. Their action on spatial vector `L²` is jointly continuous in the frame
and snapshot, so the pulled-back orbit is relatively compact.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "End" => V →L[ℝ] V
local notation "L²" => Lp ℂ 2 (volume : Measure V)

private abbrev VolumePreservingFrame := {A : End // A.det = 1}

private noncomputable def frameContinuousMap (A : VolumePreservingFrame) : C(V, V) :=
  ⟨A.val, A.val.continuous⟩

private theorem continuous_frameContinuousMap : Continuous frameContinuousMap := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

private theorem frame_measurePreserving (A : VolumePreservingFrame) :
    MeasurePreserving (frameContinuousMap A) (volume : Measure V) volume := by
  have hdet : LinearMap.det A.val.toLinearMap = 1 := A.property
  refine ⟨A.val.continuous.measurable, ?_⟩
  have h := (volume : Measure V).map_linearMap_addHaar_eq_smul_addHaar (hdet.trans_ne one_ne_zero)
  simpa [hdet] using h

private noncomputable def frameOneFormComponents
    (A : VolumePreservingFrame) (u : AffinePacketComponents) : AffinePacketComponents :=
  fun i => affineDirectionComponent (A.val (EuclideanSpace.single i 1))
    (fun j => Lp.compMeasurePreserving (frameContinuousMap A) (frame_measurePreserving A) (u j))

private theorem continuous_frameOneFormComponents :
    Continuous (fun z : VolumePreservingFrame × AffinePacketComponents => frameOneFormComponents z.1 z.2) := by
  let g (z : VolumePreservingFrame × AffinePacketComponents) := frameContinuousMap z.1
  let U (z : VolumePreservingFrame × AffinePacketComponents) (j : Fin 3) : L² :=
    Lp.compMeasurePreserving (g z) (frame_measurePreserving z.1) (z.2 j)
  have hg : Continuous g := continuous_frameContinuousMap.comp continuous_fst
  have hU : Continuous U := by
    apply continuous_pi
    intro j
    exact ((continuous_apply j).comp continuous_snd).compMeasurePreservingLp hg
      (fun z => frame_measurePreserving z.1) ENNReal.ofNat_ne_top
  have hA : Continuous fun z : VolumePreservingFrame × AffinePacketComponents => z.1.val :=
    continuous_subtype_val.comp continuous_fst
  apply continuous_pi
  intro i
  have haxis : Continuous fun z : VolumePreservingFrame × AffinePacketComponents =>
      z.1.val (EuclideanSpace.single i 1) := hA.clm_apply continuous_const
  let D : V × AffinePacketComponents → L² := fun z => affineDirectionComponent z.1 z.2
  let data (z : VolumePreservingFrame × AffinePacketComponents) :=
    (z.1.val (EuclideanSpace.single i 1), U z)
  have hD : Continuous D := continuous_affineDirectionComponent
  have hdata : Continuous data := haxis.prodMk hU
  change Continuous (D ∘ data)
  exact hD.comp hdata

/-- The determinant-one one-form pullback on the vector energy space. -/
noncomputable def affinePacketVectorPullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (u : AffinePacketVectorL2) : AffinePacketVectorL2 :=
  affinePacketVectorEquiv (affineOneFormComponents A hdet (affinePacketVectorEquiv.symm u))

@[simp]
theorem affinePacketVectorPullback_eq_zero_iff (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (u : AffinePacketVectorL2) :
    affinePacketVectorPullback A hdet u = 0 ↔ u = 0 := by
  rw [affinePacketVectorPullback, affinePacketVector_pullback_eq_zero_iff,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem frameOneFormComponents_equiv (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (u : AffinePacketComponents) :
    frameOneFormComponents ⟨A.toContinuousLinearMap, hdet⟩ u = affineOneFormComponents A hdet u := rfl

/-- The pullback varies continuously in operator norm for the frame and
    in the strong spatial norm for the field. -/
theorem continuous_affinePacketVectorPullback {X : Type*} [TopologicalSpace X]
    {A : X → V ≃L[ℝ] V} (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    {u : X → AffinePacketVectorL2} (hu : Continuous u) :
    Continuous (fun x => affinePacketVectorPullback (A x) (hdet x) (u x)) := by
  let F (x : X) : VolumePreservingFrame := ⟨(A x).toContinuousLinearMap, hdet x⟩
  have hF : Continuous F := hA.subtype_mk _
  let w (x : X) := affinePacketVectorEquiv.symm (u x)
  have hw : Continuous w := affinePacketVectorEquiv.symm.continuous.comp hu
  have h := affinePacketVectorEquiv.continuous.comp (continuous_frameOneFormComponents.comp (hF.prodMk hw))
  exact h

set_option maxHeartbeats 600000 in
/-- Relative compactness passes to the pulled-back orbit when the
    determinant-one frames have a uniform operator norm bound. -/
theorem isCompact_closure_image_affinePacketVectorPullback {ι : Type*} {S : Set ι}
    {u : ι → AffinePacketVectorL2} {A : ι → V ≃L[ℝ] V} {M : ℝ}
    (hcompact : IsCompact (closure (u '' S)))
    (hdet : ∀ i, LinearMap.det (A i).toLinearEquiv.toLinearMap = 1)
    (hbound : ∀ i ∈ S, ‖(A i).toContinuousLinearMap‖ ≤ M) :
    IsCompact (closure ((fun i => affinePacketVectorPullback (A i) (hdet i) (u i)) '' S)) := by
  let K : Set VolumePreservingFrame := Subtype.val ⁻¹' Metric.closedBall (0 : End) M
  have hclosed : IsClosed {A : End | A.det = 1} :=
    isClosed_eq ContinuousLinearMap.continuous_det continuous_const
  have hK : IsCompact K :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall (0 : End) M)
  let E := affinePacketVectorEquiv
  let data (z : VolumePreservingFrame × AffinePacketVectorL2) := (z.1, E.symm z.2)
  let P : VolumePreservingFrame × AffinePacketVectorL2 → AffinePacketVectorL2 :=
    E ∘ ((fun z => frameOneFormComponents z.1 z.2) ∘ data)
  have hdata : Continuous data :=
    continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)
  have hP : Continuous P := E.continuous.comp (continuous_frameOneFormComponents.comp hdata)
  have hImage : IsCompact (P '' (K ×ˢ closure (u '' S))) := (hK.prod hcompact).image hP
  apply hImage.closure_of_subset
  rintro _ ⟨i, hi, rfl⟩
  let F : VolumePreservingFrame := ⟨(A i).toContinuousLinearMap, hdet i⟩
  have hF : F ∈ K := by
    change (F : End) ∈ Metric.closedBall (0 : End) M
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbound i hi
  have hmem : u i ∈ closure (u '' S) := subset_closure ⟨i, hi, rfl⟩
  refine ⟨(F, u i), ⟨hF, hmem⟩, ?_⟩
  change E (frameOneFormComponents F (E.symm (u i))) =
    E (affineOneFormComponents (A i) (hdet i) (E.symm (u i)))
  exact congrArg E (frameOneFormComponents_equiv (A i) (hdet i) _)

/-- An ancient vector field with a compact orbit vanishes if its
    determinant-one pullback satisfies the local metric energy balances
    and gradient bounds. -/
theorem ancient_affinePacketVector_zero_of_local_metric_energy
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {R : ℕ → Set V} {W Z : ℝ → AffinePacketVectorL2} {A : ℝ → V ≃L[ℝ] V}
    {energy : ℝ → ℝ} {G : ℝ → Fin 3 → AffinePacketVectorL2} {d : ℝ × V → ℝ}
    {ν c C B M : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ t ≤ 0, ‖(A t).toContinuousLinearMap‖ ≤ M)
    (hZ : ∀ t ≤ 0, Z t = affinePacketVectorPullback (A t) (hdet t) (W t))
    (hZmeas : Measurable Z) (hcompact : IsCompact (closure (W '' Iic 0)))
    (hm : ∀ j, MeasurableSet (R j)) (hR : Monotone R) (hcover : ⋃ j, R j = univ)
    (hd : Measurable d) (hnonneg : ∀ z, 0 ≤ d z)
    (hgrad : ∀ᵐ r ∂volume, ∀ i : Fin 3, LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (Lp.toTemperedDistribution (Z r)) = Lp.toTemperedDistribution (G r i))
    (hcoercivity : ∀ᵐ r ∂volume, ∀ i, ‖G r i‖ ^ 2 ≤ ∫ x, d (r, x))
    (henergy : ∀ r ≤ 0, c * ‖Z r‖ ^ 2 ≤ energy r ∧ energy r ≤ C * ‖Z r‖ ^ 2 ∧ energy r ≤ B)
    (hint : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ j,
      IntegrableOn d (univ ×ˢ R j) ((volume.restrict (Ioc s t)).prod volume))
    (hbalance : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ j, energy t + ν *
      (∫ z in univ ×ˢ R j, d z ∂(volume.restrict (Ioc s t)).prod volume) ≤ energy s) :
    ∀ t ≤ 0, W t = 0 := by
  have hImage : Z '' Iic (0 : ℝ) =
      (fun t => affinePacketVectorPullback (A t) (hdet t) (W t)) '' Iic 0 :=
    image_congr hZ
  have hZcompact : IsCompact (closure (Z '' Iic 0)) := by
    rw [hImage]
    exact isCompact_closure_image_affinePacketVectorPullback hcompact hdet hA
  have hZzero := ancient_L2_zero_of_local_metric_energy hν hc hZmeas hZcompact hm hR hcover
    hd hnonneg hgrad hcoercivity henergy hint hbalance
  intro t ht
  exact (affinePacketVectorPullback_eq_zero_iff (A t) (hdet t) (W t)).mp
    ((hZ t ht).symm.trans (hZzero t ht))

end NavierStokes
