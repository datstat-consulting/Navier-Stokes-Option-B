import OptionB
import Mathlib.Topology.Algebra.Module.Determinant

open Set

namespace NavierStokes

local notation "EndSpace" => (Space →L[ℝ] Space)

/-- Forward and inverse maps with prescribed operator norm bounds
    and determinant one on the forward map. -/
def affineFrameNormPairs (M N : ℝ) : Set (EndSpace × EndSpace) :=
  (Metric.closedBall 0 M ×ˢ Metric.closedBall 0 N) ∩
    {x | x.2.comp x.1 = ContinuousLinearMap.id ℝ Space ∧
      x.1.comp x.2 = ContinuousLinearMap.id ℝ Space ∧
      x.1.det = 1}

theorem isCompact_affineFrameNormPairs (M N : ℝ) : IsCompact (affineFrameNormPairs M N) := by
  let idMap := ContinuousLinearMap.id ℝ Space
  have hLeft : IsClosed {x : EndSpace × EndSpace | x.2.comp x.1 = idMap} :=
    isClosed_eq (continuous_snd.clm_comp continuous_fst) continuous_const
  have hRight : IsClosed {x : EndSpace × EndSpace | x.1.comp x.2 = idMap} :=
    isClosed_eq (continuous_fst.clm_comp continuous_snd) continuous_const
  have hDet : IsClosed {x : EndSpace × EndSpace | x.1.det = 1} :=
    isClosed_eq (ContinuousLinearMap.continuous_det.comp continuous_fst) continuous_const
  exact ((isCompact_closedBall (0 : EndSpace) M).prod (isCompact_closedBall (0 : EndSpace) N)).inter_right
    (hLeft.inter (hRight.inter hDet))

/-- The compact type of determinant-one affine frame pairs. -/
abbrev AffineFrameNormClass (M N : ℝ) := ↥(affineFrameNormPairs M N)

instance (M N : ℝ) : CompactSpace (AffineFrameNormClass M N) :=
  isCompact_iff_compactSpace.mp (isCompact_affineFrameNormPairs M N)

/-- Read the frame and its inverse from the same pair. -/
def AffineFrameNormClass.frame {M N : ℝ} (x : AffineFrameNormClass M N) : Space ≃L[ℝ] Space :=
  { toLinearEquiv :=
      { toFun := x.val.1
        invFun := x.val.2
        left_inv := fun v => DFunLike.congr_fun x.property.2.1 v
        right_inv := fun v => DFunLike.congr_fun x.property.2.2.1 v
        map_add' := x.val.1.map_add
        map_smul' := x.val.1.map_smul }
    continuous_toFun := x.val.1.continuous
    continuous_invFun := x.val.2.continuous }

@[simp] theorem AffineFrameNormClass.frame_toContinuousLinearMap {M N : ℝ} (x : AffineFrameNormClass M N) :
    x.frame.toContinuousLinearMap = x.val.1 := rfl

@[simp] theorem AffineFrameNormClass.frame_symm_toContinuousLinearMap {M N : ℝ} (x : AffineFrameNormClass M N) :
    x.frame.symm.toContinuousLinearMap = x.val.2 := rfl

theorem AffineFrameNormClass.continuous_frame {M N : ℝ} :
    Continuous (fun x : AffineFrameNormClass M N => x.frame.toContinuousLinearMap) :=
  continuous_fst.comp continuous_subtype_val

theorem AffineFrameNormClass.continuous_frame_symm {M N : ℝ} :
    Continuous (fun x : AffineFrameNormClass M N => x.frame.symm.toContinuousLinearMap) :=
  continuous_snd.comp continuous_subtype_val

theorem AffineFrameNormClass.det_frame {M N : ℝ} (x : AffineFrameNormClass M N) :
    LinearMap.det x.frame.toLinearEquiv.toLinearMap = 1 :=
  x.property.2.2.2

theorem AffineFrameNormClass.norm_frame_le {M N : ℝ} (x : AffineFrameNormClass M N) :
    ‖x.frame.toContinuousLinearMap‖ ≤ M := by
  have h : x.val.1 ∈ Metric.closedBall (0 : EndSpace) M := x.property.1.1
  simpa only [Metric.mem_closedBall, dist_zero_right, frame_toContinuousLinearMap] using h

theorem AffineFrameNormClass.norm_frame_symm_le {M N : ℝ} (x : AffineFrameNormClass M N) :
    ‖x.frame.symm.toContinuousLinearMap‖ ≤ N := by
  have h : x.val.2 ∈ Metric.closedBall (0 : EndSpace) N := x.property.1.2
  simpa only [Metric.mem_closedBall, dist_zero_right, frame_symm_toContinuousLinearMap] using h

noncomputable def AffineFrameNormClass.ofFrame {M N : ℝ} (F : Space ≃L[ℝ] Space)
    (hF : ‖F.toContinuousLinearMap‖ ≤ M) (hFi : ‖F.symm.toContinuousLinearMap‖ ≤ N)
    (hDet : LinearMap.det F.toLinearEquiv.toLinearMap = 1) : AffineFrameNormClass M N := by
  refine ⟨(F.toContinuousLinearMap, F.symm.toContinuousLinearMap),
    ⟨⟨?_, ?_⟩, ?_, ?_, hDet⟩⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hF
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hFi
  · apply ContinuousLinearMap.ext
    intro v
    exact F.symm_apply_apply v
  · apply ContinuousLinearMap.ext
    intro v
    exact F.apply_symm_apply v

@[simp] theorem AffineFrameNormClass.frame_ofFrame {M N : ℝ} (F : Space ≃L[ℝ] Space)
    (hF : ‖F.toContinuousLinearMap‖ ≤ M) (hFi : ‖F.symm.toContinuousLinearMap‖ ≤ N)
    (hDet : LinearMap.det F.toLinearEquiv.toLinearMap = 1) :
    (ofFrame F hF hFi hDet).frame = F :=
  ContinuousLinearEquiv.ext (funext fun _ => rfl)

#print axioms isCompact_affineFrameNormPairs
#print axioms AffineFrameNormClass.continuous_frame
#print axioms AffineFrameNormClass.continuous_frame_symm
#print axioms AffineFrameNormClass.det_frame
#print axioms AffineFrameNormClass.frame_ofFrame

end NavierStokes
