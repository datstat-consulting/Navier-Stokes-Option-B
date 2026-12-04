import AffineVectorAntiWickCompactSnapshots
import AffineLerayTransport

/-! Compactness of the co-moving, Leray-projected anti-Wick stage. -/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

private theorem abs_expanding_mask_le (m : ℕ) (z : V × V) : |expandingAntiWickMask m z| ≤ 1 := by
  have h := expandingAntiWickMask_mem_Icc m z
  exact (abs_of_nonneg h.1).trans_le h.2

/-- Transporting the mask and window conjugates the vector operator by
    the volume-preserving spatial pullback. -/
theorem vectorExpandingAntiWick_affine_pullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (m : ℕ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (u : Packet) :
    let hA := affine_measurePreserving_of_det_one A hdet
    vectorShortTimeAntiWick (affineAntiWickWindow A ψ)
      (affineAntiWickWindow_normalized A hdet ψ hψ) (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
      (Lp.compMeasurePreserving A hA u) =
    Lp.compMeasurePreserving A hA
      (vectorShortTimeAntiWick ψ hψ (expandingAntiWickMask m)
        (measurable_expandingAntiWickMask m) (abs_expanding_mask_le m) u) := by
  intro hA
  have h := vectorNegativeBesselAntiWick_transported_apply ψ hψ 0 le_rfl A hdet
    (measurable_expandingAntiWickMask m) (abs_expanding_mask_le m) (negativeBesselSnapshot 0 le_rfl u)
  dsimp only at h
  simp only [negativeBesselAffinePullback_snapshot, vectorNegativeBesselAntiWick_apply_snapshot] at h
  exact (negativeBesselSnapshot_injective (F := C³) 0 le_rfl) h

set_option maxHeartbeats 4000000 in
/-- On a compact family of affine frames, the full co-moving Leray-sandwiched
    anti-Wick operator takes bounded velocity inputs to a precompact family.
    A fixed bounded outer annular operator may be applied afterwards. -/
theorem isCompact_closure_transportedAffineProjectedAntiWick {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X]
    (A : X → V ≃L[ℝ] V) (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (G : X → C³ ≃L[ℂ] C³)
    (hG : Continuous fun x => (G x).toContinuousLinearMap)
    (hGi : Continuous fun x => (G x).symm.toContinuousLinearMap)
    {E cap : ℝ} (hE : 0 ≤ E) (hcap : 0 ≤ cap)
    (hGnorm : ∀ x, ‖(G x).toContinuousLinearMap‖ ≤ E)
    (hGinorm : ∀ x, ‖(G x).symm.toContinuousLinearMap‖ ≤ E)
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (index : ι → X) (u : ι → Packet) (hu : ∀ i, ‖u i‖ ≤ cap) (P : Packet →L[ℝ] Packet) :
    IsCompact (closure (range fun i => P
      (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i)))) := by
  let ref (v : Packet) := vectorShortTimeAntiWick ψ hψ (expandingAntiWickMask m)
    (measurable_expandingAntiWickMask m) (abs_expanding_mask_le m) v
  let v (i : ι) := Lp.compMeasurePreserving (A (index i)).symm
    (affine_measurePreserving_of_det_one (A (index i)).symm
      (affine_frame_det_symm_eq_one (A (index i)) (hdet (index i))))
    (affinePhysicalLeray (G (index i)) (u i))
  have hv (i : ι) : ‖v i‖ ≤ (E * E) * cap := by
    have hbound : ‖affinePhysicalLeray (G (index i))‖ ≤ E * E :=
      (norm_affinePhysicalLeray_le _).trans
        (mul_le_mul (hGinorm _) (hGnorm _) (norm_nonneg _) hE)
    calc
      ‖v i‖ = ‖affinePhysicalLeray (G (index i)) (u i)‖ := by
        dsimp only [v]; rw [Lp.norm_compMeasurePreserving]
      _ ≤ (E * E) * ‖u i‖ := (affinePhysicalLeray (G (index i))).le_of_opNorm_le hbound _
      _ ≤ (E * E) * cap := mul_le_mul_of_nonneg_left (hu i) (by positivity)
  have href : IsCompact (closure (range fun i => ref (v i))) := by
    have h := isCompact_closure_vectorAffineExpandingAntiWick ψ hψ
      (fun _ : ι => ContinuousLinearEquiv.refl ℝ V) m v (C := 1) (by norm_num) hv
      (fun _ => ContinuousLinearMap.norm_id_le) (fun _ => ContinuousLinearMap.norm_id_le)
    simpa [ref, affineExpandingAntiWickMask] using h
  let frame (x : X) : C(V, V) := ⟨A x, (A x).continuous⟩
  have hframe : Continuous frame := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hA.comp continuous_fst).clm_apply continuous_snd
  let pull (z : X × Packet) : Packet :=
    Lp.compMeasurePreserving (frame z.1) (affine_measurePreserving_of_det_one (A z.1) (hdet z.1)) z.2
  have hpull : Continuous pull := by
    exact continuous_snd.compMeasurePreservingLp (hframe.comp continuous_fst)
      (fun z => affine_measurePreserving_of_det_one (A z.1) (hdet z.1)) ENNReal.ofNat_ne_top
  let T := Lp.fourierTransformₗᵢ V C³
  have hleray : Continuous (fun z : X × Packet => affinePhysicalLeray (G z.1) (pull z)) := by
    have hP : Continuous (fun z : X × Packet => affineBesselLerayCoordinate (G z.1)) :=
      (continuous_affineBesselLerayCoordinate hG hGi).comp continuous_fst
    exact T.symm.continuous.comp (hP.clm_apply (T.continuous.comp hpull))
  let out (z : X × Packet) := P (affinePhysicalLeray (G z.1) (pull z))
  have hout : Continuous out := P.continuous.comp hleray
  have hcompact := (isCompact_univ.prod href).image hout
  apply hcompact.closure_of_subset
  rintro _ ⟨i, rfl⟩
  refine ⟨(index i, ref (v i)), ⟨mem_univ _, subset_closure (mem_range_self i)⟩, ?_⟩
  have hinverse : Lp.compMeasurePreserving (A (index i))
      (affine_measurePreserving_of_det_one (A (index i)) (hdet (index i))) (v i) =
      affinePhysicalLeray (G (index i)) (u i) := by
    let p := affinePhysicalLeray (G (index i)) (u i)
    have hcomp := (Lp.coeFn_compMeasurePreserving p
      (affine_measurePreserving_of_det_one (A (index i)).symm
        (affine_frame_det_symm_eq_one (A (index i)) (hdet (index i))))).comp_tendsto
      (affine_measurePreserving_of_det_one (A (index i)) (hdet (index i))).quasiMeasurePreserving.tendsto_ae
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (v i)
      (affine_measurePreserving_of_det_one (A (index i)) (hdet (index i))), hcomp] with x hx hx'
    change v i (A (index i) x) = p ((A (index i)).symm (A (index i) x)) at hx'
    rw [hx]
    change v i (A (index i) x) = p x
    rw [hx', (A (index i)).symm_apply_apply]
  change P (affinePhysicalLeray (G (index i)) (Lp.compMeasurePreserving (A (index i))
    (affine_measurePreserving_of_det_one (A (index i)) (hdet (index i))) (ref (v i)))) = _
  rw [← vectorExpandingAntiWick_affine_pullback (A (index i)) (hdet (index i)) m ψ hψ (v i), hinverse]
  rfl

end NavierStokes
