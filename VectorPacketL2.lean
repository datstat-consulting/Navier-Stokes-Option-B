import AffineOneFormTightness
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Coordinates of vector (L^2) fields

Taking the coordinates of a square-integrable Euclidean vector field
preserves its norm when the scalar fields are given the Hilbert sum norm.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

section Coordinates

variable {X I 𝕜 : Type*} [MeasurableSpace X] [Fintype I] [RCLike 𝕜] (μ : Measure X)

local notation "VectorL2" => Lp (EuclideanSpace 𝕜 I) 2 μ
local notation "ScalarL2" => Lp 𝕜 2 μ

private noncomputable def vectorL2CoordinateMap : VectorL2 →L[𝕜] (I → ScalarL2) :=
  ContinuousLinearMap.pi fun i => (EuclideanSpace.proj i).compLpL 2 μ

private theorem ae_vectorL2CoordinateMap (v : VectorL2) (i : I) :
    (vectorL2CoordinateMap μ v i : X → 𝕜) =ᵐ[μ] fun x => v x i := by
  let P : EuclideanSpace 𝕜 I →L[𝕜] 𝕜 := EuclideanSpace.proj i
  have h := P.coeFn_compLpL (p := 2) (μ := μ) v
  change ((P.compLpL 2 μ v : ScalarL2) : X → 𝕜) =ᵐ[μ] fun x => P (v x)
  exact h

private theorem memLp_vectorL2Assemble (u : I → ScalarL2) :
    MemLp (fun x => WithLp.toLp 2 (fun i => u i x)) 2 μ := by
  exact memLp_piLp_iff.mpr fun i => Lp.memLp (u i)

private noncomputable def vectorL2Assemble (u : I → ScalarL2) : VectorL2 :=
  (memLp_vectorL2Assemble μ u).toLp _

private theorem ae_vectorL2Assemble (u : I → ScalarL2) :
    (vectorL2Assemble μ u : X → EuclideanSpace 𝕜 I) =ᵐ[μ] fun x => WithLp.toLp 2 (fun i => u i x) :=
  (memLp_vectorL2Assemble μ u).coeFn_toLp

private theorem vectorL2Assemble_coordinateMap (v : VectorL2) :
    vectorL2Assemble μ (vectorL2CoordinateMap μ v) = v := by
  apply Lp.ext
  filter_upwards [ae_vectorL2Assemble μ (vectorL2CoordinateMap μ v),
    ae_all_iff.mpr (ae_vectorL2CoordinateMap μ v)] with x hx h
  rw [hx]
  exact WithLp.ofLp_injective 2 (funext h)

private theorem vectorL2CoordinateMap_assemble (u : I → ScalarL2) :
    vectorL2CoordinateMap μ (vectorL2Assemble μ u) = u := by
  funext i
  apply Lp.ext
  filter_upwards [ae_vectorL2CoordinateMap μ (vectorL2Assemble μ u) i, ae_vectorL2Assemble μ u] with x hi hx
  rw [hi, hx]

private theorem norm_sq_vectorL2Assemble (u : I → ScalarL2) :
    ‖vectorL2Assemble μ u‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  calc
    _ = ∫ x, ‖vectorL2Assemble μ u x‖ ^ 2 ∂μ := (integral_sq_norm_lp_eq _).symm
    _ = ∫ x, ∑ i, ‖u i x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_vectorL2Assemble μ u] with x hx
      rw [hx, EuclideanSpace.norm_sq_eq]
    _ = _ := by
      rw [integral_finset_sum _ (fun i _ =>
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u i))).mp (Lp.memLp (u i)))]
      simp only [integral_sq_norm_lp_eq]

/-- The norm of the vector field equals the Hilbert sum of the component norms. -/
noncomputable def vectorL2Coordinates : VectorL2 ≃ₗᵢ[𝕜] PiLp 2 (fun _ : I => ScalarL2) := by
  let P := PiLp.continuousLinearEquiv 2 𝕜 (fun _ : I => ScalarL2)
  let L := P.symm.toLinearEquiv.toLinearMap.comp (vectorL2CoordinateMap μ).toLinearMap
  have hleft (v : VectorL2) : vectorL2Assemble μ (L v).ofLp = v := vectorL2Assemble_coordinateMap μ v
  refine
    { toLinearEquiv := { L with
        invFun := fun u => vectorL2Assemble μ u.ofLp
        left_inv := hleft
        right_inv := fun u => P.injective (vectorL2CoordinateMap_assemble μ u.ofLp) }
      norm_map' := fun v => ?_ }
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖L v‖ ^ 2 = ‖v‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2]
  exact (norm_sq_vectorL2Assemble μ (L v).ofLp).symm.trans (congrArg (fun u : VectorL2 => ‖u‖ ^ 2) (hleft v))

theorem ae_vectorL2Coordinates (v : VectorL2) (i : I) :
    ((vectorL2Coordinates μ v i : ScalarL2) : X → 𝕜) =ᵐ[μ] fun x => v x i :=
  ae_vectorL2CoordinateMap μ v i

theorem ae_vectorL2Coordinates_symm (u : PiLp 2 (fun _ : I => ScalarL2)) :
    ((vectorL2Coordinates μ).symm u : X → EuclideanSpace 𝕜 I) =ᵐ[μ]
      fun x => WithLp.toLp 2 (fun i => u i x) :=
  ae_vectorL2Assemble μ u.ofLp

end Coordinates

local notation "V" => EuclideanSpace ℝ (Fin 3)

noncomputable abbrev AffinePacketVectorL2 := Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure V)

/-- Assembly of a packet in the vector (L^2) space used for the ancient limit. -/
noncomputable def affinePacketVectorEquiv : AffinePacketComponents ≃L[ℂ] AffinePacketVectorL2 :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.trans (vectorL2Coordinates volume).symm.toContinuousLinearEquiv

theorem norm_affinePacketVectorEquiv (u : AffinePacketComponents) :
    ‖affinePacketVectorEquiv u‖ = Real.sqrt (∑ i, ‖u i‖ ^ 2) :=
  ((vectorL2Coordinates volume).symm.norm_map _).trans (PiLp.norm_eq_of_L2 _)

private theorem affineDirectionComponent_single (j : Fin 3) (u : AffinePacketComponents) :
    affineDirectionComponent (EuclideanSpace.single j (1 : ℝ)) u = u j := by
  unfold affineDirectionComponent
  rw [Finset.sum_eq_single j]
  · simp only [PiLp.single_apply, if_true, one_smul]
  · intro k _ hk
    simp only [PiLp.single_apply, if_neg hk, zero_smul]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Vanishing in the affine one-form coordinates implies vanishing in the
    original vector (L^2) coordinates, as needed in (F.40). -/
theorem affinePacketVector_pullback_eq_zero_iff (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (u : AffinePacketComponents) :
    affinePacketVectorEquiv (affineOneFormComponents A hdet u) = 0 ↔ affinePacketVectorEquiv u = 0 := by
  constructor
  · intro hzero
    have hz := affinePacketVectorEquiv.injective (hzero.trans affinePacketVectorEquiv.map_zero.symm)
    have hu : u = 0 := by
      funext j
      let e : V := A.symm (EuclideanSpace.single j 1)
      have he : A e = EuclideanSpace.single j 1 := A.apply_symm_apply _
      have h := affineDirectionComponent_oneForm A hdet u e
      rw [hz, he, affineDirectionComponent_single] at h
      have hn := congrArg norm h
      have hread : affineDirectionComponent e (0 : AffinePacketComponents) = 0 := by
        simp only [affineDirectionComponent, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
      rw [hread, norm_zero, Lp.norm_compMeasurePreserving] at hn
      exact norm_eq_zero.mp hn.symm
    rw [hu, map_zero]
  · intro hzero
    have hu := affinePacketVectorEquiv.injective (hzero.trans affinePacketVectorEquiv.map_zero.symm)
    have hz : affineOneFormComponents A hdet (0 : AffinePacketComponents) = 0 := by
      funext i
      simp only [affineOneFormComponents, affineDirectionComponent, Pi.zero_apply, map_zero, smul_zero,
        Finset.sum_const_zero]
    rw [hu, hz, map_zero]

end NavierStokes
