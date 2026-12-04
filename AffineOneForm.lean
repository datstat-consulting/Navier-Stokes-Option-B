import PeriodicTime
import SpatialEnergy

/-!
# Spatial derivatives in the affine one-form coordinates

The affine map pushes coordinate vectors forward. Its transpose pulls
velocity components back as a one-form. The transport vector is
obtained by applying the inverse metric to that one-form.
-/

open Set
open scoped ContDiff

namespace NavierStokes

noncomputable def spatialTranspose : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ Space (basis i))).smulRight
      ((ContinuousLinearMap.proj j : Space →L[ℝ] ℝ).smulRight (basis i))

theorem spatialTranspose_apply (B : Space →L[ℝ] Space) (v : Space) (i : Fin 3) :
    spatialTranspose B v i = ∑ j : Fin 3, B (basis i) j * v j := by
  simp only [spatialTranspose, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [basis, Pi.single_apply]

private theorem basis_sum (v : Space) : (∑ i : Fin 3, v i • basis i) = v := by
  ext i
  simp [basis, Finset.sum_apply, Pi.single_apply]

private theorem spatialMap_apply_sum (B : Space →L[ℝ] Space) (v : Space) (j : Fin 3) :
    B v j = ∑ i : Fin 3, v i * B (basis i) j := by
  conv_lhs => rw [← basis_sum v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem dotVelocity_spatialTranspose (B : Space →L[ℝ] Space) (u v : Space) :
    dotVelocity (spatialTranspose B u) v = dotVelocity u (B v) := by
  simp only [dotVelocity, spatialTranspose_apply]
  simp_rw [spatialMap_apply_sum B v, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem spatialTranspose_comp (A B : Space →L[ℝ] Space) :
    spatialTranspose (A.comp B) = (spatialTranspose B).comp (spatialTranspose A) := by
  ext v i
  simp only [spatialTranspose_apply, ContinuousLinearMap.comp_apply]
  simp_rw [spatialMap_apply_sum A (B (basis i)), Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem spatialTranspose_symm_apply (B : Space ≃L[ℝ] Space) (v : Space) :
    spatialTranspose B.symm.toContinuousLinearMap (spatialTranspose B.toContinuousLinearMap v) = v := by
  have hcomp : B.toContinuousLinearMap.comp B.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ Space := by
    ext x i
    exact congrFun (B.apply_symm_apply x) i
  have h := congrArg (fun L : Space →L[ℝ] Space => L v)
    (spatialTranspose_comp B.toContinuousLinearMap B.symm.toContinuousLinearMap)
  rw [hcomp] at h
  change spatialTranspose (ContinuousLinearMap.id ℝ Space) v =
    spatialTranspose B.symm.toContinuousLinearMap (spatialTranspose B.toContinuousLinearMap v) at h
  rw [← h]
  funext i
  simp [spatialTranspose_apply, basis, Pi.single_apply]

/-- The contravariant velocity obtained by raising a pulled-back index. -/
noncomputable def affineSharp (B : Space ≃L[ℝ] Space) : Space →L[ℝ] Space :=
  B.symm.toContinuousLinearMap.comp (spatialTranspose B.symm.toContinuousLinearMap)

theorem affineSharp_spatialTranspose (B : Space ≃L[ℝ] Space) (v : Space) :
    affineSharp B (spatialTranspose B.toContinuousLinearMap v) = B.symm v := by
  rw [affineSharp, ContinuousLinearMap.comp_apply, spatialTranspose_symm_apply]
  rfl

private theorem affine_pullback_spatial_fderiv {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : Space → E} (hf : Differentiable ℝ f) (L : E →L[ℝ] E') (B : Space ≃L[ℝ] Space)
    (c y v : Space) :
    fderiv ℝ (fun z => L (f (B z + c))) y v = L (fderiv ℝ f (B y + c) (B v)) := by
  have hB : HasFDerivAt (fun z => B z + c) B.toContinuousLinearMap y :=
    B.toContinuousLinearMap.hasFDerivAt.add_const c
  exact congrArg (fun D : Space →L[ℝ] E' => D v)
    (L.hasFDerivAt.comp y ((hf (B y + c)).hasFDerivAt.comp y hB)).fderiv

private theorem spaceSlice_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {f : Spacetime → E} (hf : DifferentiableOn ℝ f (before T))
    (ht : t ∈ Ico 0 T) (x v : Space) :
    fderiv ℝ (fun y => f (y, t)) x v = fderivWithin ℝ f (before T) (x, t) (v, 0) := by
  rw [(space_slice_hasFDerivAt hf ht x).fderiv]
  rfl

noncomputable def affineSpacetime (clock : ℝ → ℝ) (center : ℝ → Space)
    (B : ℝ → Space ≃L[ℝ] Space) (z : Spacetime) : Spacetime :=
  (B z.2 z.1 + center z.2, clock z.2)

noncomputable def affineOneForm (clock : ℝ → ℝ) (center : ℝ → Space)
    (B : ℝ → Space ≃L[ℝ] Space) (u : Velocity) (z : Spacetime) : Space :=
  spatialTranspose (B z.2).toContinuousLinearMap (u (affineSpacetime clock center B z))

noncomputable def affinePressure (clock : ℝ → ℝ) (center : ℝ → Space)
    (B : ℝ → Space ≃L[ℝ] Space) (p : Pressure) : Pressure :=
  p ∘ affineSpacetime clock center B

noncomputable def spatialFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Spacetime → E) (z : Spacetime) : Space →L[ℝ] E :=
  fderiv ℝ (fun y => f (y, z.2)) z.1

/-- Metric diffusion is the trace over the pullbacks of the physical basis directions. -/
noncomputable def affineDiffusion (B : Space ≃L[ℝ] Space) (w : Velocity) (z : Spacetime) : Space :=
  ∑ i : Fin 3, spatialFDeriv (fun q => spatialFDeriv w q (B.symm (basis i))) z (B.symm (basis i))

noncomputable def spatialPressureGradient (p : Pressure) (z : Spacetime) : Space :=
  fun i => spatialFDeriv p z (basis i)

theorem affineOneForm_spatialFDeriv {T : ℝ} {u : Velocity} (hu : ContDiffOn ℝ ∞ u (before T))
    (clock : ℝ → ℝ) (center : ℝ → Space) (B : ℝ → Space ≃L[ℝ] Space) (z : Spacetime)
    (ht : clock z.2 ∈ Ico 0 T) (v : Space) :
    spatialFDeriv (affineOneForm clock center B u) z v =
      spatialTranspose (B z.2).toContinuousLinearMap
        (fderivWithin ℝ u (before T) (affineSpacetime clock center B z) (B z.2 v, 0)) := by
  let f (x : Space) := u (x, clock z.2)
  let L := spatialTranspose (B z.2).toContinuousLinearMap
  change fderiv ℝ (fun y => L (f (B z.2 y + center z.2))) z.1 v =
    L (fderivWithin ℝ u (before T) (affineSpacetime clock center B z) (B z.2 v, 0))
  rw [affine_pullback_spatial_fderiv ((smooth_space_slice hu ht).differentiable (by simp)),
    spaceSlice_fderiv_apply (hu.differentiableOn (by simp)) ht]
  rfl

theorem affinePressure_spatialGradient {T : ℝ} {p : Pressure} (hp : ContDiffOn ℝ ∞ p (before T))
    (clock : ℝ → ℝ) (center : ℝ → Space) (B : ℝ → Space ≃L[ℝ] Space) (z : Spacetime)
    (ht : clock z.2 ∈ Ico 0 T) :
    spatialPressureGradient (affinePressure clock center B p) z =
      spatialTranspose (B z.2).toContinuousLinearMap (gradient p (affineSpacetime clock center B z) (before T)) := by
  funext i
  let f (x : Space) := p (x, clock z.2)
  change fderiv ℝ (fun y => (ContinuousLinearMap.id ℝ ℝ) (f (B z.2 y + center z.2))) z.1 (basis i) = _
  rw [affine_pullback_spatial_fderiv ((smooth_space_slice hp ht).differentiable (by simp)),
    spaceSlice_fderiv_apply (hp.differentiableOn (by simp)) ht, spatialTranspose_apply]
  change fderivWithin ℝ p (before T) (affineSpacetime clock center B z) (B z.2 (basis i), 0) =
    ∑ j : Fin 3, B z.2 (basis i) j *
      fderivWithin ℝ p (before T) (affineSpacetime clock center B z) (basis j, 0)
  have hv : (B z.2 (basis i), (0 : ℝ)) =
      ∑ j : Fin 3, B z.2 (basis i) j • ((basis j, 0) : Spacetime) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_fst] using (basis_sum (B z.2 (basis i))).symm
    · simp [Prod.snd_sum]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem affineOneForm_diffusion {T : ℝ} {u : Velocity} (hu : ContDiffOn ℝ ∞ u (before T))
    (clock : ℝ → ℝ) (center : ℝ → Space) (B : ℝ → Space ≃L[ℝ] Space) (z : Spacetime)
    (ht : clock z.2 ∈ Ico 0 T) :
    affineDiffusion (B z.2) (affineOneForm clock center B u) z =
      spatialTranspose (B z.2).toContinuousLinearMap (laplacian u (affineSpacetime clock center B z) (before T)) := by
  let L := spatialTranspose (B z.2).toContinuousLinearMap
  let x := affineSpacetime clock center B z
  change (∑ i : Fin 3, fderiv ℝ
      (fun y => spatialFDeriv (affineOneForm clock center B u) (y, z.2) ((B z.2).symm (basis i)))
      z.1 ((B z.2).symm (basis i))) = L (laplacian u x (before T))
  rw [laplacian, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f (y : Space) := spacePartial i u (y, clock z.2) (before T)
  have hf : Differentiable ℝ f :=
    (smooth_space_slice (smooth_spacePartial_before hu i) ht).differentiable (by simp)
  have heq : (fun y => spatialFDeriv (affineOneForm clock center B u) (y, z.2) ((B z.2).symm (basis i))) =
      (fun y => L (f (B z.2 y + center z.2))) := by
    funext y
    rw [affineOneForm_spatialFDeriv hu clock center B (y, z.2) ht]
    change L (fderivWithin ℝ u (before T) (B z.2 y + center z.2, clock z.2)
      (B z.2 ((B z.2).symm (basis i)), 0)) = L (f (B z.2 y + center z.2))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [heq, affine_pullback_spatial_fderiv hf, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg L (spaceSlice_fderiv_apply
    ((smooth_spacePartial_before hu i).differentiableOn (by simp)) ht _ _)

private theorem sum_comp_diagonal_comm (A B : Space →L[ℝ] Space) :
    (∑ i : Fin 3, A (B (basis i)) i) = ∑ i : Fin 3, B (A (basis i)) i := by
  have hA (i : Fin 3) := spatialMap_apply_sum A (B (basis i)) i
  have hB (i : Fin 3) := spatialMap_apply_sum B (A (basis i)) i
  simp only [hA, hB]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Contravariant affine pullback preserves spatial divergence. -/
theorem spatialDivergence_affine_vector {f : Space → Space} (hf : Differentiable ℝ f)
    (B : Space ≃L[ℝ] Space) (c y : Space) :
    spatialDivergence (fun z => B.symm (f (B z + c))) y = spatialDivergence f (B y + c) := by
  let D := fderiv ℝ f (B y + c)
  have hd : HasFDerivAt (fun z => B.symm (f (B z + c)))
      (B.symm.toContinuousLinearMap.comp (D.comp B.toContinuousLinearMap)) y :=
    B.symm.toContinuousLinearMap.hasFDerivAt.comp y ((hf _).hasFDerivAt.comp y
      (B.toContinuousLinearMap.hasFDerivAt.add_const c))
  have hp (i : Fin 3) : coordinateDerivative i (fun z => B.symm (f (B z + c)) i) y =
      B.symm (D (B (basis i))) i := by
    have h := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp y hd
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (basis i)) h.fderiv
  have hq (i : Fin 3) : coordinateDerivative i (fun z => f z i) (B y + c) = D (basis i) i := by
    have h := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp (B y + c) (hf _).hasFDerivAt
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (basis i)) h.fderiv
  unfold spatialDivergence
  simp only [hp, hq]
  have h := sum_comp_diagonal_comm (B.symm.toContinuousLinearMap.comp D) B.toContinuousLinearMap
  change (∑ i : Fin 3, B.symm (D (B (basis i))) i) = ∑ i : Fin 3, B (B.symm (D (basis i))) i at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

/-- The contravariant transport velocity has zero ordinary divergence in the chart.
    Equivalently, the constant-in-space metric divergence of the one-form vanishes. -/
theorem SolvesOn.affineOneForm_divergence {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (clock : ℝ → ℝ) (center : ℝ → Space) (B : ℝ → Space ≃L[ℝ] Space) (z : Spacetime)
    (ht : clock z.2 ∈ Ico 0 T) :
    (∑ i : Fin 3, spatialFDeriv
      (fun q => affineSharp (B q.2) (affineOneForm clock center B u q)) z (basis i) i) = 0 := by
  let e := B z.2
  let f (x : Space) := u (x, clock z.2)
  let x := affineSpacetime clock center B z
  let D := fderiv ℝ f x.1
  have heq : (fun y => affineSharp (B z.2) (affineOneForm clock center B u (y, z.2))) =
      (fun y => e.symm (f (e y + center z.2))) := by
    funext y
    exact affineSharp_spatialTranspose e (f (e y + center z.2))
  have hdiag (i : Fin 3) :
      spatialFDeriv (fun q => affineSharp (B q.2) (affineOneForm clock center B u q)) z (basis i) i =
        e.symm (D (e (basis i))) i := by
    unfold spatialFDeriv
    rw [heq]
    exact congrArg (fun w : Space => w i) (affine_pullback_spatial_fderiv (f := f)
      ((smooth_space_slice hu.velocitySmooth ht).differentiable (by simp))
      e.symm.toContinuousLinearMap e (center z.2) z.1 (basis i))
  simp only [hdiag]
  have hswap := sum_comp_diagonal_comm (e.symm.toContinuousLinearMap.comp D) e.toContinuousLinearMap
  change (∑ i : Fin 3, e.symm (D (e (basis i))) i) =
    ∑ i : Fin 3, e (e.symm (D (basis i))) i at hswap
  rw [hswap]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hD (i : Fin 3) : D (basis i) = spacePartial i u x (before T) :=
    spaceSlice_fderiv_apply (hu.velocitySmooth.differentiableOn (by simp)) ht _ _
  simp only [hD]
  exact hu.solenoidal x ((mem_before x T).mpr ht)

end NavierStokes
