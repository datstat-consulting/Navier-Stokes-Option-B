import PeriodicLowFrequencyTransport
import RelativeMomentum

open Filter Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- The parabolically scaled affine pullback of a divergence-free velocity
    remains divergence-free. -/
theorem spatialDivergence_parabolicAffineVelocity
    (scale : ℝˣ) (F : Space ≃L[ℝ] Space) (center : Space)
    {f : Space → Space} (hf : Differentiable ℝ f)
    (hdiv : ∀ x, spatialDivergence f x = 0) (y : Space) :
    spatialDivergence (fun z => (scale : ℝ)⁻¹ • F.symm
      (f ((scale : ℝ)⁻¹ • F z + center))) y = 0 := by
  let B := parabolicFrame (fun _ : ℝ => scale) (fun _ => F) 0
  let v (z : Space) := B.symm (f (B z + center))
  have hv : Differentiable ℝ v := B.symm.differentiable.comp
    (hf.comp (B.differentiable.add_const center))
  have hV : (fun z => (scale : ℝ)⁻¹ • F.symm (f ((scale : ℝ)⁻¹ • F z + center))) =
      fun z => (scale : ℝ)⁻¹ ^ 2 • v z := by
    funext z
    change _ = (scale : ℝ)⁻¹ ^ 2 • B.symm (f (B z + center))
    rw [show B z = (scale : ℝ)⁻¹ • F z from parabolicFrame_apply _ _ _ _,
      show B.symm _ = (scale : ℝ) • F.symm _ from parabolicFrame_symm_apply _ _ _ _, smul_smul]
    have hs := scale.ne_zero
    have he : (scale : ℝ)⁻¹ ^ 2 * (scale : ℝ) = (scale : ℝ)⁻¹ := by field_simp [hs]
    rw [he]
  have hd := spatialDivergence_affine_vector hf B center y
  change spatialDivergence v y = spatialDivergence f (B y + center) at hd
  rw [hdiv] at hd
  have hpart (i : Fin 3) :
      coordinateDerivative i (fun z => ((scale : ℝ)⁻¹ ^ 2 • v z) i) y =
        (scale : ℝ)⁻¹ ^ 2 * coordinateDerivative i (fun z => v z i) y := by
    have hvi : DifferentiableAt ℝ (fun z => v z i) y :=
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).differentiableAt.comp y (hv y)
    change fderiv ℝ (fun z => (scale : ℝ)⁻¹ ^ 2 * v z i) y (basis i) = _
    rw [fderiv_const_mul hvi]
    rfl
  rw [hV]
  unfold spatialDivergence
  simp_rw [hpart, ← Finset.mul_sum]
  change (scale : ℝ)⁻¹ ^ 2 * spatialDivergence v y = 0
  rw [hd, mul_zero]


/-- The difference of two smooth divergence-free velocities is divergence-free. -/
theorem spatialDivergence_sub_of_zero {f g : Space → Space}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfd : ∀ x, spatialDivergence f x = 0) (hgd : ∀ x, spatialDivergence g x = 0)
    (x : Space) : spatialDivergence (fun y => f y - g y) x = 0 := by
  have hpart (i : Fin 3) : coordinateDerivative i (fun y => (f y - g y) i) x =
      coordinateDerivative i (fun y => f y i) x - coordinateDerivative i (fun y => g y i) x := by
    have hf' : DifferentiableAt ℝ (fun y => f y i) x :=
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).differentiableAt.comp x (hf x)
    have hg' : DifferentiableAt ℝ (fun y => g y i) x :=
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).differentiableAt.comp x (hg x)
    have h := (hf'.hasFDerivAt.sub hg'.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => f y i - g y i) x =
      fderiv ℝ (fun y => f y i) x - fderiv ℝ (fun y => g y i) x at h
    change fderiv ℝ (fun y => f y i - g y i) x (basis i) = _
    simpa only [coordinateDerivative, ContinuousLinearMap.sub_apply] using
      congrArg (fun L : Space →L[ℝ] ℝ => L (basis i)) h
  unfold spatialDivergence
  simp_rw [hpart, Finset.sum_sub_distrib]
  change spatialDivergence f x - spatialDivergence g x = 0
  rw [hfd x, hgd x, sub_self]

/-- The physical velocity minus its periodic low-frequency part is
    divergence-free on each regular time slice. -/
theorem SolvesOn.spatialDivergence_periodicHighVelocity
    {T ν M t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (x : Space) :
    spatialDivergence (fun y => u (y, t) - periodicLowFrequencyVelocity M (fun z => u (z, t)) y) x = 0 := by
  have hf : Differentiable ℝ (fun y => u (y, t)) :=
    (smooth_space_slice hu.velocitySmooth ht).differentiable (by simp)
  have hg : Differentiable ℝ (periodicLowFrequencyVelocity M (fun y => u (y, t))) :=
    (smooth_periodicLowFrequencyVelocity M (fun y => u (y, t))).differentiable (by simp)
  apply spatialDivergence_sub_of_zero hf hg
  · intro y
    rw [spatialDivergence_slice (hu.velocitySmooth.differentiableOn (by simp)) ht]
    exact hu.solenoidal _ ((mem_before (y, t) T).mpr ht)
  · exact hu.periodicLowFrequencyVelocity_divergence_zero ht

/-- The high-frequency physical velocity stays divergence-free after the
    parabolic affine change of variables. -/
theorem SolvesOn.spatialDivergence_parabolicAffineHighVelocity
    {T ν M t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝˣ) (F : Space ≃L[ℝ] Space) (center y : Space) :
    spatialDivergence (fun z => (scale : ℝ)⁻¹ • F.symm
      (u ((scale : ℝ)⁻¹ • F z + center, t) -
        periodicLowFrequencyVelocity M (fun x => u (x, t)) ((scale : ℝ)⁻¹ • F z + center))) y = 0 := by
  have hf : Differentiable ℝ (fun x => u (x, t) - periodicLowFrequencyVelocity M (fun z => u (z, t)) x) :=
    ((smooth_space_slice hu.velocitySmooth ht).differentiable (by simp)).sub
      ((smooth_periodicLowFrequencyVelocity M (fun z => u (z, t))).differentiable (by simp))
  exact spatialDivergence_parabolicAffineVelocity scale F center hf (hu.spatialDivergence_periodicHighVelocity ht) y

end NavierStokes
